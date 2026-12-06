#!/usr/bin/env python3
"""Check published workbook consistency; optionally compile with pinned Mathlib."""
import argparse
import re
import subprocess
import tempfile
import tomllib
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / 'books/private/lean-verification-workbooks'
MATHLIB_REV = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
COUNTS = {2: 14, 3: 10, 4: 9, 5: 9, 6: 8}


class Page(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.blocks = []
        self.scripts = []
        self.links = []
        self.ids = []
        self.exercises = []
        self.robots = None
        self.assets = []
        self.current = None
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids.append(attrs['id'])
        if tag == 'article' and 'exercise' in attrs.get('class', '').split():
            self.exercises.append(attrs['id'])
        if tag == 'meta' and attrs.get('name') == 'robots':
            self.robots = attrs.get('content')
        if tag == 'a' and 'href' in attrs:
            self.links.append((attrs['href'], attrs.get('download')))
        if tag in ('img', 'script', 'iframe') and 'src' in attrs:
            self.assets.append(attrs['src'])
        if tag == 'link' and 'href' in attrs:
            self.assets.append(attrs['href'])
        if tag in ('pre', 'script'):
            self.current = (tag, [])

    def handle_data(self, data):
        if self.current:
            self.current[1].append(data)

    def handle_endtag(self, tag):
        if self.current and self.current[0] == tag:
            target = self.blocks if tag == 'pre' else self.scripts
            target.append(''.join(self.current[1]))
            self.current = None


def check_static():
    all_answers = []
    for filename in ['index.html'] + [f'vol{v}.html' for v in COUNTS]:
        path = BOOK / filename
        text = path.read_text()
        assert text.lstrip().lower().startswith('<!doctype html>'), (filename, 'missing doctype')
        page = Page(text)
        assert page.robots == 'noindex, nofollow, noarchive, nosnippet', filename
        assert len(page.ids) == len(set(page.ids)), (filename, 'duplicate ids')
        assert not page.assets, (filename, page.assets)
        for stale in ['Pipeline', '今回の添付', '今回添付', '貼付資料', '元の研究', '未コンパイル', 'コンパイル確認は未実施', '精選版']:
            assert stale not in text, (filename, stale)
        for href, download in page.links:
            parts = urlsplit(href)
            if parts.scheme or parts.netloc:
                continue
            dest = (path.parent / unquote(parts.path)).resolve() if parts.path else path
            assert dest.is_relative_to(ROOT), href
            assert dest.exists(), (filename, href)
            if parts.fragment:
                assert unquote(parts.fragment) in Page(dest.read_text()).ids, href
            if href.endswith('.lean'):
                assert download == href, href
        if filename != 'index.html':
            volume = int(filename[3])
            assert len(page.exercises) == COUNTS[volume]
            assert len(page.blocks) == 2 * COUNTS[volume]
            for index, code in enumerate(page.blocks):
                kind = 'exercises' if index % 2 == 0 else 'solutions'
                name = re.search(r'^namespace (V\dE\d+)$', code, re.M).group(1)
                source = (BOOK / f'vol{volume}_{kind}.lean').read_text()
                body = re.search(r'^namespace ' + name + r'\n.*?^end ' + name + r'\b', source, re.M | re.S).group(0)
                assert code[code.index('namespace ' + name):].strip() == body.strip(), name
                imports = lambda s: [line for line in s.splitlines() if line.startswith('import ')]
                assert imports(code) == imports(source), name
                if kind == 'solutions':
                    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', code), name
                    all_answers.append((name, code))
        for script in page.scripts:
            with tempfile.NamedTemporaryFile(mode='w', suffix='.js') as temp:
                temp.write(script)
                temp.flush()
                subprocess.run(['node', '--check', temp.name], check=True, capture_output=True)
    assert len(all_answers) == 50
    config = tomllib.loads((BOOK / 'lakefile.toml').read_text())
    assert config['require'][0]['rev'] == MATHLIB_REV
    assert (BOOK / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0'
    return all_answers


def check_compilation(project, answers):
    project = Path(project).resolve()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=project, text=True).strip()
    assert revision == MATHLIB_REV, revision
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=project, text=True)
    assert 'version 4.36.0,' in version, version
    def compile_file(path, allow_sorry=False):
        result = subprocess.run(['lake', 'env', 'lean', '-j1', str(path)], cwd=project, capture_output=True, text=True, timeout=120)
        output = result.stdout + result.stderr
        assert result.returncode == 0, (path.name, output)
        if not allow_sorry:
            assert 'warning:' not in output, (path.name, output)
        else:
            assert all('declaration uses' in line for line in output.splitlines() if 'warning:' in line), output
    # Serial execution bounds memory usage when importing Mathlib.
    for path in sorted(BOOK.glob('*.lean')):
        compile_file(path, allow_sorry=path.stem.endswith('exercises'))
        print('PASS', path.name, flush=True)
    with tempfile.TemporaryDirectory() as directory:
        for name, code in answers:
            path = Path(directory) / (name + '.lean')
            path.write_text(code)
            compile_file(path)
            print('PASS rendered', name, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib-project', help='existing Mathlib checkout at the pinned revision, with cache prepared')
    args = parser.parse_args()
    answers = check_static()
    print('PASS static: 6 pages, 50 solutions, 100 matching rendered code blocks, downloads, links, robots, JavaScript', flush=True)
    if args.mathlib_project:
        check_compilation(args.mathlib_project, answers)
    else:
        print('Compilation not requested; use --mathlib-project to run Lean.')
