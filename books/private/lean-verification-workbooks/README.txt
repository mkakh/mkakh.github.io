Lean 4 形式検証演習ノート Vol.2–6（全50問）

index.html をブラウザで開くと各巻を読めます。
各巻に問題・解答の .lean ダウンロードリンクがあります。
演習ファイルの sorry は解答を記入する箇所で、完成時に残さないでください。

検証環境
- Lean 4.36.0
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- 全巻の解答ファイルと本文の解答をコンパイル確認済み。
- 問題ファイルは意図的な sorry の警告を含む演習用テンプレートです。
- 必要な Mathlib モジュールを明示して読み込みます。

環境の再現（Git と elan を導入済みの端末）
1. ZIP を展開し、lean-toolchain と lakefile.toml があるディレクトリへ移動。
2. lake update
3. lake exe cache get
4. lake env lean vol2_solutions.lean
   同様に vol3_solutions.lean ～ vol6_solutions.lean を検証できます。

本教材は独自の学習用問題集であり、公式教材の演習ではありません。
証明は各問題に示した定義と仮定の範囲に限ります。
partial_fixpoint の数学的な成功結果と実装の実時間停止性は区別してください。
