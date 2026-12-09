#include <bits/stdc++.h>
using namespace std;
using ll=long long;
namespace A01_01 {
ll solve(const vector<int>& a) {
    map<int,ll> cnt;
    ll ans=0;
    for(int x:a) { ans+=cnt[x]; ++cnt[x]; }
    return ans;
}
void test(){ assert(solve({3,1,3,3,1})==4); assert(solve({1})==0); assert(solve(vector<int>(200000,1))==19999900000LL); }
}
namespace A01_02 {
ll solve(vector<ll> a,ll K) {
    sort(a.begin(),a.end());
    int l=0,r=(int)a.size()-1; ll ans=0;
    while(l<r) {
        if(a[l]+a[r]<=K) { ans+=r-l; ++l; }
        else --r;
    }
    return ans;
}
void test(){ assert(solve({4,1,3,2},5)==4); assert(solve({-3,-2,1},-4)==1); }
}
namespace A01_03 {
bool solve(const vector<ll>& A,const vector<ll>& B,vector<ll> C,ll K) {
    sort(C.begin(),C.end());
    for(ll a:A) for(ll b:B)
        if(binary_search(C.begin(),C.end(),K-a-b)) return true;
    return false;
}
void test(){ assert(solve({1,4},{2,9},{3,7},13)); assert(!solve({1},{2},{3},7)); }
}
namespace A02_01 {
ll solve(int n,const vector<tuple<int,int,ll>>& q) {
    vector<ll> d(n+1); ll cur=0,ans=LLONG_MIN;
    for(auto [l,r,x]:q) { d[l]+=x; d[r]-=x; }
    for(int i=0;i<n;++i) { cur+=d[i]; ans=max(ans,cur); }
    return ans;
}
void test(){ assert(solve(5,{{0,3,2},{2,5,4},{1,4,-1}})==5); assert(solve(2,{{0,2,-5}})==-5); }
}
namespace A02_02 {
int solve(const vector<ll>& a,ll K) {
    int l=0,ans=0; ll sum=0;
    for(int r=0;r<(int)a.size();++r) {
        sum+=a[r];
        while(sum>K) sum-=a[l++];
        ans=max(ans,r-l+1);
    }
    return ans;
}
void test(){ assert(solve({2,1,3,1,1},5)==3); assert(solve({5},0)==0); assert(solve({0,0},0)==2); }
}
namespace A02_03 {
ll solve(const vector<ll>& a,ll K) {
    map<ll,ll> cnt; cnt[0]=1;
    ll s=0,ans=0;
    for(ll x:a) { s+=x; ans+=cnt[s-K]; ++cnt[s]; }
    return ans;
}
void test(){ assert(solve({1,-1,1,-1},0)==4); assert(solve({0,0,0},0)==6); }
}
namespace A03_01 {
ll solve(vector<ll> x,int k) {
    sort(x.begin(),x.end());
    auto ok=[&](ll d){
        int c=1; ll last=x[0];
        for(int i=1;i<(int)x.size();++i)
            if(x[i]-last>=d) { last=x[i]; ++c; }
        return c>=k;
    };
    ll lo=0,hi=x.back()-x.front()+1;
    while(hi-lo>1) { ll m=lo+(hi-lo)/2; if(ok(m)) lo=m; else hi=m; }
    return lo;
}
void test(){ assert(solve({0,3,4,8,12},3)==4); assert(solve({2,7},2)==5); }
}
namespace A03_02 {
ll solve(const vector<ll>& a,int k) {
    ll lo=*max_element(a.begin(),a.end())-1;
    ll hi=accumulate(a.begin(),a.end(),0LL);
    auto ok=[&](ll cap){
        int blocks=1; ll s=0;
        for(ll x:a) {
            if(x>cap) return false;
            if(s+x>cap) { ++blocks; s=0; }
            s+=x;
        }
        return blocks<=k;
    };
    while(hi-lo>1) { ll m=lo+(hi-lo)/2; if(ok(m)) hi=m; else lo=m; }
    return hi;
}
void test(){ assert(solve({7,2,5,10,8},2)==18); assert(solve({3,4},1)==7); assert(solve({3,4},2)==4); }
}
namespace A03_03 {
int solve(vector<pair<ll,ll>> jobs) {
    sort(jobs.begin(),jobs.end(),[](auto a,auto b){return a.second<b.second;});
    ll end=LLONG_MIN; int ans=0;
    for(auto [l,r]:jobs) if(l>=end) { ++ans; end=r; }
    return ans;
}
void test(){ assert(solve({{0,4},{1,2},{2,3},{3,5}})==3); assert(solve({{-5,-2},{-2,0}})==2); }
}
namespace A04_01 {
vector<int> solve(const vector<vector<int>>& g,const vector<int>& S) {
    vector<int> d(g.size(),-1); queue<int> q;
    for(int s:S) if(d[s]<0) { d[s]=0; q.push(s); }
    while(!q.empty()) {
        int v=q.front(); q.pop();
        for(int u:g[v]) if(d[u]<0) { d[u]=d[v]+1; q.push(u); }
    }
    return d;
}
void test(){ assert(solve({{1},{0,2},{1,3},{2,4},{3}},{0,4})==vector<int>({0,1,2,1,0})); }
}
namespace A04_02 {
int solve(const vector<vector<int>>& g,int s,int t) {
    vector<array<int,2>> d(g.size(),{-1,-1}); queue<pair<int,int>> q;
    d[s][0]=0; q.push({s,0});
    while(!q.empty()) {
        auto [v,p]=q.front(); q.pop();
        for(int u:g[v]) if(d[u][1-p]<0) {
            d[u][1-p]=d[v][p]+1; q.push({u,1-p});
        }
    }
    return d[t][0];
}
void test(){ assert(solve({{1,2},{0,2},{0,1}},0,1)==2); assert(solve({{1},{0}},0,1)==-1); assert(solve({{}},0,0)==0); }
}
namespace A04_03 {
int solve(const vector<vector<pair<int,int>>>& g,int s,int t) {
    const int INF=INT_MAX; vector<int> d(g.size(),INF); vector<char> done(g.size());
    deque<int> q; d[s]=0; q.push_back(s);
    while(!q.empty()) {
        int v=q.front(); q.pop_front();
        if(done[v]) continue;
        done[v]=1;
        for(auto [u,w]:g[v]) if(d[v]+w<d[u]) {
            d[u]=d[v]+w;
            if(w==0) q.push_front(u); else q.push_back(u);
        }
    }
    return d[t]==INF?-1:d[t];
}
void test(){ assert(solve({{{1,1},{2,0}},{{3,1}},{{1,0}},{}},0,3)==1); assert(solve({{},{}},0,1)==-1); }
}
namespace A05_01 {
ll solve(const vector<ll>& a) {
    ll skip=0,take=LLONG_MIN/4;
    for(ll x:a) { ll ns=max(skip,take),nt=skip+x; skip=ns; take=nt; }
    return max(skip,take);
}
void test(){ assert(solve({5,1,4,9,2})==14); assert(solve({-4,-5})==0); }
}
namespace A05_02 {
optional<ll> solve(const vector<pair<int,ll>>& items,int W) {
    const ll NEG=LLONG_MIN/4; vector<ll> dp(W+1,NEG); dp[0]=0;
    for(auto [c,v]:items) for(int b=W;b>=c;--b)
        if(dp[b-c]!=NEG) dp[b]=max(dp[b],dp[b-c]+v);
    if(dp[W]==NEG) return nullopt;
    return dp[W];
}
void test(){ assert(solve({{2,5},{3,8},{4,10}},5)==13); assert(!solve({{2,5}},4)); assert(solve({{1,-4}},1)==-4); assert(solve({},0)==0); }
}
namespace A05_03 {
optional<ll> solve(const vector<vector<pair<int,ll>>>& g,int s,int t) {
    int n=g.size(); vector<int> indeg(n); queue<int> q;
    for(auto &es:g) for(auto [u,w]:es) ++indeg[u];
    for(int i=0;i<n;++i) if(indeg[i]==0) q.push(i);
    const ll NEG=LLONG_MIN/4; vector<ll> dp(n,NEG); dp[s]=0;
    while(!q.empty()) {
        int v=q.front(); q.pop();
        for(auto [u,w]:g[v]) {
            if(dp[v]!=NEG) dp[u]=max(dp[u],dp[v]+w);
            if(--indeg[u]==0) q.push(u);
        }
    }
    if(dp[t]==NEG) return nullopt;
    return dp[t];
}
void test(){ assert(solve({{{1,3},{2,2}},{{3,-1}},{{3,4}},{}},0,3)==6); assert(!solve({{},{}},0,1)); }
}
namespace A06_01 {
struct DSU {
    vector<int> p;
    DSU(int n):p(n,-1){}
    int root(int x){return p[x]<0?x:p[x]=root(p[x]);}
    void unite(int x,int y){
        x=root(x); y=root(y); if(x==y)return;
        if(p[x]>p[y]) swap(x,y);
        p[x]+=p[y]; p[y]=x;
    }
};
vector<bool> solve(int n,const vector<array<int,3>>& ops) {
    DSU d(n); vector<bool> ans;
    for(auto [type,u,v]:ops)
        if(type==0) d.unite(u,v); else ans.push_back(d.root(u)==d.root(v));
    return ans;
}
void test(){ assert(solve(4,{{0,0,1},{1,0,2},{0,1,2},{1,0,2}})==vector<bool>({false,true})); }
}
namespace A06_02 {
struct BIT {
    vector<ll> t;
    BIT(int n):t(n+1,0){}
    void add(int i,ll x){for(++i;i<(int)t.size();i+=i&-i)t[i]+=x;}
    ll sum(int r){ll s=0;for(;r>0;r-=r&-r)s+=t[r];return s;}
};
vector<ll> solve(int n,const vector<tuple<int,int,ll>>& ops) {
    BIT b(n); vector<ll> ans;
    for(auto [type,i,x]:ops)
        if(type==0)b.add(i,x);else ans.push_back(b.sum((int)x)-b.sum(i));
    return ans;
}
void test(){ assert(solve(4,{{0,1,5},{0,3,2},{1,1,4},{0,1,-3},{1,0,2}})==vector<ll>({7,2})); assert(solve(1,{{1,0,0}})==vector<ll>({0})); }
}
namespace A06_03 {
struct Seg {
    int n=1,sz; vector<ll> t;
    Seg(const vector<ll>& a):sz(a.size()){
        while(n<sz) n*=2;
        t.assign(2*n,LLONG_MIN);
        for(int i=0;i<sz;++i)t[n+i]=a[i];
        for(int i=n-1;i;--i)t[i]=max(t[2*i],t[2*i+1]);
    }
    void set(int i,ll x){for(t[i+=n]=x;i>1;){i/=2;t[i]=max(t[2*i],t[2*i+1]);}}
    int find(int l,ll x,int v,int a,int b){
        if(b<=l || t[v]<x)return -1;
        if(b-a==1)return a<sz?a:-1;
        int m=(a+b)/2,z=find(l,x,2*v,a,m);
        return z<0?find(l,x,2*v+1,m,b):z;
    }
};
vector<int> solve(const vector<ll>& a,const vector<tuple<int,int,ll>>& ops) {
    Seg s(a); vector<int> ans;
    for(auto [type,i,x]:ops)
        if(type==0)s.set(i,x);else ans.push_back(s.find(i,x,1,0,s.n));
    return ans;
}
void test(){ assert(solve({1,5,2,8},{{1,1,6},{0,1,7},{1,1,6}})==vector<int>({3,1})); assert(solve({-8},{{1,0,-9},{1,1,-9}})==vector<int>({0,-1})); }
}
namespace A07_01 {
int solve(const vector<vector<int>>& g,const vector<int>& c) {
    int k=c.size(),n=g.size(),INF=1e9;
    vector<vector<int>> dist(k,vector<int>(k,INF));
    for(int i=0;i<k;++i){
        vector<int> d(n,-1); queue<int> q; d[c[i]]=0;q.push(c[i]);
        while(!q.empty()){
            int v=q.front();q.pop();
            for(int u:g[v])if(d[u]<0){d[u]=d[v]+1;q.push(u);}
        }
        for(int j=0;j<k;++j)if(d[c[j]]>=0)dist[i][j]=d[c[j]];
    }
    vector<vector<int>> dp(1<<k,vector<int>(k,INF));
    for(int i=0;i<k;++i)dp[1<<i][i]=0;
    for(int m=1;m<(1<<k);++m)for(int i=0;i<k;++i)if(dp[m][i]<INF)
        for(int j=0;j<k;++j)if(!(m>>j&1)&&dist[i][j]<INF)
            dp[m|1<<j][j]=min(dp[m|1<<j][j],dp[m][i]+dist[i][j]);
    int ans=*min_element(dp.back().begin(),dp.back().end());
    return ans==INF?-1:ans;
}
void test(){ assert(solve({{1},{0,2},{1,3},{2,4},{3}},{0,2,4})==4); assert(solve({{},{}},{0,1})==-1); assert(solve({{}},{0})==0); }
}
namespace A07_02 {
vector<int> solve(int n,const vector<pair<int,int>>& edges,const vector<int>& del) {
    vector<int> p(n,-1); int components=n;
    function<int(int)> root=[&](int x){return p[x]<0?x:p[x]=root(p[x]);};
    auto unite=[&](int x,int y){
        x=root(x);y=root(y);if(x==y)return;
        if(p[x]>p[y]) swap(x,y);
        p[x]+=p[y]; p[y]=x; --components;
    };
    vector<char> gone(edges.size()); for(int i:del)gone[i]=1;
    for(int i=0;i<(int)edges.size();++i)if(!gone[i])unite(edges[i].first,edges[i].second);
    vector<int> ans(del.size());
    for(int j=(int)del.size()-1;j>=0;--j){
        ans[j]=components;auto [u,v]=edges[del[j]];unite(u,v);
    }
    return ans;
}
void test(){ assert(solve(4,{{0,1},{1,2},{2,3},{0,3}},{1,3,0})==vector<int>({1,2,3})); assert(solve(2,{{0,1},{0,1}},{0,1})==vector<int>({1,2})); }
}
namespace A07_03 {
ll solve(const vector<vector<pair<int,ll>>>& g,int s,int t) {
    const ll INF=LLONG_MAX/4; vector<array<ll,2>> d(g.size(),{INF,INF});
    using Node=tuple<ll,int,int>;priority_queue<Node,vector<Node>,greater<Node>> pq;
    d[s][0]=0;pq.push({0,s,0});
    while(!pq.empty()){
        auto [cost,v,b]=pq.top();pq.pop();if(cost!=d[v][b])continue;
        auto relax=[&](int u,int nb,ll nc){if(nc<d[u][nb]){d[u][nb]=nc;pq.push({nc,u,nb});}};
        for(auto [u,w]:g[v]){relax(u,b,cost+w);if(!b)relax(u,1,cost+w/2);}
    }
    ll ans=min(d[t][0],d[t][1]);return ans==INF?-1:ans;
}
void test(){ assert(solve({{{1,8},{2,13}},{{2,8}},{}},0,2)==6); assert(solve({{},{}},0,1)==-1); }
}
namespace A08_01 {
ll solve(const vector<ll>& a,int L,int R) {
    int n=a.size();vector<ll> p(n+1);for(int i=0;i<n;++i)p[i+1]=p[i]+a[i];
    multiset<ll> s; ll ans=LLONG_MIN;
    for(int r=L;r<=n;++r){
        s.insert(p[r-L]);
        if(r-R-1>=0)s.erase(s.find(p[r-R-1]));
        ans=max(ans,p[r]-*s.begin());
    }
    return ans;
}
void test(){ assert(solve({3,-5,4,2,-1},2,3)==6); assert(solve({-2,-3},1,2)==-2); assert(solve({0,0,0},1,1)==0); }
}
namespace A08_02 {
ll solve(vector<tuple<ll,ll,ll>> jobs) {
    sort(jobs.begin(),jobs.end(),[](auto a,auto b){return get<1>(a)<get<1>(b);});
    int n=jobs.size();vector<ll> ends,dp(n+1);
    for(auto [l,r,w]:jobs)ends.push_back(r);
    for(int i=0;i<n;++i){
        auto [l,r,w]=jobs[i];int j=upper_bound(ends.begin(),ends.begin()+i,l)-ends.begin();
        dp[i+1]=max(dp[i],dp[j]+w);
    }
    return dp[n];
}
void test(){ assert(solve({{0,4,12},{1,2,3},{2,3,4},{3,5,4}})==12); assert(solve({{0,2,5},{2,3,6}})==11); assert(solve({{0,1,-5}})==0); }
}
namespace A08_03 {
pair<int,int> solve(const vector<string>& g) {
    int h=g.size(),w=g[0].size(),n=h*w,s=-1,t=-1,MOD=1000000007;
    for(int i=0;i<n;++i){if(g[i/w][i%w]=='S')s=i;if(g[i/w][i%w]=='T')t=i;}
    vector<array<int,2>> d(n,{-1,-1}),ways(n,{0,0});queue<pair<int,int>> q;
    d[s][0]=0;ways[s][0]=1;q.push({s,0});
    int dy[]={1,-1,0,0},dx[]={0,0,1,-1};
    while(!q.empty()){
        auto [v,b]=q.front();q.pop();
        for(int k=0;k<4;++k){
            int y=v/w+dy[k],x=v%w+dx[k];if(y<0||y>=h||x<0||x>=w)continue;
            int u=y*w+x,nb=b+(g[y][x]=='#');if(nb>1)continue;
            int nd=d[v][b]+1;
            if(d[u][nb]<0){d[u][nb]=nd;q.push({u,nb});}
            if(d[u][nb]==nd)ways[u][nb]=(ways[u][nb]+ways[v][b])%MOD;
        }
    }
    int best=INT_MAX,count=0;
    for(int b=0;b<2;++b)if(d[t][b]>=0)best=min(best,d[t][b]);
    if(best==INT_MAX)return {-1,0};
    for(int b=0;b<2;++b)if(d[t][b]==best)count=(count+ways[t][b])%MOD;
    return {best,count};
}
void test(){ assert((solve({"S#T","..."})==pair<int,int>{2,1})); assert((solve({"S.",".T"})==pair<int,int>{2,2})); assert((solve({"S##T"})==pair<int,int>{-1,0})); assert((solve({"S#",".T"})==pair<int,int>{2,2})); }
}
void differential_tests(){
    mt19937 rng(20261204);
    auto rnd=[&](int a,int b){return a+(int)(rng()%(b-a+1));};
    for(int rep=0;rep<500;++rep){
        int n=rnd(1,9);vector<ll>a(n);for(auto &x:a)x=rnd(-6,6);
        ll k=rnd(-10,10),pairs=0,sub=0,best=LLONG_MIN;
        int L=rnd(1,n),R=rnd(L,n);
        for(int i=0;i<n;++i){
            for(int j=i+1;j<n;++j)pairs+=(a[i]+a[j]<=k);
            ll v=0;for(int j=i;j<n;++j){v+=a[j];sub+=(v==k);if(j-i+1>=L&&j-i+1<=R)best=max(best,v);}
        }
        assert(A01_02::solve(a,k)==pairs);
        assert(A02_03::solve(a,k)==sub);
        assert(A08_01::solve(a,L,R)==best);
        ll noadj=0;for(int m=0;m<(1<<n);++m){if(m&(m<<1))continue;ll v=0;for(int i=0;i<n;++i)if(m>>i&1)v+=a[i];noadj=max(noadj,v);}
        assert(A05_01::solve(a)==noadj);
        vector<tuple<int,int,ll>>ops;vector<int>want;auto b=a;
        for(int i=0;i<20;++i){int type=rnd(0,1),l=rnd(0,n-(type==0));ll x=rnd(-7,7);ops.push_back({type,l,x});if(type==0)b[l]=x;else{int z=-1;for(int j=l;j<n;++j)if(b[j]>=x){z=j;break;}want.push_back(z);}}
        assert(A06_03::solve(a,ops)==want);
        vector<tuple<ll,ll,ll>> jobs;for(int i=0;i<n;++i){int l=rnd(-3,6);jobs.push_back({l,l+rnd(1,4),rnd(-5,10)});}
        ll mx=0;for(int m=0;m<(1<<n);++m){bool ok=true;ll v=0;for(int i=0;i<n;++i)if(m>>i&1){auto [l,r,w]=jobs[i];v+=w;for(int j=i+1;j<n;++j)if(m>>j&1){auto [ll_,rr,ww]=jobs[j];(void)ww;if(max(l,ll_)<min(r,rr))ok=false;}}if(ok)mx=max(mx,v);}
        assert(A08_02::solve(jobs)==mx);
        int W=rnd(0,12);vector<pair<int,ll>>items;for(int i=0;i<n&&W>0;++i)items.push_back({rnd(1,W),rnd(-8,10)});
        optional<ll>opt;for(int m=0;m<(1<<(int)items.size());++m){int c=0;ll v=0;for(int i=0;i<(int)items.size();++i)if(m>>i&1){c+=items[i].first;v+=items[i].second;}if(c==W&&(!opt||v>*opt))opt=v;}
        assert(A05_02::solve(items,W)==opt);
        vector<vector<pair<int,int>>>g(n);vector<vector<int>>d(n,vector<int>(n,10000));for(int i=0;i<n;++i){d[i][i]=0;for(int j=0;j<n;++j)if(rnd(0,3)==0){int w=rnd(0,1);g[i].push_back({j,w});d[i][j]=min(d[i][j],w);}}for(int v=0;v<n;++v)for(int i=0;i<n;++i)for(int j=0;j<n;++j)d[i][j]=min(d[i][j],d[i][v]+d[v][j]);int t=rnd(0,n-1);assert(A04_03::solve(g,0,t)==(d[0][t]==10000?-1:d[0][t]));
    }
    cout<<"Differential tests: 8 algorithms x 500 cases passed\n";
}
int main(){
 A01_01::test();
 A01_02::test();
 A01_03::test();
 A02_01::test();
 A02_02::test();
 A02_03::test();
 A03_01::test();
 A03_02::test();
 A03_03::test();
 A04_01::test();
 A04_02::test();
 A04_03::test();
 A05_01::test();
 A05_02::test();
 A05_03::test();
 A06_01::test();
 A06_02::test();
 A06_03::test();
 A07_01::test();
 A07_02::test();
 A07_03::test();
 A08_01::test();
 A08_02::test();
 A08_03::test();
 cout<<"All 24 sample/boundary test groups passed\n";
 differential_tests();
}
