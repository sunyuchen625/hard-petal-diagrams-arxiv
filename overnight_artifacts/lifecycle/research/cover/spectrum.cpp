// Exact cyclic-word counts on A. Input sizes 5,7,...,15.
// Reduction by a shortest height step, followed by an orbit-weighted
// enumeration. In every exchange search keep all height and position labels.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error This calculation uses assertions.
#endif
using namespace std;
constexpr int M=15;
using Word=array<uint8_t,M>;
using Count=uint64_t;
using Key=array<int,6>;
int n,full,mindist;
int up[M],down[M],dist[M][M],delta[M][M],closeSet[1<<M],matching[M],stepMask[M];
int cover[1<<M],orbits[1<<M];
Count reached=0,classes=0,sumWeights=0;
map<Key,Count> hist;
Word p;
int low(int set){return __builtin_ctz(unsigned(set));}
int sizeOf(int set){return __builtin_popcount(unsigned(set));}
int bit(int a){return 1<<a;}

void initialize(){
    full=bit(n)-1;
    for(int i=0;i<n;i++){
        up[i]=(i+1)%n;
        down[i]=(i+n-1)%n;
        for(int j=0;j<n;j++){
            delta[i][j]=(j+n-i)%n;
            dist[i][j]=min(abs(j-i),n-abs(j-i));
            if(delta[i][j]%2==1)matching[j]|=bit(i);
        }
    }
    for(int set=0;set<=full;set++){
        closeSet[set]=full;
        for(int i=0;i<n;i++)
            if(((set>>i)^(set>>up[i]))&1)closeSet[set]&=~matching[i];
        if(set==full)cover[set]=(n+1)/2;
        else{
            int a=low(full^set),run=0;
            for(int i=up[a];;i=up[i]){
                if(set&bit(i))run++;
                else{cover[set]+=(run+1)/2;run=0;}
                if(i==a)break;
            }
        }
    }
    // Another check of all masks against the vertex-cover definition.
    fill(orbits,orbits+full+1,n+1);
    for(int take=0;take<=full;take++){
        int incident=take|(take>>1)|((take&1)<<(n-1));
        orbits[incident]=min(orbits[incident],sizeOf(take));
    }
    for(int set=full;set>=0;set--){
        for(int m=set;m;m&=m-1)orbits[set^(m&-m)]=min(orbits[set^(m&-m)],orbits[set]);
        assert(orbits[set]==cover[set]);
    }
}

struct Flip{ int a,b; };
struct Info{
    int edges=0,mid=0,outer=0,len=0;
    Flip moves[2*M]{};
};

Info analyze(const Word& v){
    Info a;
    int below[M+1]={},allowed[M]={};
    for(int i=0;i<n;i++)below[v[i]+1]=bit(i);
    for(int j=1;j<=n;j++)below[j]^=below[j-1];
    for(int i=0;i<n;i++){
        int x=v[i],y=v[up[i]];
        if(y<x)swap(x,y);
        int inner=below[y]^below[x+1];
        int ok=matching[i]&closeSet[inner];
        if(ok){
            allowed[i]=ok;
            a.edges|=bit(i);
            int d=dist[x][y];
            assert(d>=2 && d!=3);
            if(d==2)a.mid|=bit(i);
            if(d==4)a.outer|=bit(i);
        }
    }
    for(int e=a.edges;e;e&=e-1){
        int i=low(e),x=v[i],y=v[up[i]];
        for(int f=e&(e-1);f;f&=f-1){
            int j=low(f);
            if(!(allowed[i]&allowed[j]))continue;
            int edge=bit(v[j])|bit(v[up[j]]);
            if(edge==(bit(up[x])|bit(down[y])))a.moves[a.len++]={x,down[y]};
            if(edge==(bit(up[y])|bit(down[x])))a.moves[a.len++]={y,down[x]};
        }
    }
    assert(a.len<=2*n);
    return a;
}
bool permitted(const Word& w){
    for(int i=0;i<n;i++)if(dist[w[i]][w[up[i]]]==1)return false;
    return true;
}

int status(const Info& initial){
    // 0 rigid, 1 has exchanges but no descent at cap n,
    // 2 one exchange suffices, 3 a descent needs more exchanges.
    if(!initial.len)return 0;
    vector<Word> seen{p};
    for(size_t pos=0;pos<seen.size();pos++){
        Info a=pos==0?initial:analyze(seen[pos]);
        for(int t=0;t<a.len;t++){
            auto [x,y]=a.moves[t];
            Word z=seen[pos];
            for(int j=0;j<n;j++){
                int h=z[j];
                if(h==x||h==y)z[j]=up[h];
                else if(h==up[x]||h==up[y])z[j]=down[h];
            }
            if(!permitted(z))return pos?3:2;
            if(find(seen.begin(),seen.end(),z)==seen.end())seen.push_back(z);
        }
    }
    return 1;
}
int weight(){
    int equal=1;
    for(int i=1;i<n;i++){
        int a=p[i],b=p[up[i]];
        if(dist[a][b]!=mindist)continue;
        int d=delta[a][b]==mindist?1:-1;
        int first=d==1?i:up[i],idx=d==1?up[i]:i;
        int j=2;
        for(;j<n;j++){
            idx=d==1?up[idx]:down[idx];
            int v=delta[p[first]][p[idx]];
            if(v<p[j])return 0;
            if(v>p[j])break;
        }
        equal+=(j==n);
    }
    assert(2*n%equal==0);
    return 2*n/equal;
}
void record(){
    reached++;
    int w=weight();
    if(!w)return;
    classes++;
    sumWeights+=w;
    Info a=analyze(p);
    int code=status(a);
    int t=cover[a.edges],b=cover[a.mid|a.outer];
    assert(!code||t>=2);
    assert(t>=b && (!a.outer||b>=1));
    hist[Key{t,sizeOf(a.mid),sizeOf(a.outer),b,sizeOf(a.edges),code}]+=w;
}
void walk(int len,int available){
    int choices=stepMask[p[len-1]]&available;
    if(len==n-1)choices&=stepMask[0];
    for(int cs=choices;cs;cs&=cs-1){
        int a=low(cs);
        p[len]=uint8_t(a);
        if(len==n-1)record();
        else walk(len+1,available^bit(a));
    }
}
int main(int argc,char**argv){
    assert(argc==2);
    n=atoi(argv[1]);
    assert(5<=n&&n<=M&&n%2==1);
    initialize();
    for(mindist=2;mindist<=n/2;mindist++){
        fill(stepMask,stepMask+n,0);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(dist[i][j]>=mindist)
            stepMask[i]|=bit(j);
        p[0]=0;
        p[1]=uint8_t(mindist);
        walk(2,full^1^bit(mindist));
        cerr<<n<<" d<="<<mindist<<" terminal "<<reached<<" classes "<<classes<<" A "<<sumWeights<<'\n';
    }
    for(auto&[k,v]:hist){
        cout<<n;
        for(int x:k)cout<<' '<<x;
        cout<<' '<<v<<'\n';
    }
}
