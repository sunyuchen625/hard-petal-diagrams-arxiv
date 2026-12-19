// Exact census of labelled circular words.  Compile with assertions enabled.
// Start at height 0. Only branches already containing a unit edge are pruned.
// X is read from the actual matching. All gap-preserving X paths are traced
// until a unit gap is found or the connected component is exhausted.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Census requires assertions
#endif
using namespace std;
using U = uint64_t;
using W = array<unsigned char,13>;
int n;
unsigned adj[13], inside[13][13], pairsMask[13];
U countA, countB, countC, countD, countShort, sumShort, pairsShort,
  longX, noV, sumV, noShortX, multiple, shortExit, oneExit, delayed, triggers;
struct Switch { int x,y; };
inline int inc(int x){return x+1==n ? 0:x+1;}
inline int dec(int x){return !x ? n-1:x-1;}
inline bool common(int x,int y){return adj[x]&(1u<<y);}
inline int cyclic(int j){return j>=n ? j-n:j;}
inline int previous(int j){return j?j-1:n-1;}
inline bool gapFree(const W& p){
    for(int j=0;j<n;j++) if(common(p[j],p[inc(j)])) return false;
    return true;
}
// Compute all distinct exchanges.  The two matched edges have to be
// actual traversal edges.  For every possible base inspect all other
// matching edges and check the two open height arcs separately.
int choices(const W& p,Switch* out,int &shortCount,bool& longFound){
    int m=0; shortCount=0; longFound=false;
    int pos[13];
    for(int i=0;i<n;i++) pos[p[i]]=i;
    for(int i=0;i<n;i++)for(int flip=0;flip<2;flip++){
        int x=p[i], y=p[inc(i)];
        if(flip) swap(x,y);
        int a=(y-x+n)%n-3;
        if(a<0||a>(n-5)/2) continue;
        int j=pos[inc(x)], k=pos[dec(y)];
        if(inc(j)!=k){if(inc(k)!=j) continue; j=k;}
        unsigned bases=pairsMask[i]&pairsMask[j];
        if(!bases)continue;
        unsigned open=inside[inc(x)][dec(y)];
        while(bases){
            int b=__builtin_ctz(bases);
            bases&=bases-1;
            bool ok=true;
            for(int t=1;t<n;t+=2){
                int l=cyclic(b+t);
                if(l==i||l==j)continue;
                if(((open>>p[l])^(open>>p[inc(l)]))&1u){ok=false;break;}
            }
            if(!ok)continue;
            assert(a!=0 && a!=2);
            if(a==1){assert(p[b]==inc(inc(x)));shortCount++;}
            else longFound=true;
            out[m++]={x,dec(y)};
            break;
        }
    }
    return m;
}
W applySwitch(const W& p, Switch s){
    W q{};
    for(int i=0;i<n;i++){
        int z=p[i];
        if(z==s.x||z==s.y)z=inc(z);
        else if(z==inc(s.x)||z==inc(s.y))z=dec(z);
        q[i]=z;
    }
    return q;
}
// Rotating/reversing the entire diagram merely conjugates this list of switches.
// Height names are kept throughout this search. No canonical sorting is needed.
bool canDrop(const W& root,Switch *first,int total){
    vector<W> queue{root};
    Switch moves[26];
    for(size_t b=0;b<queue.size();b++){
        int t; bool l; Switch *list=b?moves:first;
        int size=b?choices(queue[b],moves,t,l):total;
        for(int i=0;i<size;i++){
            auto y=applySwitch(queue[b],list[i]);
            assert(applySwitch(y,list[i])==queue[b]);
            if(!gapFree(y))return true;
            if(find(queue.begin(),queue.end(),y)==queue.end())queue.push_back(y);
        }
    }
    return false;
}
bool clearChords(const W& p,int& v){
    int pos[13];
    for(int i=0;i<n;i++)pos[p[i]]=i;
    v=0;
    for(int i=0;i<n;i++){
        int x=p[i],y=p[inc(i)];
        if(inc(inc(x))!=y)swap(x,y);
        if(inc(inc(x))==y && (pairsMask[i]&(1u<<pos[inc(x)]))) v++;
    }
    if(v) return false;
    // For each remaining chord enforce that no matched edge crosses it.
    for(int i=0;i<n;i++){
        int x=p[i],y=p[inc(i)];
        if(inc(inc(x))==y||inc(inc(y))==x)continue;
        unsigned open=inside[x][y], mask=pairsMask[i];
        for(int j=0;j<n&&mask;j++)if(j!=i && j!=inc(i) && j!=previous(i)){
            if(((open>>p[j])^(open>>p[inc(j)]))&1u) mask&=~pairsMask[j];
        }
        if(mask)return false;
    }
    return true;
}
void record(const W& p){
    countA++;
    int v;
    bool c=clearChords(p,v);
    sumV+=v;
    if(!v)noV++;
    if(c)countC++;
    Switch list[26];int s;bool l;
    int z=choices(p,list,s,l);
    if(!z){countD++;return;}
    assert(!c);
    countB++;
    if(l)longX++;
    if(s)countShort++;
    else noShortX++;
    if(s>1)multiple++;
    sumShort+=s;pairsShort+=s*(s-1)/2;
    bool shortNow=false, now=false;
    for (int i=0;i<z;i++){
        auto step=list[i];
        bool exits=!gapFree(applySwitch(p,step));
        now|=exits;
        if(step.y!=inc(inc(inc(step.x))))continue;
        int pos[13];
        for(int j=0;j<n;j++)pos[p[j]]=j;
        auto edge=[&](int a,int b){
            int j=pos[(step.x+a+n)%n], k=pos[(step.x+b+n)%n];
            return inc(j)==k || inc(k)==j;
        };
        int hits=edge(0,2)+edge(4,2)+edge(1,-1)+edge(3,5);
        assert(exits==(hits>0));
        triggers+=hits;
        shortNow|=exits;
    }
    bool escape=canDrop(p,list,z);
    if(!escape)countD++;
    assert(!now||escape);
    shortExit+=shortNow;
    oneExit+=now;
    delayed+=escape&&!now;
}
void visit(W& p,int h,unsigned todo){
    if(!todo){if(!common(p[n-1],0))record(p);return;}
    for(unsigned bit=todo&~adj[p[h-1]];bit;bit&=bit-1){
        int t=__builtin_ctz(bit);
        p[h]=t;
        visit(p,h+1,todo^(1u<<t));
    }
}
int main(int argc,char** argv){
    assert(argc==2);
    n=atoi(argv[1]); assert(n>=5 && n<=13 && n%2==1);
    for(int x=0;x<n;x++){
        adj[x]=(1u<<inc(x))|(1u<<dec(x));
        for(int y=0;y<n;y++)for(int t=inc(x);t!=y;t=inc(t))inside[x][y]|=1u<<t;
        for(int t=1;t<n;t+=2)pairsMask[x]|=1u<<((x+n-t)%n);
    }
    W p{}; visit(p,1,(1u<<n)-2);
    if(n==9)assert(countA==3106 && countB==576 && sumShort==720 && countC==964);
    assert(countC<=countA-countB && countA-countB<=countD && countD<=countA);
    assert(countC<=noV && countShort+noShortX==countB && sumShort>=countShort);
    assert((sumShort-countShort)<=pairsShort && sumShort%n==0 && sumV%n==0);
    assert(shortExit<=oneExit && shortExit<=triggers && oneExit+delayed==countA-countD);
    cout<<"N A AxB R D C noV sumV short sumShort pairsShort longX noShortX multiple triggers shortExit oneExit delayed\n"
        <<n<<' '<<countA<<' '<<countB<<' '<<countA-countB<<' '<<countD<<' '<<countC
        <<' '<<noV<<' '<<sumV<<' '<<countShort<<' '<<sumShort<<' '<<pairsShort<<' '
        <<longX<<' '<<noShortX<<' '<<multiple<<' '
        <<triggers<<' '<<shortExit<<' '<<oneExit<<' '<<delayed<<'\n';
}
