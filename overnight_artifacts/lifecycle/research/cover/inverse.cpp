// A second census, using inverse-permutation necklaces and linear colour runs.
// This file does not use the first census, its representatives or its masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Assertions are required.
#endif

using namespace std;
constexpr int bound=15;
using Pos=array<int,bound>;
using Weight=uint64_t;
using Mark=pair<int,int>;
using Vector=array<int,6>;
using Actions=set<Mark>;
int n,full,mask;
int nextPos[bound],prevPos[bound],reduce2[2*bound],atDist[bound][bound];
int eligible[bound][bound],off[bound],distances[bound][bound];
int cost[1<<bound],isolated[1<<(bound-2)];
int steps[bound+1];
Pos where{};
Weight cycles=0,withAction=0,weightSum=0;
map<Vector,Weight> table;

int bit(int i){return 1<<i;}
int countBits(int x){return __builtin_popcount(unsigned(x));}

void setup(){
    full=bit(n)-1;
    mask=bit(n-2)-1;
    for(int k=0;k<2*n;k++)reduce2[k]=k%n;
    for(int i=0;i<n;i++){
        nextPos[i]=(i+1)%n;
        prevPos[i]=(i+n-1)%n;
        off[i]=(i+2)%n;
        for(int j=0;j<n;j++){
            distances[i][j]=min(abs(i-j),n-abs(i-j));
            atDist[i][(j+n-i)%n]=j;
            for(int t=2;t<=n-2;t++)if(t>=j)eligible[i][j]|=bit((i+t)%n);
        }
    }
    for(int c=0;c<=mask;c++){
        int odd=0;
        for(int a=0;a<n-2;){
            int b=a+1;
            while(b<n-2&&((c>>a)&1)==((c>>b)&1))b++;
            odd+=(b-a)&1;
            a=b;
        }
        assert(odd%2==1);
        isolated[c]=int(odd==1);
    }
    // Cover the first uncovered edge, either at its tail or at its head.
    for(int edges=1;edges<=full;edges++){
        int e=__builtin_ctz(unsigned(edges));
        int smaller=edges^bit(e);
        cost[edges]=1+min(cost[smaller&~bit(prevPos[e])],cost[smaller&~bit(nextPos[e])]);
    }
    assert(!cost[0]&&cost[full]==(n+1)/2);
}

bool inA(const Pos& pos){
    for(int i=0;i<n;i++)if(distances[pos[i]][pos[nextPos[i]]]==1)return false;
    return true;
}

Actions exchanges(const Pos& pos){
    // Read the actual pairs after each base. Check the interval condition
    // in each possible height cut. The returned swaps use height labels.
    int value[bound];
    for(int h=0;h<n;h++)value[pos[h]]=h;
    Actions result;
    for(int b=0;b<n;b++){
        int mate[bound];
        mate[value[b]]=-1;
        for(int t=1;t<n;t+=2){
            int u=value[reduce2[b+t]],v=value[reduce2[b+t+1]];
            mate[u]=v;
            mate[v]=u;
        }
        for(int low=0;low<n;low++){
            int top=mate[low];
            if(top<0)continue;
            int d=reduce2[top+n-low];
            if(d<3||mate[nextPos[low]]!=prevPos[top])continue;
            bool ok=true;
            for(int j=2;j<d-1;j++){
                int m=mate[atDist[low][j]];
                if(m<0)continue;
                int v=reduce2[m+n-low];
                if(v<2||v>=d-1){ok=false;break;}
            }
            if(ok)result.insert(minmax(low,prevPos[top]));
        }
    }
    return result;
}

int classify(const Pos& pos,int bad,const int label[]){
    if(cost[bad]<2)return 0;
    Actions predicted;
    for(int t=bad;t;t&=t-1){
        int i=__builtin_ctz(unsigned(t));
        int a=label[i],b=label[nextPos[i]];
        for(int r=0;r<2;r++,swap(a,b)){
            int diff=reduce2[b+n-a];
            if(diff<3)continue;
            int u=pos[nextPos[a]],v=pos[prevPos[b]];
            if(nextPos[v]==u)swap(u,v);
            if(nextPos[u]==v&&(bad&bit(u)))
                predicted.insert(minmax(a,prevPos[b]));
        }
    }
    if(predicted.empty())return 0;
    Actions start=exchanges(pos);
    assert(start==predicted);
    withAction++;
    set<Pos> reached{pos};
    vector<Pos> pending{pos};
    while(!pending.empty()){
        Pos x=pending.back();
        pending.pop_back();
        Actions moves=x==pos?start:exchanges(x);
        for(auto [lo,hi]:moves){
            Pos y=x;
            swap(y[lo],y[nextPos[lo]]);
            swap(y[hi],y[nextPos[hi]]);
            if(!inA(y))return x==pos?2:3;
            if(reached.insert(y).second)pending.push_back(y);
        }
    }
    return 1;
}

void inspect(int period){
    cycles++;
    int label[bound],below[bound+1]={};
    for(int h=0;h<n;h++){
        label[where[h]]=h;
        below[h+1]=below[h]|bit(where[h]);
    }
    int bad=0,v=0,l=0;
    for(int i=0;i<n;i++){
        int a=label[i],b=label[nextPos[i]];
        int inside=below[a]^below[b];
        // Both endpoint positions drop out of the n-2 colour bits.
        int strip=((inside|(inside<<n))>>off[i])&mask;
        if(isolated[strip]){
            bad|=bit(i);
            int d=distances[a][b];
            assert(d>1&&d!=3);
            if(d==2)v|=bit(i);
            if(d==4)l|=bit(i);
        }
    }
    int code=classify(where,bad,label);
    Vector key{cost[bad],countBits(v),countBits(l),cost[v|l],countBits(bad),code};
    table[key]+=period;
    weightSum+=period;
}

void generate(int h,int period,int available){
    // h is the next step number, starting at one. Extend a prefix of
    // a repetition of its least block by equality or a larger letter.
    if(h==n){
        int d=n-where[n-1];
        int copy=steps[n-period];
        if(d<copy||d>n-2)return;
        if(d>copy)inspect(n);
        else if(n%period==0)inspect(period);
        return;
    }
    int last=where[h-1],copy=steps[h-period];
    int options=eligible[last][copy]&available;
    if(h==n-1)options&=eligible[0][2];
    for(;options;options&=options-1){
        int i=__builtin_ctz(unsigned(options));
        where[h]=i;
        int d=reduce2[i+n-last];
        steps[h]=d;
        generate(h+1,d==copy?period:h,available^bit(i));
    }
}

int main(int argc,char**argv){
    assert(argc==2);
    n=atoi(argv[1]);
    assert(5<=n&&n<=bound&&(n&1));
    setup();
    for(int j=2;j<=n-2;j++){
        where[0]=0;
        where[1]=steps[1]=j;
        generate(2,1,full^1^bit(j));
        cerr<<n<<" min_delta_at_most "<<j<<" necklaces "<<cycles<<" with_moves "<<withAction<<" weight "<<weightSum<<'\n';
    }
    for(auto& [t,w]:table){
        cout<<n;
        for(int a:t)cout<<' '<<a;
        cout<<' '<<w<<'\n';
    }
}
