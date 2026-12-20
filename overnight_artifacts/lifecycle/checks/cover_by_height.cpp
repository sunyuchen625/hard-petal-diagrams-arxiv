// Independent count of the joint distribution for the cover theorem.
// perm[h] gives the traversal index of height h. Fold by height rotation
// and height reflection. The order of visits is never reversed.
// Crossings of chords use alternating endpoints, without the run test.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <cstdlib>
#ifdef NDEBUG
#error Do not disable assertions
#endif
constexpr int maxN=13;
int n, full, perm[maxN], label[maxN], cover[1<<maxN], parity[maxN][maxN];
int64_t table[maxN+1][maxN+1][maxN+1][maxN+1];
int cyclic(int x) {return x>=n?x-n:x<0?x+n:x;}
int cardinality(int mask){return __builtin_popcount(static_cast<unsigned>(mask));}

void setup(){
    full=(1<<n)-1;
    // A set S of traversal positions covers every edge incident with S.
    // Fill by supersets instead of decomposing into paths.
    std::fill(cover,cover+full+1,n);
    for(int s=1;s<=full;++s){
        int incident=s|(s>>1)|((s&1)<<(n-1));
        cover[incident]=std::min(cover[incident],cardinality(s));
    }
    for(int m=full;m>=0;--m)
        for(int i=0;i<n;i++)cover[m]=std::min(cover[m],cover[m|(1<<i)]);
    assert(cover[0]==1 && cover[full]==(n+1)/2);
    // parity[b][i] indicates the directed traversal edge i,i+1 in P_b.
    for(int b=0;b<n;b++) for(int j=1;j<n;j+=2)parity[b][cyclic(b+j)]=1;
}

int multiplicity(){
    // Retain exactly the lexicographically GREATEST inverse readings.
    int fix=0;
    for(int h=0;h<n;h++)for(int d:{1,-1}){
        int i=1;
        while(i<n){
            int a=cyclic(perm[cyclic(h+d*i)]-perm[h]);
            if(a>perm[i])return 0;
            if(a<perm[i])break;
            i++;
        }
        fix+=(i==n);
    }
    assert(fix&&2*n%fix==0);
    return 2*n/fix;
}

void evaluate(int mult){
    int u=0,v=0;
    for(int h=0;h<n;h++){
        label[perm[h]]=h;
        int i=perm[h],j=perm[cyclic(h+1)],k=perm[cyclic(h+2)];
        u+=abs(i-j)==1 || abs(i-j)==n-1;
        if(cyclic(i+1)==k)v+=parity[j][i];
        if(cyclic(k+1)==i)v+=parity[j][k];
    }
    // A chord is isolated if no other matching edge separates its ends.
    int crosses[maxN]={};
    for(int i=0;i<n;i++){
        int a=label[i],b=label[cyclic(i+1)];
        if(a>b)std::swap(a,b);
        int middle=(1<<b)-(2<<a);
        for(int j=i+1;j<n;j++){
            if(j==i+1 || (i==0 && j==n-1))continue;
            int r=label[j],s=label[cyclic(j+1)];
            if(((middle>>r)^(middle>>s))&1) {
                crosses[i]|=1<<j;
                crosses[j]|=1<<i;
            }
        }
    }
    int bad=0;
    for(int b=0;b<n;b++){
        int matching=0;
        for(int d=1;d<n;d+=2)matching|=1<<cyclic(b+d);
        int left=matching&~bad;
        while(left){
            int e=__builtin_ctz(static_cast<unsigned>(left));
            left&=left-1;
            if(!(crosses[e]&matching))bad|=1<<e;
        }
    }
    assert(u+v<=cardinality(bad));
    table[u][v][cardinality(bad)][cover[bad]]+=mult;
}

int main(int argc,char **argv){
    assert(argc==2);n=std::atoi(argv[1]);
    assert(n>=5&&n<=maxN&&n%2);
    setup();std::iota(perm,perm+n,0);
    do{
        if(perm[1]>=n/2+1){
            int mult=multiplicity();
            if(mult)evaluate(mult);
        }
    }while(std::next_permutation(perm+1,perm+n));
    for(int u=0;u<=n;u++)for(int v=0;v<=n;v++)
        for(int z=0;z<=n;z++)for(int h=1;h<=n;h++)
        if(table[u][v][z][h])
            std::cout<<u<<" "<<v<<" "<<z<<" "<<h<<" "<<table[u][v][z][h]<<"\n";
}
