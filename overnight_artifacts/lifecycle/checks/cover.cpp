// Positive covers of the edges with one odd run. Enumerate *all* cyclic
// words. Fold the height rotations and reversal of the reading, counting
// stabilizers. No prescreen for adjacent heights or exchangeability.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
constexpr int M=13;
using Word = array<int,M>;
using Count = int64_t;
static Count hist[M+1][M+1][M+1][M+1];
static int n;
static int mod(int x){return x<0?x+n:(x>=n?x-n:x);}
int weight(const Word &p) {
    int fixed=0;
    for(int s=0;s<n;s++) for(int dir: {-1,1}){
        int j=1;
        for(;j<n;j++) {
            int x=mod(p[mod(s+dir*j)]-p[s]);
            if(x!=p[j]) {
                if(x<p[j])return 0;
                break;
            }
        }
        if(j==n)fixed++;
    }
    assert(fixed && 2*n%fixed==0);
    return 2*n/fixed;
}

void count_word(const Word &p,int wt) {
    int u=0,v=0,z=0, free_at=-1;
    Word index{}, bad{};
    for(int i=0;i<n;i++)index[p[i]]=i;
    for(int i=0;i<n;i++){
        int a=p[i],b=p[mod(i+1)],d=mod(b-a);
        bool U=(d==1||d==n-1);
        bool V=(d==2||d==n-2) && mod(i-index[mod(a+(d==2?1:-1))])%2;
        u+=U;v+=V;
        int side=-1,parity=0,odd=0;
        for(int j=2;j<n;j++){
            int bit=mod(p[mod(i+j)]-a)<d;
            if(bit!=side){
                odd+=parity;
                if(odd>=2)break;
                side=bit;parity=0;
            }
            parity^=1;
        }
        bad[i]=(odd+parity==1);
        assert(!(U||V)||bad[i]);
        assert(min(d,n-d)>2||bool(bad[i])==(U||V));
        if(!bad[i])free_at=i;
        z+=bad[i];
    }
    int h=0;
    if(free_at<0)h=(n+1)/2;
    else {
        int segment=0;
        for(int j=1;j<=n;j++){
            if(bad[mod(free_at+j)])segment++;
            else {h+=(segment+1)/2;segment=0;}
        }
    }
    h=max(1,h);
    assert(z>=u+v&&h<=max(1,z));
    hist[u][v][z][h]+=wt;
}
int main(int argc,char** argv){
    assert(argc==2);n=atoi(argv[1]);
    assert(5<=n&&n<=M&&n%2);
    Word p{};
    iota(p.begin(),p.end(),0);
    do {
        if(p[1]>n/2)break;
        int w=weight(p);
        if(w)count_word(p,w);
    } while (next_permutation(p.begin()+1,p.begin()+n));
    for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)
      for(int k=0;k<=n;k++)for(int l=1;l<=n;l++)
        if(hist[i][j][k][l])cout<<i<<" "<<j<<" "<<k<<" "<<l<<" "<<hist[i][j][k][l]<<"\n";
}
