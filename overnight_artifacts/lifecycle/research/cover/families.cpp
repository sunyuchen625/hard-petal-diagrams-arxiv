// The finite difference for the vertex cover. A family is counted once
// for each possible anchor. Multiply by N/k to remove the anchor.
#include "incidence.hpp"

int power(int k){return 1<<k;}
struct Family {
    int n;
    int picked[4]{};
    map<string,uint64_t> signatures;
    explicit Family(int size):n(size){}

    void enumerate(int start,int k,int L){
        if(k){
            int labels[43],s=0;
            fill(labels,labels+n,-1);
            string code;
            code.reserve(24);
            for(int x=0;x<k;x++){
                int d=power(picked[x]/n);
                code+=char(d);
                for(int j=0;j<=d;j++){
                    int& role=labels[(picked[x]+j)%n];
                    if(role<0)role=s++;
                    code+=char(role);
                }
            }
            signatures[code]++;
        }
        if(k==4)return;
        if(!k){
            for(int t=0;t<3;t++){
                picked[0]=t*n;
                enumerate(0,1,t==2);
            }
        }else for(int i=start;i<3*n;i++){
            if(i==picked[0])continue;
            if(i>=2*n&&L==2)break;
            picked[k]=i;
            enumerate(i+1,k+1,L+int(i>=2*n));
        }
    }

    void run(){
        enumerate(0,0,0);
        using Key=array<int,6>;
        map<Key,U> totals;
        uint64_t check[5][5][3]{};
        for(const auto& [code,mult]:signatures){
            int masks[4]{};
            int k=0,L=0,unit=0,used=0;
            for(size_t i=0;i<code.size();){
                int d=code[i++];
                if(d==1)unit|=power(k);
                L+=d==4;
                masks[k]=power(code[i])|power(code[i+d]);
                used|=masks[k];
                i+=d+1;
                k++;
            }
            check[k][pc(unit)][L]+=mult;
            Fill f;
            U ways=f.solve(n,code);
            if(!ways)continue;
            assert(mult<=numeric_limits<U>::max()/ways);
            // Enumerate subsets of the selected endpoints. Record the
            // minimum size covering each subset that has no unit edge.
            int best[16];
            fill(best,best+power(k),k+1);
            for(int take=used;;take=(take-1)&used){
                int covered=0;
                for(int j=0;j<k;j++)
                    if(masks[j]&take)covered|=power(j);
                for(int include=covered;;include=(include-1)&covered){
                    best[include]=min(best[include],pc(take));
                    if(!include)break;
                }
                if(!take)break;
            }
            for(int subset=0;subset<power(k);subset++){
                if(unit&subset)continue;
                int w=best[subset];
                assert(w>=0 && w<=pc(subset));
                add(totals[Key{k,pc(unit),L,f.s,w,(k-pc(subset))%2}],ways*mult);
            }
        }
        auto binom=[](int m,int j)->uint64_t{
            uint64_t v=1;
            for(int i=1;i<=j;i++)v=v*(m-i+1)/i;
            return v;
        };
        for(int k=1;k<=4;k++)
            for(int L=0;L<=min(k,2);L++)
                for(int r=0;r<=k-L;r++)
                    assert(check[k][r][L]*n==k*binom(n,L)*binom(n,r)*binom(n,k-L-r));
        for(auto& [key,v]:totals){
            cout<<n;
            for(int j:key)cout<<' '<<j;
            cout<<' '<<decimal(v)<<'\n';
        }
        cerr<<"N "<<n<<" signatures "<<signatures.size()<<" nonzero sums "<<totals.size()<<'\n';
    }
};

int main(int argc,char**argv){
    assert(argc==3);
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    assert(lo>=9 && (lo&1) && lo<=hi && hi<=43 && (hi&1));
    for(int n=lo;n<=hi;n+=2)Family(n).run();
}
