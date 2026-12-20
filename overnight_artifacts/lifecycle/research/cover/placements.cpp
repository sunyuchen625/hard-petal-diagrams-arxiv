// Independent factorial-moment calculation. Select subsets of actual events on
// the height circle, then fill the N reading positions one at a time. No
// component placement formula, ordering of blocks or gap composition is used.
#include "incidence.hpp"

struct Select {
    int n;
    using Types=map<string,U>;
    Types types;
    int picked[4]{};
    explicit Select(int size):n(size){}
    void enumerate(int start,int k){
        if(k){
            // Encode only equality of the labels playing the various roles.
            array<int,37> labels;
            fill(labels.begin(),labels.end(),-1);
            int s=0;
            auto id=[&](int a)->char{
                a%=n;
                if(labels[a]<0)labels[a]=s++;
                return char(labels[a]);
            };
            string code;
            for(int x=0;x<k;x++){
                int d=picked[x]/n+1,i=picked[x]%n;
                code+=char(d);
                for(int h=0;h<=d;h++)code+=id(i+h);
            }
            types[code]++;
        }
        if(k<4)for(int i=start;i<2*n;i++){
            picked[k]=i;
            enumerate(i+1,k+1);
        }
    }
    void run(){
        enumerate(0,0);
        map<Quad,U> total;
        U count=0;
        for(auto& [code,num]:types){
            Fill f;
            U ways=f.solve(n,code);
            int j=0;
            int r=0;
            for(size_t h=0;h<code.size();h+=2+code[h]){
                if(code[h]==2)j++;
                else r++;
            }
            assert(!ways||num<=numeric_limits<U>::max()/ways);
            add(total[Quad{n,r,j,f.s}],num*ways);
            add(count,num);
        }
        for(auto& [key,num]:total){
            auto [N,r,j,s]=key;
            cout<<N<<' '<<r<<' '<<j<<' '<<s<<' '<<decimal(num)<<'\n';
        }
        cerr<<"N "<<n<<" subsets "<<decimal(count)<<" signatures "<<types.size()<<'\n';
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    assert(lo>=5 && (lo&1) && lo<=hi && hi<=37 && (hi&1));
    for(int n=lo;n<=hi;n+=2)Select(n).run();
}
