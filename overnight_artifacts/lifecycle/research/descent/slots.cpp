// Read cyclic position constraints from stdin. Each event is a pair and
// an optional base. For each odd N count rooted placements by filling slots.
// The second implementation in local.py uses paths and parity vectors.
#include "../cover/incidence.hpp"
int main(){
    int idx,s,q;
    while(cin>>idx>>s>>q){
        assert(1<s&&s<=16&&q>0);
        Fill f;
        f.s=s;
        for(int i=0;i<q;i++){
            int a,b,m;
            cin>>a>>b>>m;
            f.require(a,b,m);
        }
        assert(cin&&f.rules.size()<=6);
        bool ok=true;
        for(int a=0;a<s;a++){
            if(pc(f.adj[a])>2)ok=false;
            if(pc(f.adj[a])==1)f.root=a;
        }
        f.all=(1<<s)-1;
        for(int n=17;n<=33;n+=2){
            U ways=0;
            if(ok&&f.root>=0){
                f.n=n;
                f.memo.clear();
                ways=f.visit(0,0,s,0);
                add(ways,ways);
            }
            cout<<idx<<' '<<n<<' '<<decimal(ways)<<'\n';
        }
    }
    assert(cin.eof());
}
