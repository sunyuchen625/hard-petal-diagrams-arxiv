// S4 hint generator. It never supplies proofs. Every represented word,
// every asserted class, every edge used or excluded, and the total
// population bound are checked by Lean, including all stabilizers.
#ifdef NDEBUG
#error Assertions required
#endif
#include "route.hpp"
#include <array>
#include <deque>
#include <unordered_map>
using namespace lane;
namespace {
struct Edge { int a, b, next=-1, base=0; };
struct Node {
  string p;
  vector<Edge> edges;
  int depth=-1, id=-1;
};
struct Page {
  vector<string> words;
  V ids, witness;
  int size() const { return int(words.size()); }
};
struct Survey {
  int n;
  string prefix;
  bool reduce;
  Page page[4]; // C, R minus C, D minus R, A minus D
  vector<Node> nodes;
  std::unordered_map<string,int> index;
  Survey(int n, string path): n(n), prefix(path+"/freq"+std::to_string(n)), reduce(n>9) {}
  int inc(int h) const {return h+1==n?0:h+1;}
  bool gap(int x,int y) const {return inc(x)==y || inc(y)==x;}
  bool free(const string &p) const {
    for (int i=0;i<n;i++) if (gap(p[i],p[inc(i)])) return false;
    return true;
  }
  string start(const string &p,int i) const {
    string s(n,0);
    for (int j=0;j<n;j++) s[j]=(p[(i+j)%n]+n-p[i])%n;
    return s;
  }
  bool flat(const string &p) const {
    return reduce && p==start(p,1);
  }
  string centered(const string &p,int &base) const {
    if (!reduce) {
      base=int(p.find(char(0)));
      return start(p,base);
    }
    string best=start(p,base=0);
    for (int i=1;i<n;i++) {
      if ((p[inc(i)]+n-p[i])%n>best[1]) continue;
      auto v=start(p,i);
      if (v<best) {best=v;base=i;}
    }
    return best;
  }
  void visit(const string &p) {
    if (gap(p.back(),0)) return;
    if (reduce) {
      for (int i=1;i<n;i++) {
        int y=(p[inc(i)]+n-p[i])%n;
        if (y<p[1] || (y==p[1] && start(p,i)<p)) return;
      }
    }
    bool any=false;
    int witness=0;
    int seen[13]{};
    vector<Edge> edge;
    for (int k=0;k<n;k++) {
      int mate[13];
      int mask=0;
      mate[int(p[k])]=-1;
      for (int j=1;j<n;j+=2) {
        int x=p[(k+j)%n],y=p[(k+j+1)%n];
        mate[x]=y;mate[y]=x;
      }
      for (int a=0;a<n;a++) if (a<mate[a]) {
        int x=a+1;
        while (x<mate[a] && (mate[x]<0 || (a<mate[x] && mate[x]<mate[a]))) x++;
        if (x==mate[a]) {mask|=(1<<a)|(1<<mate[a]);any=true;witness=k;}
      }
      for (int a=0;a<n;a++) if (mask>>a&1) {
        int b=mate[inc(a)];
        if (a<b && inc(b)==mate[a] && (mask>>b&1) && !(seen[a]>>b&1)) {
          assert(b!=inc(a) && inc(b)!=a);
          seen[a]|=1<<b;
          edge.push_back({a,b});
        }
      }
    }
    if (edge.empty()) {
      page[any].words.push_back(p);
      if (any) page[1].witness.push_back(witness);
      return;
    }
    int id=nodes.size();
    nodes.push_back({p,std::move(edge)});
    assert(index.emplace(p,id).second);
  }
  void dfs(string &p, int used) {
    if (int(p.size())==n) {visit(p);return;}
    for (int x=1;x<n;x++) {
      if (used>>x&1 || gap(p.back(),x)) continue;
      if (reduce && p.size()>=2 && (n+x-p.back())%n<p[1]) continue;
      p.push_back(x);
      dfs(p,used|(1<<x));
      p.pop_back();
    }
  }
  void solve() {
    string p(1,char(0));
    dfs(p,1);
    std::deque<int> q;
    vector<V> pred(nodes.size());
    for (int i=0;i<int(nodes.size());i++) {
      auto &v=nodes[i];
      for (auto &e:v.edges) {
        auto x=v.p;
        for (char &h:x) {
          if (h==e.a) h=inc(e.a);
          else if (h==inc(e.a)) h=e.a;
          else if (h==e.b) h=inc(e.b);
          else if (h==inc(e.b)) h=e.b;
        }
        if (free(x)) {
          e.next=index.at(centered(x,e.base));
          pred[e.next].push_back(i);
        } else if (v.depth<0) {
          v.depth=0;q.push_back(i);
        }
      }
    }
    while (!q.empty()) {
      int i=q.front();q.pop_front();
      for (int j:pred[i]) if (nodes[j].depth<0) {
        nodes[j].depth=nodes[i].depth+1;q.push_back(j);
      }
    }
    for (int i=0;i<int(nodes.size());i++) {
      auto &v=nodes[i];
      auto &g=page[v.depth<0?2:3];
      v.id=g.size();g.words.push_back(v.p);g.ids.push_back(i);
    }
    for (int kind=0;kind<4;kind++) emit(kind);
  }
  void emit(int kind) const {
    auto &g=page[kind];
    int r=g.size();
    assert(std::is_sorted(g.words.begin(),g.words.end()));
    string f=prefix+char('a'+kind);
    Sink out(f+".bin");
    out.number(r);out.number(n);
    V x(r);
    for (int j=0;j<n;j++) {
      for (int i=0;i<r;i++) x[i]=g.words[i][j];
      out.digit(x);
    }
    int depth=0,num=0;
    if (kind==3) {
      for (int i=0;i<r;i++) {
        x[i]=nodes[g.ids[i]].depth;
        depth=std::max(depth,x[i]);
      }
      out.digit(x,8);
    } else if (kind==1) out.digit(g.witness);
    else out.number(0);
    out.close();
    V skip;
    for (int i=0;i<r;i++) if (flat(g.words[i])) skip.push_back(i);
    if (kind==2) {
      for (int id:g.ids) num=std::max(num,int(nodes[id].edges.size()));
    } else if (kind==3 && r>0) num=1;
    if (kind>=2) {
      Sink hints(f+"links.bin");
      hints.number(num);
      for (int h=0;h<num;h++) {
        Bits use;
        V dest(r,-1),a(r),b(r),c(r);
        for (int i=0;i<r;i++) {
          auto &v=nodes[g.ids[i]];
          if (kind==2) {
            if (h>=int(v.edges.size())) continue;
            auto &e=v.edges[h];
            assert(e.next>=0 && nodes[e.next].depth<0);
            a[i]=e.a;b[i]=e.b;c[i]=e.base;
            use.set(i);dest[i]=nodes[e.next].id;
          } else {
            auto it=std::find_if(v.edges.begin(),v.edges.end(),[&](const Edge &e) {
              return v.depth==0?e.next<0:e.next>=0 && nodes[e.next].depth==v.depth-1;
            });
            assert(it!=v.edges.end());
            a[i]=it->a;b[i]=it->b;c[i]=it->base;
            if (it->next>=0) {use.set(i);dest[i]=nodes[it->next].id;}
          }
        }
        hints.bits(use);hints.route(dest);hints.digit(a);hints.digit(b);hints.digit(c);
      }
      hints.close();
    }
    std::cerr<<n<<char('a'+kind)<<" rows="<<r<<" links="<<num<<" depth="<<depth
      <<" weight="<<r+(r-int(skip.size()))*(reduce?n-1:0)<<" skip";
    for (int k:skip) std::cerr<<" "<<k;
    std::cerr<<std::endl;
  }
};
}
int main(int argc,char **argv) {
  assert(argc==2);
  for (int n=5;n<=13;n+=2) Survey(n,argv[1]).solve();
}
