// Generate hints only. Lean independently checks all memberships, all
// enabled actions, a strict rank to a seed, and the claimed word counts.
#ifdef NDEBUG
#error Assertions required
#endif
#include "route.hpp"
#include <array>
#include <deque>
#include <unordered_map>
using namespace lane;
using std::array;
constexpr int R=0, S=1, D=2, X=3, I=4, F=5;
struct Edge {
  int idx=-1;
  uint8_t op=0,a=0,b=0,c=0;
  Edge() = default;
  Edge(int id,int k,int j=0,int m=0,int tag=0):idx(id),op(k),a(j),b(m),c(tag) {}
};
struct Group {
  int n=0;
  vector<string> word;
  std::unordered_map<string,int> ix;
  vector<Edge> parent;
  V depth;
  int len() const {return int(word.size());}
  void prep(int k) {
    n=k;
    std::sort(word.begin(),word.end());
    for (int i=0;i<len();i++) {assert(int(word[i].size())==n && word[i][0]==0); ix.emplace(word[i],i);}
    assert(int(ix.size())==len());
    parent.resize(len());depth.assign(len(),-1);
  }
  int index(string w) const {
    auto j=w.find(char(0)); assert(j!=string::npos);
    std::rotate(w.begin(),w.begin()+j,w.end());
    return ix.at(w);
  }
  void emit(string prefix) const {
    Sink out(prefix+"table.bin");out.number(len());out.number(n);
    V v(len());
    for (int j=0;j<n;j++) {
      for (int i=0;i<len();i++) v[i]=word[i][j];
      out.digit(v);
    }
    out.digit(depth,8);
    out.close();
  }
};
struct Hint {
  V idx,a,b,c;
  Bits use;
  explicit Hint(int n):idx(n,-1),a(n),b(n),c(n) {}
  void set(int i,Edge e) {
    assert(idx[i]==-1);
    idx[i]=e.idx;
    a[i]=e.a;
    b[i]=e.b;
    c[i]=e.c;
    use.set(i);
  }
  void emit(Sink &o) const {
    o.bits(use);o.route(idx);o.digit(a);o.digit(b);o.digit(c);
  }
};
using Groups = array<Group,16>;
template<class Locate>
static vector<Edge> near(string p,Locate locate) {
  int n=int(p.size());
  vector<Edge> out;
  auto r=p;
  for (auto &x:r) x=(x+1)%n;
  out.emplace_back(locate(r),R);
  r=p;std::reverse(r.begin(),r.end());
  for (auto &x:r) x=n-1-x;
  out.emplace_back(locate(r),S);
  for (int j=0;j<n;j++) {
    int x=p[j],y=p[(j+1)%n];
    if (std::abs(x-y)==1) {
      string t;
      for (int l=2;l<n;l++) {
        int v=p[(j+l)%n];
        t.push_back(v< std::min(x,y) ? v : v-2);
      }
      out.emplace_back(locate(t),D,j);
    }
    int mate[13]={};
    mate[x]=-1;
    for (int l=1;l<n;l+=2) {
      int a=p[(j+l)%n],b=p[(j+l+1)%n];
      mate[a]=b;mate[b]=a;
    }
    for (int m=0;m+3<n;m++) {
      int w=mate[m]-1;
      if (w<m+2 || mate[m+1]!=w) continue;
      bool ok=true;
      for (int v=m+2;v<w;v++) if (mate[v]!=-1 && (mate[v]<m+2 || mate[v]>=w)) ok=false;
      if (!ok) continue;
      r=p;
      for (char &z:r) {
        if (z==m || z==w) ++z;
        else if (z==m+1 || z==w+1) --z;
      }
      out.emplace_back(locate(r),X,m,w,j);
    }
  }
  return out;
}
template<class Visit>
static void insertions(const string &in,Visit visit) {
  int n=int(in.size());
  for (int j=0;j<n;j++) for (int m=0;m<=n;m++) for (int rev:{0,1}) {
    string t=in;
    for(auto &x:t) if(x>=m) x+=2;
    t.insert(j,string{char(m+rev),char(m+1-rev)});
    visit(t,j,m,rev);
  }
}
// Close from exactly the permitted insertions. The kernel also checks
// that no closed component without a seed has been introduced.
static void enumerate(Groups &g,const Groups *prev) {
  std::deque<std::pair<int,int>> todo;
  auto add=[&](string w) {
    auto j=w.find(char(0)); assert(j!=string::npos);
    std::rotate(w.begin(),w.begin()+j,w.end());
    auto &t=g.at(w.size());
    auto result=t.ix.emplace(w,t.len());
    if(result.second) {
      todo.emplace_back(w.size(),t.len());
      t.word.push_back(w);
    }
    return result.first->second;
  };
  if(!prev) add(string{0,4,8,1,5,7,2,6,3});
  else for(int n:{7,9,11}) for(const auto &p:(*prev)[n].word)
    insertions(p,[&](const string &w,int,int,int){add(w);});
  while(!todo.empty()) {
    auto [n,i]=todo.front();todo.pop_front();
    near(g[n].word[i],add);
  }
  for(int n:{7,9,11,13}) g[n].ix.clear();
}
static void emit(const string &name,const vector<Hint> &hints) {
  Sink out(name+".bin");out.number(hints.size());
  for(auto &h:hints) h.emit(out);
  out.close();
}
int main(int argc,char **argv) {
  assert(argc==2);
  string base=string(argv[1])+"/";
  array<Groups,5> levels;
  for (int level=0;level<5;level++) {
    auto &g=levels[level];
    enumerate(g,level?&levels[level-1]:nullptr);
    auto search=[&](const string &v){return g[v.size()].index(v);};
    auto prefix=[&](int n) {return base+std::to_string(level)+"_"+std::to_string(n)+"_";};
    std::deque<std::pair<int,int>> todo;
    auto visit=[&](int n,int j,Edge e,int d) {
      if (g[n].depth[j]>=0) return;
      g[n].depth[j]=d;
      g[n].parent[j]=e;
      todo.emplace_back(n,j);
    };
    for (int n:{7,9,11,13}) g[n].prep(n);
    if (level==0) visit(9,g[9].index(string{0,4,8,1,5,7,2,6,3}),Edge(0,F),0);
    if (level>0) for (int n:{7,9,11}) {
      auto &a=levels[level-1][n];
      if (!a.len()) continue;
      V lookup;
      for (int j=0;j<n;j++) for(int m=0;m<=n;m++) for (int rev:{0,1})
        for (int i=0;i<a.len();i++) {
          string t=a.word[i];
          for(auto &x:t) if (x>=m) x+=2;
          t.insert(j,string{char(m+rev),char(m+1-rev)});
          int z=search(t);
          visit(n+2,z,Edge(i,I,j,m,rev),0);
          lookup.push_back(z);
        }
      Sink out(prefix(n+2)+"insert.bin");out.route(lookup);out.close();
    }
    V counts(6);
    while (!todo.empty()) {
      auto [n,i]=todo.front();todo.pop_front();
      counts[g[n].parent[i].op]++;
      for (auto e:near(g[n].word[i],search)) {
        int next=e.idx;e.idx=i;
        visit(n-(e.op==D?2:0),next,e,1+g[n].depth[i]);
      }
    }
    std::cerr<<"layer "<<level<<" parents";
    for(int c:counts) std::cerr<<" "<<c;
    std::cerr<<std::endl;
    for (int n:{7,9,11,13}) {
      const auto &t=g[n];string name=prefix(n);
      if (!t.len()) continue;
      assert(*std::min_element(t.depth.begin(),t.depth.end())>=0);
      t.emit(name);
      array<vector<Hint>,4> hint;
      array<vector<Hint>,5> par;
      for (int i=0;i<t.len();i++) {
        auto pred=t.parent[i];
        if (pred.op!=F) {
          auto &v=par[pred.op];
          if (v.empty()) v.emplace_back(t.len());
          v[0].set(i,pred);
        }
        array<unsigned,4> next{};
        for (auto e:near(g[n].word[i],search)) {
          auto &v=hint[e.op];
          if (v.size()<=next[e.op]) v.emplace_back(t.len());
          v[next[e.op]++].set(i,e);
        }
      }
      std::cerr<<n<<" "<<t.len()<<" maxDepth="<<*std::max_element(t.depth.begin(),t.depth.end())
               <<" D="<<hint[D].size()<<" X="<<hint[X].size()<<std::endl;
      for (int op=0;op<=X;op++) emit(name+"out"+std::to_string(op),hint[op]);
      for (int op=0;op<=I;op++) emit(name+"in"+std::to_string(op),par[op]);
    }
  }
}
