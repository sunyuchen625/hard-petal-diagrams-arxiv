// Standalone replay of Section S1.  No Lean or Python implementation is linked.
// Internally the key is the integral of a least circular difference string.
// The output contains all zero-initial cyclic words, with their layer numbers.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using W = std::string;                  // bytes 0, ..., n-1
using Words = std::set<W>;
using Counts = std::map<W,int>;
using Z = std::int64_t;

static void valid(const W& a) {
    int n = a.size(), mask = 0;
    assert(n > 0 && n <= 13 && n%2);
    for (int x : a) {
        assert(x >= 0 && x < n);
        mask |= 1 << x;
    }
    assert(mask == (1 << n) - 1);
}
static W diff(const W& a) {
    W d;
    int n = a.size();
    for (int i=0; i<n; ++i) d.push_back((a[(i+1)%n] + n - a[i]) % n);
    return d;
}
static W shift(const W& a, int i) { return a.substr(i) + a.substr(0,i); }
static W reverse(const W& a) { return W(a.rbegin(),a.rend()); }
static W zero(const W& a) { return shift(a,a.find(char(0))); }
static W key(const W& a) {
    valid(a);
    int n = a.size();
    W d = diff(a), r = reverse(d), best = d;
    for (int i=0; i<n; ++i) {
        if (d[i]<=best[0]) best=std::min(best,shift(d,i));
        if (r[i]<=best[0]) best=std::min(best,shift(r,i));
    }
    W b(1,0);
    for (int i=0; i<n-1; ++i) b.push_back((b.back()+best[i])%n);
    valid(b);
    return b;
}

// Independent orbit construction by changing both the origin and the
// direction of traversal.  No height-only reflections are allowed.
static Words expand(const W& a) {
    int n = a.size();
    Words orbit;
    for (int b=0; b<n; ++b) for (int s : {1,-1}) {
        W w;
        for (int j=0; j<n; ++j)
            w.push_back((n+s*(a[(b+s*j+n)%n]-a[b]))%n);
        assert(w.front()==0 && key(w)==a);
        orbit.insert(w);
    }
    W d=diff(a), r=reverse(d);
    int period=n;
    bool reflection=false;
    for (int i=0; i<n; ++i) {
        if (i>0 && d==shift(d,i)) period=std::min(period,i);
        if (d==shift(r,i)) reflection=true;
    }
    assert(n%period==0 && int(orbit.size())==period*(reflection?1:2));
    return orbit;
}

static W ins(const W& a, int j, int m, bool rev) {
    W b;
    for (int t=0; t<int(a.size()); ++t) {
        if (j==t) {
            b.push_back(m+int(rev));
            b.push_back(m+int(!rev));
        }
        b.push_back(a[t]+2*(a[t]>=m));
    }
    return b;
}
static W del(const W& a, int j) {
    int n=a.size(), x=a[j], y=a[(j+1)%n];
    assert(n>1 && ((x+1)%n==y || (y+1)%n==x));
    W b;
    for (int z : a) if (z!=x && z!=y) b.push_back(z-(z>x)-(z>y));
    return b;
}
using Mates = std::array<int,13>;
static Mates matching(const W& a, int b) {
    Mates m;
    m.fill(-1);
    int n=a.size();
    for (int j=1; j<n; j+=2) {
        int x=a[(b+j)%n],y=a[(b+j+1)%n];
        m[x]=y;
        m[y]=x;
    }
    assert(m[a[b]]<0);
    return m;
}
static bool exchange(const Mates& m, int n, int x, int y) {
    // Height edges (x,x+1) and (y,y+1) can wrap. Starting at x+1
    // makes (x+1,y) the arc that is tested. The base has no mate.
    int u=(x+1)%n,v=(y+1)%n;
    if (x==y || x==v || u==y) return false;
    if (m[x]!=v || m[u]!=y) return false;
    int width=(n+y-u)%n;
    for (int k=1; k<width; ++k) {
        int z=m[(u+k)%n];
        if (z!=-1 && (z-u+n)%n>=width) return false;
    }
    return true;
}
static W swap_edges(W w, int x, int y) {
    int n=w.size(),u=(x+1)%n,v=(y+1)%n;
    for (auto& a : w) {
        if (a==x) a=u;
        else if (a==u) a=x;
        else if (a==y) a=v;
        else if (a==v) a=y;
    }
    return w;
}

struct Edges {
    Counts down,same,up;
    explicit Edges(const W& w) {
        int n=w.size();
        for (int j=0; j<n; ++j) {
            int x=w[j],y=w[(j+1)%n];
            if (n>=3 && ((x+1)%n==y || (y+1)%n==x))
                ++down[key(del(w,j))];
            auto mate=matching(w,j);
            for (int l=0; l<n; ++l) for (int r=l+1; r<n; ++r)
                if (exchange(mate,n,l,r)) {
                    assert(exchange(mate,n,r,l));
                    W a=swap_edges(w,l,r);
                    assert(swap_edges(a,l,r)==w && matching(a,j)==mate);
                    ++same[key(a)];
                }
            if (n+2<=13) for (int m=0; m<n; ++m) for (bool s : {false,true}) {
                W a=ins(w,j,m,s);
                if (!m) {
                    W top=ins(w,j,n,s);
                    for (auto& z : top) z=(z+2)%(n+2);
                    assert(a==top);
                }
                assert(del(a,j)==w);
                ++up[key(a)];
            }
        }
    }
};
static std::map<W,Edges> cache;
static const Edges& edges(const W& w) { return cache.try_emplace(w,w).first->second; }

static Words close(Words reached) {
    std::vector<W> todo(reached.begin(),reached.end());
    for (std::size_t i=0; i<todo.size(); ++i) {
        const auto& e=edges(todo[i]);
        for (auto adj : {&e.down,&e.same})
            for (const auto& [q,m] : *adj) if (reached.insert(q).second)
                todo.push_back(q);
    }
    return reached;
}

static Words next(const Words& s) {
    Words seeds;
    for (auto& a : s) for (const auto& [q,m] : edges(a).up)
        seeds.insert(q);
    return close(std::move(seeds));
}

// Count literal ordinary witnesses across the expanded words, separately
// from the circular constructor.  For fixed m<w, check every pair against
// both endpoints.  Track multiplicities, not just distinct destinations.
static void ordinary(const W& p, Counts& d, Counts& x, Counts& up) {
    int n=p.size();
    for (int b=0; b<n; ++b) {
        if (std::abs(p[b]-p[(b+1)%n])==1)
            ++d[key(del(p,b))];
        if (n<=11) for (int z=0;z<=n;++z) for (bool rev : {false,true}) {
            W enlarged=p;
            for (auto& y:enlarged) if (y>=z) y+=2;
            W pair{char(z+int(rev)),char(z+int(!rev))};
            enlarged.insert(b,pair);
            ++up[key(enlarged)];
        }
        auto m=matching(p,b);
        for (int i=0; i<n-3; ++i) {
            int j=m[i]-1;
            if (j<i+2 || j>=n-1 || m[i+1]!=j) continue;
            bool ok=true;
            for (int t=1; t<n; t+=2) {
                int u=p[(b+t)%n],v=p[(b+t+1)%n];
                if ((i+2<=u && u<j)!=(i+2<=v && v<j)) ok=false;
            }
            if (ok) ++x[key(swap_edges(p,i,j))];
        }
    }
}
static int total(const Counts& t) {
    int k=0;
    for (const auto& [w,m] : t) k+=m;
    return k;
}
struct Profile {
    Words orbit;
    int ordinaryD,ordinaryX,ordinaryI;
    explicit Profile(const W& a) : orbit(expand(a)) {
        int n=a.size(), k=orbit.size();
        Counts d,x,up;
        for (auto& w : orbit) ordinary(w,d,x,up);
        auto& e=edges(a);
        assert(d.size()==e.down.size() && x.size()==e.same.size());
        for (auto& [b,how] : e.down) assert(n*d.at(b)==(n-1)*k*how);
        for (auto& [b,how] : e.same) assert(n*x.at(b)==(n-2)*k*how);
        ordinaryD=total(d);
        ordinaryX=total(x);
        ordinaryI=total(up);
        assert(up.size()==e.up.size());
        for (auto& [b,how] : e.up) assert(n*up.at(b)==(n+1)*k*how);
        assert(ordinaryI==(n+2<=13 ? 2*n*(n+1)*k : 0));
        assert(n*ordinaryI==(n+1)*k*total(e.up));
    }
};
static std::map<W,Profile> records;
static const Profile& profile(const W& w) { return records.try_emplace(w,w).first->second; }

static void check_balances(const Words& current, const Words* after) {
    for (auto& a : current) {
        int n=a.size(), k=profile(a).orbit.size();
        auto& e=edges(a);
        for (const auto& [b,m] : e.same) {
            assert(current.count(b) && a.size()==b.size());
            assert(k*m==int(profile(b).orbit.size())*edges(b).same.at(a));
            if (b==a) assert((k*m)%2==0);
        }
        for (const auto& [b,m] : e.down) {
            assert(current.count(b) && a.size()==b.size()+2);
            assert((n-2)*k*m==n*int(profile(b).orbit.size())*edges(b).up.at(a));
        }
        if (after) for (const auto& [b,m] : e.up) {
            assert(after->count(b) && a.size()+2==b.size());
            assert((n+2)*k*m==n*int(profile(b).orbit.size())*edges(b).down.at(a));
        }
    }
}

static void controls() {
    // A synthetic loop. The two exchanges have the same target orbit.
    W test{0,3,4,6,1,2,5};
    W u=key(test);
    assert(exchange(matching(test,6),7,0,2));
    assert(exchange(matching(test,0),7,2,4));
    assert(zero(swap_edges(test,0,2))!=test && key(swap_edges(test,0,2))==u);
    assert(zero(swap_edges(test,2,4))!=test && key(swap_edges(test,2,4))==u);
    assert(expand(u).size()==7 && edges(u).same.at(u)==2);
    Counts drops,swaps,adds;
    for (auto& word : expand(u)) ordinary(word,drops,swaps,adds);
    assert(swaps.at(u)==10);
    // Table S1: crossing the height seam takes A to C.
    W a{0,1,5,9,12,2,4,6,10,3,7,11,8};
    W c{0,1,4,6,10,3,7,11,8,12,2,5,9};
    assert(exchange(matching(a,12),13,12,1));
    assert(zero(swap_edges(a,12,1))==c);
    assert(exchange(matching(a,a.find(char(3))),13,1,4));
    assert(!exchange(matching(a,0),13,1,4));
    W f{0,4,8,1,5,7,2,6,3},mirror;
    for (int z:f) mirror.push_back(8-z);
    assert(key(f)!=key(mirror));
    assert(expand(key(f)).size()==9);
    assert(del(W{6,0,1,2,3,4,5},0)==W({0,1,2,3,4}));
    assert(del(W{1,3,5,2,4,6,0},6)==W({1,3,0,2,4}));
    std::cout<<"self-loop, seam, inner arc, mirror and deletion controls passed\n";
}

int main(int argc, char** argv) {
    assert(argc==2);
    controls();
    std::ofstream out(argv[1],std::ios::binary);
    assert(out);
    const std::array<std::array<int,4>,5> sizes{{
        {{0,9,0,0}}, {{0,9,1584,0}}, {{0,9,1628,240786}},
        {{7,171,2002,252902}}, {{14,1503,45375,388492}}
    }};
    const W f{0,4,8,1,5,7,2,6,3}, p{0,2,4,1,6,3,5}, q{0,2,5,3,1,6,4};
    Words current=close(Words{key(f)});
    Z count=0;
    std::cout<<"i orbits words literal-D literal-X eligible-literal-I\n";
    for (int i=0;i<=4;i++) {
        Words after;
        if (i<4) {
            after=next(current);
            assert(std::includes(after.begin(),after.end(),current.begin(),current.end()));
        }
        check_balances(current,i==4?nullptr:&after);
        std::array<int,4> row{};
        Words seven;
        Z n=0,d=0,x=0,u=0;
        for (auto& a : current) {
            auto& z=profile(a);
            d+=z.ordinaryD;
            x+=z.ordinaryX;
            u+=z.ordinaryI;
            if (a.size()==7) seven.insert(a);
            for (auto& w : z.orbit) {
                valid(w);
                assert(w.size()>=7);
                ++row.at((w.size()-7)/2);
                out<<i<<' ';
                for (int v:w) out.put(char('A'+v));
                out.put('\n');
                n++;
            }
        }
        assert(row==sizes[i]);
        Words expect;
        if (i>=3) expect.insert(key(p));
        if (i>=4) expect.insert(key(q));
        assert(seven==expect);
        count+=n;
        std::cout<<i<<' '<<current.size()<<' '<<n<<' '<<d<<' '<<x<<' '<<u<<'\n';
        current=std::move(after);
    }
    out.close();
    assert(out && count==934491);
    std::cout<<"ordinary multiplicities, inverse witnesses, orbit periods, totals and endpoints passed\n";
}
