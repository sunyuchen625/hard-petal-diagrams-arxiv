// Nondeterministic hints for LaneRoute. A routing error cannot prove
// membership of a fictitious record: the verifier checks the active
// mask, every output plane, and the entire successor condition.
#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
namespace lane {
using std::vector;
using std::string;
using V = vector<int>;
struct Bits {
  vector<uint8_t> b;
  void set(int i) {
    assert(i>=0);
    if (int(b.size())<=i/8) b.resize(1+i/8);
    b[i/8]|=1u<<(i%8);
  }
  bool at(int i) const {
    return i>=0 && i/8<int(b.size()) && (b[i/8]>>(i%8)&1);
  }
};
struct Move {
  int kind,d;
  Bits mask;
  Move(int k,int distance): kind(k),d(distance) {}
  int pull(int i) const {
    if (mask.at(i)) return i+(kind==1?-d:d);
    if (kind==2 && mask.at(i-d)) return i-d;
    return i;
  }
};
using Route = vector<Move>;
inline void permute(const V &p, Route &r, int lv,int start,int off=0) {
  const int n=p.size(), stride=1<<lv;
  if (n==1) return;
  const int a=start+lv,b=int(r.size())-1-lv;
  if (n==2) {
    assert(a==b);
    if (p[0]) r[a].mask.set(off);
    return;
  }
  // Alternating colours on the even cycles of the two partner maps.
  V inv(n,-1),col(n,-1);
  for (int i=0;i<n;i++) {
    assert(0<=p[i] && p[i]<n && inv[p[i]]<0);
    inv[p[i]]=i;
  }
  for (int i=0;i<n;i++) if (col[i]<0) {
    int j=i;
    do {
      assert(col[j]<0 && col[j^1]<0);
      col[j]=0;
      col[j^1]=1;
      j=inv[p[j^1]^1];
    } while (j!=i);
  }
  V sub[2]={V(n/2),V(n/2)};
  for (int i=0;i<n;i++) {
    int g=col[i];
    sub[g][i/2]=p[i]/2;
    if ((p[i]&1)!=g) r[a].mask.set(off+(p[i]&~1)*stride);
    if ((i&1)!=g) r[b].mask.set(off+(i&~1)*stride);
  }
  permute(sub[0],r,lv+1,start,off);
  permute(sub[1],r,lv+1,start,off+stride);
}
inline void contract(Route &r, const V &keys, bool inverse) {
  if (keys.empty()) return;
  int first=r.size();
  V pos=keys;
  for (int d=1;d<=keys.back();d*=2) {
    Move m(inverse, d);
    for (int i=0;i<int(keys.size());i++) if ((pos[i]-i)&d) {
      pos[i]-=d;
      m.mask.set(pos[i]+(inverse?d:0));
    }
    if (!m.mask.b.empty()) r.emplace_back(std::move(m));
  }
  if (inverse) std::reverse(r.begin()+first,r.end());
}
inline Route gather(const V &query) {
  Route r;
  int n=query.size();
  V idx;
  for (int i=0;i<n;i++) if (query[i]>=0) idx.push_back(i);
  if (idx.empty()) return r;
  std::sort(idx.begin(),idx.end(),[&](int i,int j) {
    return query[i]<query[j] || (query[i]==query[j] && i<j);
  });
  V keys,heads;
  int longest=0;
  for (int i=0;i<int(idx.size());i++) {
    int x=query[idx[i]];
    if (i==0||keys.back()!=x) {keys.push_back(x);heads.push_back(i);}
    longest=std::max(longest,i-heads.back());
  }
  contract(r,keys,false);
  contract(r,heads,true);
  for (int d=1;d<=longest;d*=2) {
    Move m(1,d);
    for (int i=d;i<int(idx.size());i++)
      if (query[idx[i]]==query[idx[i-d]]) m.mask.set(i);
    r.emplace_back(std::move(m));
  }
  int N=1;
  while (N<int(idx.size())) N*=2;
  V dest=idx;
  std::sort(dest.begin(),dest.end());
  V p(N),loc(n);
  std::iota(p.begin(),p.end(),0);
  for (int i=0;i<int(idx.size());i++) loc[idx[i]]=i;
  for (int i=0;i<int(idx.size());i++) p[i]=loc[dest[i]];
  int s=r.size();
  for (int d=1;d<N;d*=2) r.emplace_back(2,d);
  for (int d=N/4;d;d/=2) r.emplace_back(2,d);
  permute(p,r,0,s);
  contract(r,dest,true);
  r.erase(std::remove_if(r.begin(),r.end(),[](auto &m){return m.mask.b.empty();}),r.end());
  for (int j : dest) {
    int x=j;
    for (auto it=r.rbegin();it!=r.rend();++it) x=it->pull(x);
    assert(x==query[j]);
  }
  return r;
}
struct Sink {
  std::ofstream out;
  explicit Sink(string name):out(name,std::ios::binary) {assert(out);}
  void number(uint32_t n) {for (int i=0;i<4;i++) out.put((n>>(i*8))&255);}
  void bits(const Bits &a) {
    number(a.b.size());
    if (!a.b.empty()) out.write(reinterpret_cast<const char*>(a.b.data()),a.b.size());
    assert(out);
  }
  void route(const V &indices) {
    Route r=gather(indices);
    number(r.size());
    for (auto &m:r) {number(m.kind);number(m.d);bits(m.mask);}
  }
  void digit(const V &v,int width=4) {
    number(width);
    for (int k=0;k<width;k++) {
      Bits m;
      for (int i=0;i<int(v.size());i++) {
        assert(0<=v[i] && v[i]<(1<<width));
        if (v[i]>>k&1) m.set(i);
      }
      bits(m);
    }
  }
  void close() {out.close();assert(out);}
};
}
