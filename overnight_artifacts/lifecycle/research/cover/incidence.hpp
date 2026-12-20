#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Keep all assertions.
#endif

using namespace std;
using U=__uint128_t;
using Quad=array<int,4>;
int pc(unsigned v){return __builtin_popcount(v);}
void add(U& a,U b){assert(numeric_limits<U>::max()-a>=b);a+=b;}

struct mark {int middle,pairmask;};
struct Fill {
    int n=0,s=0,root=-1,all=0;
    array<int,16> adj{};
    vector<mark> rules;
    unordered_map<uint64_t,U> memo;

    U visit(int pos,int used,int last,int pending){
        if(used==all){
            assert(!pending);
            return 1;
        }
        if(n-pos<pc(all^used))return 0;
        uint64_t key=((((uint64_t(pos)<<16)|used)<<5|last)<<6)|pending;
        auto it=memo.find(key);
        if(it!=memo.end())return it->second;
        U total=0;
        int must=pos==0?(1<<root):(last<s?(adj[last]&~used):0);
        assert(pc(must)<=1);
        if(!must) add(total,visit(pos+1,used,s,pending)); // an unused ordinary position
        int options=must?must:all^used;
        while(options){
            int a=__builtin_ctz(unsigned(options));
            int v=1<<a;
            options^=v;
            // At most one neighbor still to come. Any previously placed
            // neighbor has to be in the immediately preceding position.
            if(pc(adj[a]&~used)>1 || (adj[a]&used&~(1<<last)))continue;
            bool ok=true;
            int next=pending;
            for(int i=0;i<int(rules.size());i++){
                auto [mid,pairmask]=rules[i];
                bool endpoint=(v&pairmask) && !(used&pairmask);
                if(a!=mid&&!endpoint)continue;
                bool other=endpoint?(used&(1<<mid)):(used&pairmask);
                if(other){
                    if(((pending>>i)&1)!=(pos&1)){ok=false;break;}
                    next&=~(1<<i);
                }else{
                    // If the first endpoint occurs first, the midpoint is
                    // later and N is odd. Their parities must then agree.
                    assert(!(next&(1<<i)));
                    if((pos&1)^int(!endpoint))next|=1<<i;
                }
            }
            if(ok)add(total,visit(pos+1,used|v,a,next));
        }
        memo.emplace(key,total);
        return total;
    }

    void require(int a,int b,int m){
        assert(a>=0&&a<s&&b>=0&&b<s&&a!=b);
        adj[a]|=1<<b;
        adj[b]|=1<<a;
        if(m>=0){
            int mask=(1<<a)|(1<<b);
            assert(m<s && m!=a && m!=b);
            for(auto [mid,pairmask]:rules)
                if(mask==pairmask && mid==m)return;
            rules.push_back({m,mask});
        }
    }

    U solve(int N,const string& code){
        n=N;
        assert(n<=43&&code.size()<=24);
        size_t end=0;
        while(end<code.size()){
            int d=code[end++];
            assert(d==1||d==2||d==4);
            for(int i=0;i<=d;i++)
                s=max(s,int(code.at(end+i))+1);
            assert(s<=16);
            require(code[end],code[end+d],d==1?-1:code[end+d/2]);
            if(d==4)require(code[end+1],code[end+3],code[end+2]);
            end+=d+1;
        }
        assert(end==code.size()&&rules.size()<=6);
        for(int a=0;a<s;a++){
            if(pc(adj[a])>2)return 0;
            if(pc(adj[a])==1)root=a;
        }
        if(root<0)return 0;
        all=(1<<s)-1;
        // Fix an endpoint at slot 0. The two directions have equal counts
        // since reversing the reading replaces an odd distance d by N-1-d.
        U total=visit(0,0,s,0);
        add(total,total);
        return total;
    }
};

string decimal(U x){
    string a;
    do{a+=char('0'+int(x%10));x/=10;}while(x);
    reverse(a.begin(),a.end());
    return a;
}
