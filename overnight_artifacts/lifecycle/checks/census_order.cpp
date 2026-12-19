// An independent implementation, using a lexicographic scan, an ordinary
// height cut in every matching, and a quotient by translations and reversal.
// No bitsets, partial-word pruning or switch finder from census.cpp are used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Must run with assertions enabled
#endif
using namespace std;
using Word = array<int,13>;
using Action = pair<int,int>;
using Count = int64_t;
int n;
int reduce(int x){ return (x+n)%n; }

bool freeWord(const Word &p){
    for(int i=0;i<n;i++){
        int r=abs(p[i]-p[(i+1)%n]);
        if(r==1 || r==n-1)return false;
    }
    return true;
}

// An orbit representative is counted with its actual number of labelled
// cyclic words. In particular, translations need not act freely.
int weight(const Word &p){
    int stabilizer=0;
    for(int s=0;s<n;s++)for(int d: {-1,1}){
        bool fixed=true;
        for(int i=1;i<n;i++){
            int k=reduce(p[reduce(s+d*i)]-p[s]);
            if(k<p[i])return 0;
            if(k>p[i]){ fixed=false; break; }
        }
        stabilizer+=fixed;
    }
    assert(stabilizer>0 && 2*n%stabilizer==0);
    return 2*n/stabilizer;
}
Word normalize(const Word &p){
    Word best{}; best.fill(n);
    for(int s=0;s<n;s++)for(int d: {-1,1}){
        Word q{};
        for(int i=1;i<n;i++)q[i]=reduce(p[reduce(s+d*i)]-p[s]);
        best=min(best,q);
    }
    assert(weight(best));
    return best;
}

bool noChord(const Word &p){
    for(int i=0;i<n;i++){
        auto lo=p[i],hi=p[(i+1)%n];
        if(lo>hi)swap(lo,hi);
        int previous=-1, len=0, odd=0;
        for(int k=2;k<n;k++){
            int u=p[(i+k)%n], side=lo<u && u<hi;
            if(side!=previous){odd+=len%2;len=0;previous=side;}
            len++;
        }
        if(odd+len%2==1)return false;
    }
    return true;
}

set<Action> moves(const Word &p,int &mid){
    set<Action> result;
    mid=0;
    for(int b=0;b<n;b++){
        int mate[13]; mate[p[b]]=-1;
        for(int i=1;i<n;i+=2){
            int u=p[(i+b)%n],v=p[(i+1+b)%n];
            mate[u]=v;mate[v]=u;
        }
        mid+=mate[reduce(p[b]-1)]==reduce(p[b]+1);
        for(int cut=0;cut<n;cut++){
            if(mate[cut]<0)continue;
            int w=reduce(mate[cut]-cut)-1;
            if(w<2 || mate[reduce(cut+1)]!=reduce(cut+w))continue;
            bool eligible=true;
            for(int i=2;i<w;i++){
                int y=mate[reduce(cut+i)];
                if(y==-1) continue;
                int r=reduce(y-cut);
                if(r<2||r>=w){eligible=false;break;}
            }
            if(eligible)result.emplace(min(cut,reduce(cut+w)),max(cut,reduce(cut+w)));
        }
    }
    return result;
}

// This search uses canonical words only. Reversing the traversal takes
// P_b to the reversed matching, preserving all the undirected tests.
bool locked(const Word &p,const set<Action>& choices){
    set<Word> reached{p};
    vector<Word> stack{p};
    while(!stack.empty()){
        Word u=stack.back();stack.pop_back();
        int ignored;
        auto actions=u==p?choices:moves(u,ignored);
        for(auto pair:actions){
            Word v=u;
            for(int x:{pair.first,pair.second}){
                int y=reduce(x+1);
                swap(*find(v.begin(),v.begin()+n,x),*find(v.begin(),v.begin()+n,y));
            }
            if(!freeWord(v))return false;
            Word q=normalize(v);
            if(reached.insert(q).second)stack.push_back(q);
        }
    }
    return true;
}
int main(int argc,char **argv){
    assert(argc==2); n=atoi(argv[1]); assert(5<=n && n<=13 && n%2);
    Word p{}; for(int i=0;i<n;i++)p[i]=i;
    Count A=0,AB=0,C=0,D=0,noV=0,sumV=0,shortCount=0,sumShort=0,
          pairsShort=0,longX=0,noShortX=0,multiple=0,classes=0,tested=0,
          incidences=0,shortStep=0,firstStep=0,later=0;
    do{
        if(!freeWord(p))continue;
        ++tested;
        int w=weight(p); if(!w)continue;
        ++classes;A+=w;
        int mid;
        auto actions=moves(p,mid);
        if(!mid)noV+=w;
        sumV+=w*mid;
        if(noChord(p)){C+=w;assert(mid==0 && actions.empty());}
        if(actions.empty()){ D+=w; continue; }
        AB+=w;
        int count=0;
        for(auto [x,y]:actions)count+=min(y-x,n+x-y)==3;
        if(count)shortCount+=w;else noShortX+=w;
        sumShort+=count*w;
        pairsShort+=w*count*(count-1)/2;
        if(count>=2)multiple+=w;
        if((int)actions.size()!=count)longX+=w;
        bool shortNow=false, now=false;
        for(auto [x,y]:actions){
            Word v=p;
            for(int &z:v) {
                if(z==x || z==y)z=reduce(z+1);
                else if(z==reduce(x+1) || z==reduce(y+1))z=reduce(z-1);
            }
            if(freeWord(v))continue;
            now=true;
            if(min(y-x,n+x-y)!=3)continue;
            shortNow=true;
            // Independently count the actual unit edges in the image.
            for(int j=0;j<n;j++){
                int d=abs(v[j]-v[(j+1)%n]);
                incidences+=w*(d==1 || d==n-1);
            }
        }
        bool stuck=locked(p,actions);
        if(stuck)D+=w;
        assert(!now || !stuck);
        if(shortNow)shortStep+=w;
        if(now)firstStep+=w;
        if(!stuck && !now)later+=w;
    }while(next_permutation(p.begin()+1,p.begin()+n));
    assert(tested==A);
    assert(shortStep<=firstStep && incidences>=shortStep && firstStep+later==A-D);
    cerr<<"classes "<<classes<<", sum of weights "<<tested<<endl;
    cout<<"N A AxB R D C noV sumV short sumShort pairsShort longX noShortX multiple triggers shortExit oneExit delayed\n"
        <<n<<' '<<A<<' '<<AB<<' '<<A-AB<<' '<<D<<' '<<C
        <<' '<<noV<<' '<<sumV<<' '<<shortCount<<' '<<sumShort<<' '<<pairsShort<<' '
        <<longX<<' '<<noShortX<<' '<<multiple<<' '
        <<incidences<<' '<<shortStep<<' '<<firstStep<<' '<<later<<'\n';
}
