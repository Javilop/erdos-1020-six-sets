// Segundo verificador. Se llevan coeficientes sobre cada conjunto literal.
// No usa biblioteca de PL, ni generador de desigualdades ni tabla de búsqueda.
#include <iostream>
#include <vector>
#include <string>
#include <array>
#include <map>
#include <sstream>
#include <unordered_map>
#include <algorithm>
#include <stdexcept>
using namespace std;
using Z=__int128;
using Set=uint32_t;
using Key=uint64_t;
struct Grupo { Set base; int numero;};
static void exigir(bool b){if(!b)throw invalid_argument("fila rechazada");}
int peso(Set a){return __builtin_popcount(a);}
template<class F> void enumerar(int n,int r,F &f){
 auto visita=[&](auto &go,int b,int z,Set t)->void{
    if(!z){f(t);return;}
    for(int i=b;i<=n-z;i++)go(go,i+1,z-1,t|(Set(1)<<i));
 };
 visita(visita,0,r,0);
}
bool precede(Set a,Set b){
   while(a&&b){
     if(__builtin_ctz(a)>__builtin_ctz(b))return false;
     a&=a-1;b&=b-1;
   }
   return !a&&!b;
}
// Programar todos los puntos respetando las fechas máximas de sus cuatro conjuntos.
// Recorrer de izquierda a derecha los puntos distintos presentes en la lista.
bool posible(array<Set,4> const&a, int num, array<int,4> const&rep){
   Set mask=a[0]|a[1]|a[2]|a[3];int hechos=0;
   while(mask){
      int j=__builtin_ctz(mask);
      for(int l=0;l<num;l++)hechos+=((a[l]>>j)&1)*rep[l];
      if(hechos>j+1)return false;
      mask&=mask-1;
   }
   return true;
}
Set intercambio(Set a,Set p){
   Set w=((a>>1)^a)&p;
   return a^w^(w<<1);
}
long long binom(int n,int k){
   long long x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;
}
int main(int argc,char**argv){
 try{
   exigir(argc==2);
   const string selected=argv[1];
   bool extended=selected.size()>4&&selected.substr(selected.size()-4)=="Plus";
   const string mode=extended?selected.substr(0,selected.size()-4):selected;
   int r,k,n; long long den,d;string p,resto;
   exigir(bool(cin>>r>>k>>n>>den>>d>>p));
   exigir(k==4&&den==1000000000&&d==1);
   bool supl=false;
   vector<Set> U0,N0;
   long long delta=0;
   auto make=[](initializer_list<int> pts){Set a=0;for(int u:pts)a|=1u<<u;return a;};
   if(mode=="l2"){supl=true;exigir(r==2&&n==16);delta=10;U0=vector<Set>{make({3,4})};N0=vector<Set>{};}
   if(mode=="c3"){supl=true;exigir(r==3&&n==13);delta=2;U0=vector<Set>{make({3,4,5})};N0=vector<Set>{make({8,9,10})};}
   if(mode=="c4"){supl=true;exigir(r==4&&n==17);delta=15;U0=vector<Set>{make({3,4,5,6})};N0=vector<Set>{make({11,12,13,14})};}
   if(mode=="c50"){supl=true;exigir(r==5&&n==21);delta=154;U0=vector<Set>{make({3,4,5,6,7})};N0=vector<Set>{make({14,15,16,17,18}),make({3,8,9,14,15})};}
   if(mode=="c510"){supl=true;exigir(r==5&&n==21);delta=154;U0=vector<Set>{make({3,8,9,14,15})};N0=vector<Set>{make({14,15,16,17,18}),make({4,5,12,13,18})};}
   if(mode=="c511"){supl=true;exigir(r==5&&n==21);delta=154;U0=vector<Set>{make({3,8,9,14,15}),make({4,5,12,13,18})};N0=vector<Set>{make({14,15,16,17,18})};}
   if(mode=="a30"){supl=true;exigir(r==3&&n==14);delta=18;U0=vector<Set>{make({3,4,6})};N0=vector<Set>{make({5,6,13}),make({3,4,13})};}
   if(mode=="a31"){supl=true;exigir(r==3&&n==14);delta=18;U0=vector<Set>{make({3,4,13})};N0=vector<Set>{make({5,6,13})};}
   if(mode=="b30"){supl=true;exigir(r==3&&n==15);delta=33;U0=vector<Set>{make({3,4,6})};N0=vector<Set>{make({5,6,14}),make({3,4,13})};}
   if(mode=="b31"){supl=true;exigir(r==3&&n==15);delta=33;U0=vector<Set>{make({3,4,13})};N0=vector<Set>{make({5,6,14})};}
   if(mode=="sinW"){supl=true;exigir(r==3&&n==16);delta=45;U0=vector<Set>{make({3,4,6})};N0=vector<Set>{make({3,4,15})};}
   if(mode=="conY"){supl=true;exigir(r==3&&n==16);delta=45;U0=vector<Set>{make({3,5,6})};N0=vector<Set>{};}
   if(mode=="a400"){supl=true;exigir(r==4&&n==18);delta=121;U0=vector<Set>{make({3,4,5,7})};N0=vector<Set>{make({5,6,16,17}),make({5,7,10,11}),make({3,4,10,11})};}
   if(mode=="a401"){supl=true;exigir(r==4&&n==18);delta=121;U0=vector<Set>{make({3,4,10,11})};N0=vector<Set>{make({5,6,16,17}),make({5,7,10,11})};}
   if(mode=="a41"){supl=true;exigir(r==4&&n==18);delta=121;U0=vector<Set>{make({5,7,10,11})};N0=vector<Set>{make({5,6,16,17})};}
   if(mode=="b40"){supl=true;exigir(r==4&&n==19);delta=216;U0=vector<Set>{make({3,4,5,7})};N0=vector<Set>{make({5,6,17,18}),make({3,4,7,16})};}
   if(mode=="b41"){supl=true;exigir(r==4&&n==19);delta=216;U0=vector<Set>{make({3,4,7,16})};N0=vector<Set>{make({5,6,17,18})};}
   if(mode=="d40"){supl=true;exigir(r==4&&n==20);delta=286;U0=vector<Set>{make({3,4,5,7})};N0=vector<Set>{make({3,4,12,13})};}
   if(mode=="d41"){supl=true;exigir(r==4&&n==20);delta=286;U0=vector<Set>{make({3,4,12,13})};N0=vector<Set>{};}
   if(mode=="a50"){supl=true;exigir(r==5&&n==22);delta=931;U0=vector<Set>{make({3,4,5,6,8})};N0=vector<Set>{make({5,6,19,20,21}),make({3,4,8,15,16})};}
   if(mode=="a510"){supl=true;exigir(r==5&&n==22);delta=931;U0=vector<Set>{make({3,4,8,15,16})};N0=vector<Set>{make({5,6,19,20,21}),make({5,6,8,15,16})};}
   if(mode=="a511"){supl=true;exigir(r==5&&n==22);delta=931;U0=vector<Set>{make({5,6,8,15,16})};N0=vector<Set>{make({5,6,19,20,21})};}
   if(mode=="d50"){supl=true;exigir(r==5&&n==23);delta=1365;U0=vector<Set>{make({3,4,5,6,8})};N0=vector<Set>{make({3,4,8,15,16})};}
   if(mode=="d51"){supl=true;exigir(r==5&&n==23);delta=1365;U0=vector<Set>{make({3,4,8,15,16})};N0=vector<Set>{};}
   bool aux=(mode=="u2"||mode=="u3"||mode=="u4"||mode=="u5");
   bool next26=(mode=="ia"||mode=="ib"||mode=="ob"||aux);
   if(!supl)exigir(n==(next26?26:25)&&r==(aux?int(mode[1]-'0'):6));
   if(!supl)delta=next26?binom(17,r-1):binom(25,6)-binom(22,6)-binom(23,6)+1;
   long long bonus;int idx,np,nn;
   exigir(bool(cin>>bonus>>idx>>np)&&np>0&&np<=3);
   vector<int> P(np);for(int &x:P)exigir(bool(cin>>x));
   exigir(bool(cin>>nn)&&nn>=0&&nn<=3);
   vector<int> N(nn);for(int &x:N)exigir(bool(cin>>x));
   Set star=0;
   if(extended){
       exigir(n==4*r+1&&r>=4&&r<=6);
       delta=r==4?17:r==5?172:1688;
       for(int j=0;j<r;j++)star|=1u<<(r+1+3*j);
   }
   exigir(bonus>(delta-1)*den&&bonus<=delta*den&&find(P.begin(),P.end(),idx)!=P.end());
   exigir(p.substr(0,3)=="111");
   vector<int> pares;
   int t=0;
   vector<Set> piezas;
   for(char c:p){
      exigir(c=='1'||c=='2');exigir(t+c-'0'<=n);
      if(c=='2')pares.push_back(t);
      piezas.push_back(Set(c=='2'?3:1)<<t);
      t+=c-'0';
   }
   exigir(t==n);
   vector<Set> cambios{0};
   for(int a:pares){
      size_t l=cambios.size();
      for(size_t h=0;h<l;h++)cambios.push_back(cambios[h]|(Set(1)<<a));
   }
   const int B=cambios.size();
   map<Key,Grupo> g;
   unordered_map<Set,int> id;
   vector<Set> real;
   vector<Z> coef;
   vector<char> fijo;
   int total=0;
   auto entrada=[&](Set a){
      Key z=0;
      for(Set b:piezas)z=3*z+peso(b&a);
      auto &b=g[z];b.base=a;b.numero++;
      id.emplace(a,real.size());real.push_back(a);
      bool dentro=a&7;
      if(dentro)total++;
      coef.push_back((dentro?Z(den):-Z(den))*B);
      fijo.push_back(posible({a,0,0,0},1,{4,0,0,0}));
      exigir(!(fijo.back()&&dentro));
   };
   enumerar(n,r,entrada);
   exigir(total==binom(n,r)-binom(n-3,r)&&real.size()==size_t(binom(n,r)));
   vector<Set> primeras;
   for(auto const&par:g){
      Set x=par.second.base;
      for(int j:pares)if(((x>>j)&3)==2)x^=(3u<<j);
      primeras.push_back(x);
      int libres=0;
      for(int a:pares)libres+=((x>>a)&3)==1;
      exigir((1<<libres)==par.second.numero);
   }
   vector<int> directo;
   if(r==6){
       directo.assign(size_t(1)<<n,-1);for(size_t i=0;i<real.size();i++)directo[real[i]]=int(i);
   }
   Set E=make({3,4,5,6,7,8}),A=make({3,4,13,14,19,20}),D=make({5,6,9,10,17,18}),C=make({7,8,13,14,17,18});
   auto literal=[&](int i){
       Set z=primeras.at(i);
       exigir(!(z&7));for(int j:pares)exigir(((z>>j)&3)==0||((z>>j)&3)==3);
       return z;
   };
   vector<Set> pos,neg;
   for(int i:P)pos.push_back(literal(i));
   for(int i:N)neg.push_back(literal(i));
   Set Z0=make({17,18,19,20,21,22});
   Set X=make({5,6,10,11,16,17}),Y=make({3,4,8,14,15,24}),H=make({3,4,5,6,7,9});
   if(supl)exigir(pos==U0&&neg==N0);
   else if(aux)exigir(pos==vector<Set>{Set(((1u<<r)-1)<<3)}&&neg.empty());
   else if(mode=="ia")exigir(pos==vector<Set>{X}&&neg.empty());
   else if(mode=="ib")exigir(pos==vector<Set>{Y}&&neg==vector<Set>{X});
   else if(mode=="ob")exigir(pos==vector<Set>{H}&&neg==vector<Set>{X,Y});
   else if(mode=="inA")exigir(pos==vector<Set>{A}&&neg==vector<Set>{Z0});
   else if(mode=="outB")exigir(pos==vector<Set>{E}&&neg==vector<Set>{A,D,Z0});
   else if(mode=="inC")exigir(pos==vector<Set>{D,C}&&neg==vector<Set>{A,Z0});
   else if(mode=="outC")exigir(pos==vector<Set>{D}&&neg==vector<Set>{A,C,Z0});
   else throw invalid_argument("caso inexistente");
   coef.at(id.at(literal(idx)))-=Z(bonus)*B;
   for(size_t i=0;i<real.size();i++){
       Set a=real[i];
       if(a&7){for(Set o:pos)if(precede(a,o))fijo[i]=true;}
       else{
          if(extended&&precede(star,a))fijo[i]=true;
          for(Set o:neg)if(precede(o,a))fijo[i]=true;
          for(Set o:pos)for(int b=1;b<=3;b++)if(posible({a,o,0,0},2,{b,4-b,0,0}))fijo[i]=true;
       }
   }
   for(Set z:pos)exigir(!fijo.at(id.at(z)));
   array<array<int,4>,11> rep={{{1,1,0,0},{1,3,0,0},{2,2,0,0},{3,1,0,0},{2,1,1,0},{1,2,1,0},{1,1,1,1},{1,1,2,0},{2,1,1,0},{1,2,1,0},{1,1,1,1}}};
   long long filas=0;
   string line;getline(cin,line);
   exigir(line.empty());
   while(getline(cin,line)){
      istringstream fila(line);long long h;int typ;
      exigir(bool(fila>>h>>typ)&&typ>=0&&typ<7+4*np&&h>0&&h<1000000000000000000LL);
      int o=typ<7?-1:(typ-7)/4;
      if(o>=0)typ=7+(typ-7)%4;
      int k0=typ<=3?2:typ<=5?3:typ==6?4:typ==10?3:2;
      int m=k0+(o>=0);
      array<Set,4> a={};
      if(o>=0)a[k0]=pos.at(o);
      for(int j=0;j<k0;j++){int u;exigir(bool(fila>>u)&&u>=0&&size_t(u)<primeras.size());a[j]=primeras[u];}
      exigir(!(fila>>resto));filas++;exigir(filas<=2000000);
      bool dentro=a[0]&7;
      if(typ==0)exigir(dentro==bool(a[1]&7));
      else{
         exigir(!dentro);
         for(int j=1;j<k0;j++)exigir(a[j]&7);
         // En cada par, ensayar todas las formas de repartir las fechas
         // entre sus dos posiciones y quedarse con la más equilibrada.
         for(int u:pares){
             int libre=0,v=0;
             for(int j=0;j<m;j++)if(((a[j]>>u)&3)==1){libre|=1<<j;v+=rep[typ][j];}
             int best=v,mejor=0;
             for(int q=libre;q;q=(q-1)&libre){
                int y=0;
                for(int j=0;j<m;j++)if((q>>j)&1)y+=rep[typ][j];
                if(max(y,v-y)<best){best=max(y,v-y);mejor=q;}
             }
             for(int j=0;j<m;j++)if((mejor>>j)&1)a[j]^=3u<<u;
         }
      }
      for(Set cambio:cambios){
         array<Set,4> actuales={};
         for(int j=0;j<m;j++){
            Set b=intercambio(a[j],cambio);actuales[j]=b;
            int ix=directo.empty()?id.at(b):directo[b];
            exigir(ix>=0);
            if(j<k0)coef[ix]+=(j?-Z(h):Z(h));
         }
         exigir(typ?posible(actuales,m,rep[typ]):precede(actuales[dentro?0:1],actuales[dentro?1:0]));
      }
   }
   exigir(cin.eof()&&filas>0);
   int ceros=0;
   for(size_t j=0;j<coef.size();j++){
       if(fijo[j])ceros++;else exigir(coef[j]>=Z(d)*B);
   }
   cout<<"r="<<r<<" conjuntos="<<real.size()<<" fijos individuales="<<ceros<<" grupos="<<g.size()<<" filas="<<filas
       <<" permutaciones="<<B<<" instancias="<<filas*B<<" rama="<<selected<<" cota="<<(total-delta)<<" OK\n";
 }catch(exception const&e){cerr<<e.what()<<'\n';return 1;}
}
