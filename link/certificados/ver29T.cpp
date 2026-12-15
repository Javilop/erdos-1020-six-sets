// Segundo verificador. Se llevan coeficientes sobre cada conjunto literal.
// No usa biblioteca de PL, ni generador de desigualdades ni tabla de búsqueda.
#include <cstdint>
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
   const string mode=selected;
   int r,k,n; long long den,d;string p,resto;
   exigir(bool(cin>>r>>k>>n>>den>>d>>p));
   exigir(k==4&&n==29&&r==6&&p=="1112222222222222"&&den==1000000000&&d>=1&&d<den);
   auto make=[](initializer_list<int> pts){Set a=0;for(int u:pts)a|=1u<<u;return a;};
   vector<Set> U0,N0;
   long long delta=24140;
   if(mode=="yes") {U0={make({3,4,9,10,15,16})};}
   else if(mode=="no") {U0={make({3,4,5,6,11,12})};N0={make({3,4,9,10,15,16})};}
   else throw invalid_argument("caso inexistente");
   long long bonus;int idx,np,nn;
   exigir(bool(cin>>bonus>>idx>>np)&&np>=0&&np<=3);
   vector<int> P(np);for(int &x:P)exigir(bool(cin>>x));
   exigir(bool(cin>>nn)&&nn>=0&&nn<=3);
   vector<int> N(nn);for(int &x:N)exigir(bool(cin>>x));
   if(np)exigir(bonus>(delta-1)*den&&bonus<=delta*den&&find(P.begin(),P.end(),idx)!=P.end());
   else {delta=0;exigir(idx==-1&&bonus==0);}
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
   const int B=cambios.size(); exigir(B==8192);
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
   auto literal=[&](int i){
       Set z=primeras.at(i);
       exigir(!(z&7));for(int j:pares)exigir(((z>>j)&3)==0||((z>>j)&3)==3);
       return z;
   };
   vector<Set> pos,neg;
   for(int i:P)pos.push_back(literal(i));
   for(int i:N)neg.push_back(literal(i));
   exigir(pos==U0&&neg==N0);
   if(np)coef.at(id.at(literal(idx)))-=Z(bonus)*B;
   for(size_t i=0;i<real.size();i++){
       Set a=real[i];
       if(a&7){for(Set o:pos)if(precede(a,o))fijo[i]=true;}
       else{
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
      // Un intercambio que mueve cero o dos puntos de un conjunto no lo cambia.
      // Basta consultar el diccionario una vez por orientación distinta de cada
      // entrada. Las 8192 asignaciones se siguen comprobando una por una.
      array<unsigned,4> usados={};
      array<array<int,8192>,4> indices;
      for(int j=0;j<m;j++){
         for(unsigned i=0;i<pares.size();i++)
            if(intercambio(a[j],Set(1)<<pares[i])!=a[j])usados[j]|=1u<<i;
         unsigned c=usados[j];
         for(;;){
           indices[j][c]=id.at(intercambio(a[j],cambios[c]));
           if(!c)break;
           c=(c-1)&usados[j];
         }
      }
      for(int c=0;c<B;c++){
         array<Set,4> actuales={};
         for(int j=0;j<m;j++){
            int ix=indices[j][c&usados[j]];
            actuales[j]=real[ix];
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
