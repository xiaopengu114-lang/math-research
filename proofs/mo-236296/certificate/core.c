/* Integer checker for a piecewise-quadratic witness. C99 + signed __int128.
   All division uses truncation toward 0. The Python driver checks input bounds. */
#ifdef _WIN32
#define EX __declspec(dllexport)
#else
#define EX
#endif
typedef long long I;
typedef __int128 Z;
#define D (1LL<<20)
#define P (1LL<<24)
#define V (1LL<<46)
#define G (1LL<<28)
#define F (V/G)
#define INF (D*16385)
#define MAXJ 40
#define MAXN 1500
static I mx(I a,I b){return a>b?a:b;}
static I ab(I a){return a<0?-a:a;}
static I divz(Z a, I b){return (I)(a/b);}
typedef struct {
    int n; I h;
    I p[2][MAXJ+1],q[2][MAXJ+1],k[2][MAXJ+1];
} Arc;
static void setup(Arc *a,int n,I h,const I *p){
    a->n=n;a->h=h;
    for(int i=0;i<2;i++){
        a->q[i][0]=0;
        for(int j=0;j<=n;j++){
            a->p[i][j]=p[j];a->k[i][j]=0;
            if(j){
                a->q[i][j]=a->q[i][j-1]+p[j-1]+p[j];
                a->k[i][j-1]=divz((Z)(p[j]-p[j-1])*(V/P)*D,h);
            }
        }
        p+=n+1;
    }
}
/* q is twice the accumulated integral in units P on the unit-spaced grid. */
static I value(const Arc *a,int i,I x){
    if(x<0){x=-x;i=1-i;}
    I h=a->h,n=a->n;
    if(x>=n*h)return (a->q[i][n]*h+2*(x-n*h)*a->p[i][n])*(V/(2*P*D));
    I j=x/h,z=x-j*h;
    return (a->q[i][j]*h+2*a->p[i][j]*z)*(V/(2*P*D))+
        divz((Z)z*z*(a->p[i][j+1]-a->p[i][j])*(V/(2*P*D)),h);
}
static I deriv(const Arc *a,int i,I x){
    I h=a->h,n=a->n;
    if(x>=n*h)return a->p[i][n]*(V/P);
    I j=x/h,z=x-j*h;
    return a->p[i][j]*(V/P)+divz((Z)z*(a->p[i][j+1]-a->p[i][j])*(V/P),h);
}
static I curv(const Arc *a,int i,I x){
    if(x<0){x=-x-1;i=1-i;}
    int j=(int)(x/a->h);
    return j>=a->n?0:a->k[i][j];
}
typedef struct { I x,u,p,c,b,r; } Node;
static Node node(const Arc *a,const Arc *d,int i,I x,I tau,I m,I H,I b,I delta,I c){
    Node t;
    t.x=x;t.u=value(a,i,x);t.p=deriv(a,i,x)+delta;t.c=c;t.b=b;
    t.r=divz((Z)(t.u-value(d,i,x))*D,tau)-t.p-H+(m?divz((Z)c*D,m):0);
    return t;
}
static I mix(const I *b,I x,I l,I r){return *b+divz((Z)(x-l)*(b[3]-b[0]),r-l);}
static I base(const Node *t,I w){return t->r-divz((Z)t->b*w,P);}
/* The last two arguments are y and w(y)-lambda. */
static I rate(const Arc *a,int i,const Node *t,I y,I w){
    Z z=base(t,w);
    if(ab(y)!=INF){
        I d=value(a,i,t->x-y)-t->u-t->c;
        z+=(((Z)d*D+(Z)t->p*y)*D)/((Z)y*y);
    }
    return (I)(z/F)+32;
}
/* Upper bound for negative half of the second derivative times width^2. */
static I bend(I k,I k1,I ky,I width,I y,I tau){
    Z s=(Z)width*width;
    Z d=(Z)(k1-k)*s/(2*D*tau);
    if(y && ab(y)!=INF)d+=((Z)(k-ky)*s)/(2*(Z)y*y);
    return (I)(d/F)+8;
}
/* Parabola with endpoint data A,B and extra C*t*(1-t). */
static I top(I A,I B,I C){
    I u=C-ab(A-B);
    return mx(A,B)+(u>0?divz((Z)u*u+4*C-1,4*C):0);
}
static I floor_div(I a,I b){return a>=0?a/b:-1-((-a-1)/b);}
/* p and q list both sides of successive stages, B lists triples b,delta,c. */
EX int checkstage(int J,I h,I h1,const I *p,const I *q,I tau,I m,I H,int i,
                  int N,const I *X,const I *B,int L,const I *Y,const I *W,I *R){
    if(J>MAXJ || N>MAXN || J<1 || N<2)return 1;
    Arc a,d; setup(&a,J,h,p);setup(&d,J,h1,q);
    Node t[MAXN];
    I k[MAXN],k1[MAXN];
    for(int j=0;j<N;j++){
        I x=X[j];const I *b=B+3*j;
        t[j]=node(&a,&d,i,x,tau,m,H,b[0],b[1],b[2]);
        k[j]=curv(&a,i,x);k1[j]=curv(&d,i,x);
    }
    for(int id=0;id<L;id++){
        I y=Y[id],w=W[id],best=-(1LL<<60);
        if(y==0){
            if(m){R[id]=0;continue;}
            for(int j=0;j<N-1;j++){
                I U=(base(t+j,w)+k[j]/2)/F+32;
                I W2=(base(t+j+1,w)+k[j]/2)/F+32;
                I C=bend(k[j],k1[j],0,X[j+1]-X[j],0,tau);
                best=mx(best,top(U,W2,C));
            }
            if(id==0)best=mx(best,(base(t,w)+curv(&a,1-i,0)/2)/F+32);
            R[id]=best;continue;
        }
        I U=rate(&a,i,t,y,w);
        for(int j=0;j<N-1;j++){
            I x=X[j],r=X[j+1],W2=rate(&a,i,t+j+1,y,w);
            I l=x,y0=floor_div(l-y,h)+1;
            if(y0< -J)y0=-J;
            while(y0<=J && y+y0*h<r){
                I z=y+y0*h;
                const I *b=B+3*j;
                Node tt=node(&a,&d,i,z,tau,m,H,mix(b,z,x,r),mix(b+1,z,x,r),mix(b+2,z,x,r));
                I U2=rate(&a,i,&tt,y,w);
                I C=bend(k[j],k1[j],curv(&a,i,l-y),z-l,y,tau);
                best=mx(best,top(U,U2,C));
                l=z;U=U2;y0++;
            }
            I C=bend(k[j],k1[j],curv(&a,i,l-y),r-l,y,tau);
            best=mx(best,top(U,W2,C));
            U=W2;
        }
        R[id]=best;
    }
    return 0;
}
/* Terminal ratio sampled from zero to beyond the final knot. */
EX I terminal(int J,I h,const I *p,int i,I step){
    Arc a;setup(&a,J,h,p);
    I best=mx(0,p[i*(J+1)]*(G/P)),end=mx(16*D,h*J);
    for(I x=step;x<end+step;x+=step){
        I u=divz((Z)(value(&a,i,x)+1)*D,x);
        I f=x<=16*D?(I)((Z)x*x*x/((Z)D*D*D*16384/V)):V-divz((Z)12*D*V,x);
        best=mx(best,(u-f)/F+2);
    }
    return best;
}
