(* ::Package:: *)

(* ::Text:: *)
(*In the name of the variables in the codes, the letter 'u' in front of a digit means 'underline'. They correspond to the names of the variables in the paper. Similarly, 'm' in front of a digit means 'mirror'*)
(*In the derivations, s and m^2 are real numbers*)


(* ::Section::Closed:: *)
(*1. Functions*)


(* ::Subsection::Closed:: *)
(*Basic Functions*)


ComplexIntegrate[expr_,x_,poles_]:=Total[Residue[expr,{x,#}]*2 Pi I&/@poles]
RealIntegrate[expr_,x_]:=(Limit[#,x->Infinity]-Limit[#,x->-Infinity])&[Integrate[expr,x]]


ComplexIntegrate[expr_,x_,poles_]:=Total[Residue[expr,{x,#}]*2 Pi I&/@poles]


Omega[d_]:=2 Pi^(d/2)/Gamma[d/2]


RandomRational[n_]:=Sign[RandomInteger[{0,1}]-1/2]*RandomInteger[{1,n}]/RandomInteger[{1,n}]
RandomPositiveRational[n_]:=RandomInteger[{1,n}]/RandomInteger[{1,n}]
RandomNumericCheck//ClearAll
Options[RandomNumericCheck]={PositiveVariables->{}}
RandomNumericCheck[expr_,OptionsPattern[]]:=Module[{numerics,vars,pvars},
	pvars=OptionValue[PositiveVariables];
	vars=Variables[expr];
	numerics=Join[
		#->RandomPositiveRational[10000]&/@pvars,
		#->RandomRational[10000]&/@Complement[vars,pvars]
	];
	{expr/.numerics//Together,numerics}
]


(*Minkowskian inner product*)

SP[list1_,list2_]:=Module[{dim=Length[list1]},
	If[Length[list2]=!=dim,Return[$Failed]];
	list1.DiagonalMatrix[Join[{1},Table[-1,dim-1]]].list2
]
SP[list_]:=SP[list,list]


(* ::Subsection::Closed:: *)
(*AReIm *)


(*Re and Im for Analytical expressions*)

AReIm[expr_,complexVars_]:=Module[{expanded,i},
	expanded=ComplexExpand[expr,complexVars]/.I->i;
	{#/.i->0,D[#,i]}&/@expanded
]
AReIm[expr_]:=AReIm[expr,{}]


(* ::Subsection::Closed:: *)
(*HiddenRelations*)


Get[NotebookDirectory[]<>"HiddenRelations.wl"]


(* ::Section::Closed:: *)
(*2. The one loop example*)


(* ::Subsection:: *)
(*2.1 Define propagators*)


(*in this section p stands for |p|*)
mp={p,p,0};
ml={x,y,z};
P1=SP[ml]-m^2;
P2=SP[ml+mp]-m^2;
D1=P1-I eta1
D2=P2-I eta2
bD1=P1+I eta1









(*square roots*)
r1=Sqrt[y^2+z^2+m^2+I eta1];
r2=Sqrt[(y+p)^2+z^2+m^2+I eta2];
ru1=-Sqrt[y^2+z^2+m^2-I eta1];


(*poles*)
Z1=r1;
Z2=-p+r2;
Zu1=ru1;


(*check poles*)
D1/.x->Z1//Expand
D2/.x->Z2//Expand
bD1/.x->Zu1//Expand


(* ::Subsection:: *)
(*2.2. Derivations*)


(* ::Subsubsection::Closed:: *)
(*2.2.1 IBP example without mirroring eta1*)


ibp12=(D[1/(D1 D2),#]&/@{x,y}).{p,p}//Simplify;
ibp12Expression=1/D2^2-1/D1^2-I (eta2-eta1)(1/(D1 D2^2)+1/(D1^2 D2));
ibp12-ibp12Expression//Together


(* ::Subsubsection::Closed:: *)
(*2.2.2 IBP example with mirroring eta1*)


ibpm12=(D[1/(bD1 D2),#]&/@{x,y}).{p,p}//Simplify;
ibpm12Expression=1/D2^2-1/bD1^2-I (eta2+eta1)(1/(bD1 D2^2)+1/(bD1^2 D2));
ibp12-ibp12Expression//Together


(* ::Subsubsection:: *)
(*2.2.3 Direct integration of I_{2,0}|_{1-cut}*)


Integrate[ 
	1/(I \[Pi]^(d/2)) 2 \[Pi] I  D[1/D[P1,x],x] DiracDelta[P1],
	{x,-Infinity,Infinity},
	Assumptions->{Im[y]==0,Im[z]==0,m>0}
]
Integrate[(%/.(y^2+z^2->l^2))*l^(d-2)*Omega[d-1],{l,0,Infinity},Assumptions->{m>0,d>1,d<4}]



(* ::Subsubsection::Closed:: *)
(*2.2.4 Checking the expression B12*)


r12=r1+r2;
B12=(I \[Pi] r12 )/(2 (r1^2) (r2^2) (p^2-r12^2) ) (1+(2 p^2)/(p^2-r12^2)-r12^2/(r1 r2));(*expression in the paper*)


integrand12=(D1+D2)/(D1^2D2^2);
poles12={Z1,Z2}
checkpoles12=Expand[(Denominator[integrand12]/.x->#)&/@poles12]


integrationX12=ComplexIntegrate[integrand12,x,poles12]


checkintegrationX12=B12-integrationX12;
checkintegrationX12//Together


(* ::Subsubsection::Closed:: *)
(*2.2.5 Checking the behavior of B12 at y->Infinity*)


Limit[y^5 B12/.{eta1->0,eta2->0},y->Infinity]
Limit[y^5 B12/.{eta1->0,eta2->0},y->-Infinity]



(* ::Subsubsection::Closed:: *)
(*2.2.6 Checking the expression of Integrate[B12,y] (beta12)*)


repIntB12={
q1->A+I eta1,
q2->A+I eta2,
A->m^2+z^2,
Q12->eta12^2+4F12 p^2,
F12->q1+I eta12 y/p,
eta12->eta1-eta2
}


IntB12=-((I p \[Pi] )/(2 Q12))((3 q1+4 y^2-F12)/(q1 r1)-(3 q2+4 (p+y)^2-F12)/(q2 r2))//.repIntB12;(*expression in the paper*)


checkIntB12=D[IntB12,y]-B12;


(*it is very slow to use Together in a symbolic way here. So we can check the numeric value by many times.*)
checkIntB12//RandomNumericCheck
Table[checkIntB12//RandomNumericCheck,20][[All,1]]


(* ::Subsubsection::Closed:: *)
(*2.2.7 Checking the relation of Q12*)


Q12+(p^2-r12^2)(p^2-(r1-r2)^2)//.repIntB12//Expand


(* ::Subsubsection::Closed:: *)
(*2.2.8 Apparent pole(s) of B12 (Solution of Q12=0)*)


(*check it is linear*)
CoefficientRules[Q12//.repIntB12,y]


solQ12=I/4 ((eta1-eta2)/p+(4 p (z^2+m^2+I eta1))/(eta1-eta2))(*expression in the paper*)
Q12//.repIntB12/.y->solQ12//Simplify


(* ::Subsubsection::Closed:: *)
(*2.2.9 Substitution of the pole to r1 and r2*)


r1/.y->solQ12//Factor
r2/.y->solQ12//Factor


(* ::Subsubsection::Closed:: *)
(*2.2.10 Check p^2-(r1-r2)^2 at the solution of Q12=0*)


checkFactorInQ12=p^2-(r1-r2)^2/.y->solQ12;
checkFactorInQ12=checkFactorInQ12/.Sqrt[x_]:>Sqrt[Factor[x]]
RandomNumericCheck[checkFactorInQ12,PositiveVariables->{eta1,eta2}]//FullSimplify
Table[RandomNumericCheck[checkFactorInQ12/.y->solQ12,PositiveVariables->{eta1,eta2}],20][[All,1]]//FullSimplify


(* ::Subsubsection::Closed:: *)
(*2.2.11 Branch cuts of B12*)


(*expressions in the paper*)
branchCut1={1/Sqrt[2] (K1-(I eta1)/K1),-(1/Sqrt[2])(K1-(I eta1)/K1)}/.K1->Sqrt[Sqrt[eta1^2+(z^2+m^2+R1)^2]-(z^2+m^2+R1)];
branchCut2={-p+1/Sqrt[2] (K2-(I eta2)/K2),-p-1/Sqrt[2] (K2-(I eta2)/K2)}/.K2->Sqrt[Sqrt[eta2^2+(z^2+m^2+R2)^2]-(z^2+m^2+R2)];


(*check*)
(r1^2/.y->#)&/@branchCut1//FullSimplify
(r2^2/.y->#)&/@branchCut2//FullSimplify


(* ::Subsubsection::Closed:: *)
(*2.2.12 Check the limit IntB12 (beta12)*)


Limit[IntB12,y->Infinity]
Limit[IntB12,y->-Infinity]


(*eta1=eta2, check the factor in the bracket*)
beta12FactorInBracket=(3 q1+4 y^2-F12)/(q1 r1)-(3 q2+4 (p+y)^2-F12)/(q2 r2)//.repIntB12;
beta12FactorInBracketEta1EqEta2=(2 p y +p^2)/(q1 r1 r2 r12) (2 q1 + 4 y^2 - 4 r1 r12)//.repIntB12;

beta12FactorInBracket-beta12FactorInBracketEta1EqEta2/.eta2->eta1//Together


(*eta1=eta2, check the limit*)
Limit[IntB12/.eta2->eta1,y->Infinity]
Limit[IntB12/.eta2->eta1,y->-Infinity]


(* ::Subsubsection::Closed:: *)
(*2.2.13 Checking the expression Bu12*)


ru12=ru1+r2;
Bu12=(I \[Pi] ru12 )/(2 (ru1^2) (r2^2) (p^2-ru12^2) ) (1+(2 p^2)/(p^2-ru12^2)-ru12^2/(ru1 r2));(*expression in the paper*)


integrandu12=(bD1+D2)/(bD1^2D2^2);
polesu12={Zu1,Z2}
checkpolesu12=Expand[(Denominator[integrandu12]/.x->#)&/@polesu12]//Simplify


integrationXu12=ComplexIntegrate[integrandu12,x,polesu12]


checkintegrationXu12=Bu12-integrationXu12;
checkintegrationXu12//Together


(* ::Subsubsection::Closed:: *)
(*2.2.14 Checking the behavior of Bu12 at y->Infinity*)


Limit[Bu12/.{eta1->0,eta2->0},y->Infinity]
Limit[Bu12/.{eta1->0,eta2->0},y->-Infinity]



(* ::Subsubsection::Closed:: *)
(*2.2.15 Checking the expression of Integrate[Bu12,y] (betau12)*)


repIntBu12={
qu1->A-I eta1,
q2->A+I eta2,
A->m^2+z^2,
Qu12->etau12^2+4Fu12 p^2,
Fu12->qu1-I etau12 y/p,
etau12->eta1+eta2
}


IntBu12=-((I p \[Pi] )/(2 Qu12))((3 qu1+4 y^2-Fu12)/(qu1 ru1)-(3 q2+4 (p+y)^2-Fu12)/(q2 r2))//.repIntBu12;(*expression in the paper*)


checkIntBu12=D[IntBu12,y]-Bu12;


(*it is very slow to use Together in a symbolic way here. So we can check the numeric value by many times.*)
checkIntBu12//RandomNumericCheck
Table[checkIntBu12//RandomNumericCheck,20][[All,1]]


(* ::Subsubsection::Closed:: *)
(*2.2.16 Checking the relation of Qu12*)


Qu12+(p^2-ru12^2)(p^2-(ru1-r2)^2)//.repIntBu12//Expand


(* ::Subsubsection::Closed:: *)
(*2.2.17 Apparent pole(s) of Bu12 (Solution of Qu12=0)*)


(*check it is linear*)
CoefficientRules[Qu12//.repIntBu12,y]


solQu12=-(I/4)((eta1+eta2)/p+(4 p (z^2+m^2-I eta1))/(eta1+eta2))(*expression in the paper*)
Qu12//.repIntBu12/.y->solQu12//Simplify


(* ::Subsubsection::Closed:: *)
(*2.2.18 Substitution of the pole to ru1 and r2*)


ru1/.y->solQu12//Factor
r2/.y->solQu12//Factor


(* ::Subsubsection::Closed:: *)
(*2.2.19 Check p^2-(r1-r2)^2 at the solution of Qu12=0*)


checkFactorInQu12=p^2-(ru1-r2)^2/.y->solQu12;
checkFactorInQu12=checkFactorInQu12/.Sqrt[x_]:>Sqrt[Factor[x]]
RandomNumericCheck[checkFactorInQu12,PositiveVariables->{eta1,eta2}]//FullSimplify
Table[RandomNumericCheck[checkFactorInQu12/.y->solQ12,PositiveVariables->{eta1,eta2}],20][[All,1]]//FullSimplify


(* ::Subsubsection::Closed:: *)
(*2.2.20 Branch cuts from ru1*)


(*expressions in the paper*)
branchCutu1={1/Sqrt[2] (Ku1+(I eta1)/Ku1),-(1/Sqrt[2])(Ku1+(I eta1)/Ku1)}/.Ku1->Sqrt[Sqrt[eta1^2+(z^2+m^2+R1)^2]-(z^2+m^2+R1)];


(*check*)
(ru1^2/.y->#)&/@branchCutu1//FullSimplify


(* ::Subsubsection::Closed:: *)
(*2.2.21 Check the limit IntBu12 (betau12)*)


Limit[IntBu12,y->Infinity]
Limit[IntBu12,y->-Infinity]





(* ::Section::Closed:: *)
(*3. The two-loop dbox with massive propagators*)


(* ::Subsection::Closed:: *)
(*3.1 Define family*)


(*In this section p1-p4 stands for Minkowskian vector p*)
Propagators=#^2&/@{
	l1,
	l1+p1,
	l1+p1+p2,
	l2-p1-p2,
	l2+p4,
	l2,
	l1+l2,
	l1+p4,
	l2+p1
}-{mm,mm,mm,mm,mm,mm,mm,0,0}


Kinematics=Join[#^2->0&/@{p1,p2,p4},
{
	p1 p2 -> s/2,
	p1 p4 -> t/2,
	p2 p4 -> (-s-t)/2
	
}
]






(* ::Subsection::Closed:: *)
(*3.2 Linear hidden relations*)


GenerateUF[Propagators,{l1,l2},Kinematics,x];
Gpol=%[[1]]+%[[2]];(*Lee-Pomeransky pol.*)


(*All sectors with hidden relations*)
sectors=Subsets[Range[Length[Propagators]]];
nzsectors=Select[sectors,ZeroSectorQ[Gpol,#,x]===False&];
Select[nzsectors,FindLinearHiddenRelations[Gpol,#,x]=!={}&]
%//Length


(*Selected representative sectors with hidden relations*)
FindLinearHiddenRelations[Gpol,#,x]&/@{
{1,2,4},
{2,3,4,5},
{1,2,6,7},
{1,6,8,9}
}


(* ::Section::Closed:: *)
(*4. The two-loop bubble-triangle example with massive external lines *)


(* ::Subsection:: *)
(*4.1 Define propagators*)


mp={p0,0,0};(*p0=Sqrt[s]*)
ml1={x1,y1,z1};
ml2={x2,y2,z2};

P1=SP[ml1];
P2=SP[ml1+mp]-m^2;
P3=SP[ml2]-s;
P4=SP[ml1+ml2]-s;
P5=SP[ml2+p];

{D1,D2,D3,D4}={P1,P2,P3,P4}-I{eta1,eta2,eta3,eta4};
{bD1,bD3}={P1,P3}+I{eta1,eta3};


(* ::Subsection:: *)
(*4.2 IBP example without mirroring*)


ibp1234=ibp12=(D[1/(D1 D2 D3 D4),#]&/@{x2,y2,z2}).{x1,y1,z1};(*notice z1 and z2 are (d-2)-dim vectors. Though, we can still code like this*)
ibp1234Expression=(
	1/(D1 D2 D4^2)-1/(D1 D2 D3^2)-1/(D2 D3 D4^2)+1/(D2 D3^2 D4)+
	I(eta3-eta4-eta1) 1/(D1 D2 D3 D4^2)+I(eta3-eta4+eta1) 1/(D1 D2 D3^2 D4)
);
ibp1234-ibp1234Expression/.p0->Sqrt[p1^2+pz^2]//Together//Factor


(* ::Subsection:: *)
(*4.3 Direct integration of I_{1,1,2,0}*)


(*slow, needs a few seconds*)
integrand=DiracDelta[P1]/D2/.(y1^2->l1^2-z1^2)
intOverL10=2 Pi I (1/(I Pi^(d/2)))Integrate[integrand,{x1,-Infinity,Infinity},Assumptions->{m>0,p0^2!=m^2,Im[p0]==0,p0!=0,eta2>0,l1>0}](*l1 stands for |l_1|*)


intOverL10Refined=(2 \[Pi]^(1-d/2))/l1 (s-m^2-I eta2)/((s-m^2-I eta2)^2-4 s l1^2);
intOverL10Refined-intOverL10/.p0->Sqrt[s]//Factor


(*slow, needs a few seconds*)
intOverVecL1=Integrate[intOverL10Refined*l1*l1^(d-3)*Omega[d-1],{l1,0,Infinity},Assumptions->{m>0,s!=m^2,s>0,eta2>0,d>2,d<4}]


I1120=intOverVecL1*(-2s^((d-4)/2))Gamma[2-d/2]//FullSimplify
