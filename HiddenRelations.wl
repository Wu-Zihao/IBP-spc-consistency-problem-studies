(* ::Package:: *)

Protect[X]
Protect[P]
GenerateUF[propagators_,loops_,kineticConditions_,head_]:=Module[{xs,U,F,A,b,c,coefficients},
	xs=Table[head[i],{i,Length[propagators]}];
	coefficients=CoefficientArrays[xs.propagators,loops];
	If[Length[coefficients]!=3,Print["Err: x.D is not quadratic."];Return[$Failed]];
	{c,b,A}=coefficients;
	A=Normal[A];
	A=Expand[(A+Transpose[A])/2];
	b=Normal[b/2];
	c=Normal[c];
	U=(Det[A]//Expand)/.kineticConditions;
	F=((-c U+Factor[U (Inverse[A].b).b])//Expand)/.kineticConditions;
	Return[{U,F,xs}//Expand]
]
GenerateUF[propagators_,loops_,kineticConditions_]:=GenerateUF[propagators,loops,kineticConditions,X]


FindLinearHiddenRelations[Gpol_,sector_,head_,headp_]:=Module[{xs,dG,dGCrs,termIndices,M,ns,Gs,xsall,ps},
	xsall=Select[Variables[Gpol],Head[#]===head&];
	Gs=Gpol/.(#->0&/@Complement[xsall,head/@sector]);
	xs=Select[Variables[Gs],Head[#]===head&];
	ps=xs/.head->headp;
	If[xs==={},Return[{}]];
	dG=D[Gs,#]&/@xs;
	dGCrs=CoefficientRules[#,xs]&/@dG;
	termIndices=Flatten[dGCrs[[All,All,1]],1]//DeleteDuplicates;
	M=Table[
		If[
			MemberQ[
				dGCrs[[i]][[All,1]],
				termIndices[[j]]
			]
		,
			termIndices[[j]]/.dGCrs[[i]]
		,
			0
		],
		{i,Length[xs]},
		{j,Length[termIndices]}
	];
	ns=NullSpace[Transpose[M]];
	#.ps&/@ns
			
]

FindLinearHiddenRelations[Gpol_,sector_]:=FindLinearHiddenRelations[Gpol,sector,X,P]


ZeroSectorQ[Gpol_,sector_,head_]:=Module[{xsall,Gs,xs,scaling,linearEquation,coefficentlist,scalingResult,k,eqns},
	
	xsall=Select[Variables[Gpol],Head[#]===head&];
	
	Gs=Gpol/.(#->0&/@Complement[xsall,head/@sector]);
	
	xs=Select[Variables[Gs],Head[#]===head&];
	
	scaling=Table[k[i],{i,Length[xs]}];
	
	linearEquation=(Sum[scaling[[i]] xs[[i]]D[Gs,xs[[i]]],{i,Length[xs]}])-Gs;
	
	coefficentlist=CoefficientRules[linearEquation,xs];
	eqns=#[[2]]&/@coefficentlist;
	scalingResult=GroebnerBasis[eqns,scaling,MonomialOrder->Lexicographic,CoefficientDomain->RationalFunctions];

	Return[scalingResult=!={1}];
	
]
ZeroSectorQ[Gpol_,sector_]:=ZeroSectorQ[Gpol,sector,X]
