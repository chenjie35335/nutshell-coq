From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutProof Require Import UpdatedNutCoreModel X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutUpdated Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutUpdated Require Import CheckerRows.
Module CSRPortValueWriteCones.

Fixpoint equations choices phase te s (ss:seq LoCircuit.LoCircuit.stmt) : Prop :=
 match ss with
 | [::] => True
 | h :: t => CSRZero.CSRZero.equation choices phase [::] te s h /\ equations choices phase te s t
 end.
Fixpoint widths (te:TE.env) (ws:seq (VarOrder.T * nat)) : Prop :=
 match ws with
 | [::] => True
 | (v,w) :: t => TE.vtyp v te = Fuint w /\ widths te t
 end.

Definition stval_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22479;
 lo_module_0_stmt_22806;
 lo_module_0_stmt_23452;
 lo_module_0_stmt_93829;
 lo_module_0_stmt_94456;
 lo_module_0_stmt_92978;
 lo_module_0_stmt_93299;
 lo_module_0_stmt_92642;
 lo_module_0_stmt_74839;
 lo_module_0_stmt_74845;
 lo_module_0_stmt_74851;
 lo_module_0_stmt_63871;
 lo_module_0_stmt_63874;
 lo_module_0_stmt_74855;
 lo_module_0_stmt_74856;
 lo_module_0_stmt_74857;
 lo_module_0_stmt_74858;
 lo_module_0_stmt_74859;
 lo_module_0_stmt_74860;
 lo_module_0_stmt_74866;
 lo_module_0_stmt_74872;
 lo_module_0_stmt_74878;
 lo_module_0_stmt_74882;
 lo_module_0_stmt_74883;
 lo_module_0_stmt_74884;
 lo_module_0_stmt_74885;
 lo_module_0_stmt_74886;
 lo_module_0_stmt_74887;
 lo_module_0_stmt_74894;
 lo_module_0_stmt_74901;
 lo_module_0_stmt_74908;
 lo_module_0_stmt_74915;
 lo_module_0_stmt_74922;
 lo_module_0_stmt_74830;
 lo_module_0_stmt_91274;
 lo_module_0_stmt_54787;
 lo_module_0_stmt_74831;
 lo_module_0_stmt_74923;
 lo_module_0_stmt_74924;
 lo_module_0_stmt_74925;
 lo_module_0_stmt_74926;
 lo_module_0_stmt_74927;
 lo_module_0_stmt_74928;
 lo_module_0_stmt_74929;
 lo_module_0_stmt_74930;
 lo_module_0_stmt_74931;
 lo_module_0_stmt_74932;
 lo_module_0_stmt_74933;
 lo_module_0_stmt_74934;
 lo_module_0_stmt_74935;
 lo_module_0_stmt_74936;
 lo_module_0_stmt_74937;
 lo_module_0_stmt_74938;
 lo_module_0_stmt_74939;
 lo_module_0_stmt_74940;
 lo_module_0_stmt_74941;
 lo_module_0_stmt_74942;
 lo_module_0_stmt_74943;
 lo_module_0_stmt_74944;
 lo_module_0_stmt_74945;
 lo_module_0_stmt_74946;
 lo_module_0_stmt_74947;
 lo_module_0_stmt_74948;
 lo_module_0_stmt_74949;
 lo_module_0_stmt_74950;
 lo_module_0_stmt_74951;
 lo_module_0_stmt_74952;
 lo_module_0_stmt_74953;
 lo_module_0_stmt_74954;
 lo_module_0_stmt_74955;
 lo_module_0_stmt_88774;
 lo_module_0_stmt_90725;
 lo_module_0_stmt_91977;
 lo_module_0_stmt_90103;
 lo_module_0_stmt_90104;
 lo_module_0_stmt_90105;
 lo_module_0_stmt_92331;
 lo_module_0_stmt_89372;
 lo_module_0_stmt_20118;
 lo_module_0_stmt_20119;
 lo_module_0_stmt_20434;
 lo_module_0_stmt_20437;
 lo_module_0_stmt_20455;
 lo_module_0_stmt_21388;
 lo_module_0_stmt_21405;
 lo_module_0_stmt_21485].
Definition stval_widths : seq (VarOrder.T * nat) := [::
 ((9673%num), 64);
 ((9074%num), 64);
 ((7708%num), 64);
 ((8621%num), 64);
 ((76115%num), 64);
 ((10502%num), 64);
 ((12157%num), 64);
 ((31073%num), 32);
 ((31076%num), 32);
 ((31079%num), 32);
 ((13837%num), 64);
 ((13840%num), 64);
 ((31047%num), 32);
 ((31050%num), 32);
 ((31053%num), 32);
 ((30994%num), 64);
 ((31000%num), 64);
 ((31005%num), 64);
 ((31011%num), 64);
 ((31017%num), 64);
 ((31100%num), 64);
 ((11072%num), 64);
 ((10163%num), 64);
 ((79112%num), 64);
 ((78837%num), 64)].
Definition mtval_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22067;
 lo_module_0_stmt_22593;
 lo_module_0_stmt_23239;
 lo_module_0_stmt_93616;
 lo_module_0_stmt_94243;
 lo_module_0_stmt_92765;
 lo_module_0_stmt_93086;
 lo_module_0_stmt_92429;
 lo_module_0_stmt_63805;
 lo_module_0_stmt_63812;
 lo_module_0_stmt_63819;
 lo_module_0_stmt_63826;
 lo_module_0_stmt_63833;
 lo_module_0_stmt_63795;
 lo_module_0_stmt_91061;
 lo_module_0_stmt_37881;
 lo_module_0_stmt_32637;
 lo_module_0_stmt_37882;
 lo_module_0_stmt_37921;
 lo_module_0_stmt_32619;
 lo_module_0_stmt_38030;
 lo_module_0_stmt_38074;
 lo_module_0_stmt_32598;
 lo_module_0_stmt_38080;
 lo_module_0_stmt_38084;
 lo_module_0_stmt_38096;
 lo_module_0_stmt_32577;
 lo_module_0_stmt_38102;
 lo_module_0_stmt_38106;
 lo_module_0_stmt_38116;
 lo_module_0_stmt_32556;
 lo_module_0_stmt_38122;
 lo_module_0_stmt_38126;
 lo_module_0_stmt_38136;
 lo_module_0_stmt_32533;
 lo_module_0_stmt_38142;
 lo_module_0_stmt_38146;
 lo_module_0_stmt_38156;
 lo_module_0_stmt_32510;
 lo_module_0_stmt_38162;
 lo_module_0_stmt_38166;
 lo_module_0_stmt_38176;
 lo_module_0_stmt_32489;
 lo_module_0_stmt_38182;
 lo_module_0_stmt_38186;
 lo_module_0_stmt_38196;
 lo_module_0_stmt_63796;
 lo_module_0_stmt_63834;
 lo_module_0_stmt_63835;
 lo_module_0_stmt_63836;
 lo_module_0_stmt_63837;
 lo_module_0_stmt_63838;
 lo_module_0_stmt_63839;
 lo_module_0_stmt_63840;
 lo_module_0_stmt_63841;
 lo_module_0_stmt_63842;
 lo_module_0_stmt_63843;
 lo_module_0_stmt_63844;
 lo_module_0_stmt_63845;
 lo_module_0_stmt_63846;
 lo_module_0_stmt_63847;
 lo_module_0_stmt_63848;
 lo_module_0_stmt_63849;
 lo_module_0_stmt_63850;
 lo_module_0_stmt_63851;
 lo_module_0_stmt_63852;
 lo_module_0_stmt_63853;
 lo_module_0_stmt_63854;
 lo_module_0_stmt_63855;
 lo_module_0_stmt_63856;
 lo_module_0_stmt_63857;
 lo_module_0_stmt_63858;
 lo_module_0_stmt_63859;
 lo_module_0_stmt_63860;
 lo_module_0_stmt_63867;
 lo_module_0_stmt_63871;
 lo_module_0_stmt_63874;
 lo_module_0_stmt_63875;
 lo_module_0_stmt_63876;
 lo_module_0_stmt_63877;
 lo_module_0_stmt_63878;
 lo_module_0_stmt_63879;
 lo_module_0_stmt_63886;
 lo_module_0_stmt_63890;
 lo_module_0_stmt_63891;
 lo_module_0_stmt_63892;
 lo_module_0_stmt_63893;
 lo_module_0_stmt_63894;
 lo_module_0_stmt_63895;
 lo_module_0_stmt_63896;
 lo_module_0_stmt_63897;
 lo_module_0_stmt_63898;
 lo_module_0_stmt_63899;
 lo_module_0_stmt_63900;
 lo_module_0_stmt_88561;
 lo_module_0_stmt_90512;
 lo_module_0_stmt_91949;
 lo_module_0_stmt_89464;
 lo_module_0_stmt_89465;
 lo_module_0_stmt_89466;
 lo_module_0_stmt_92118;
 lo_module_0_stmt_89159;
 lo_module_0_stmt_20464;
 lo_module_0_stmt_20434;
 lo_module_0_stmt_20232;
 lo_module_0_stmt_20233;
 lo_module_0_stmt_20436;
 lo_module_0_stmt_20454;
 lo_module_0_stmt_20481;
 lo_module_0_stmt_21393;
 lo_module_0_stmt_21416;
 lo_module_0_stmt_21488].
Definition mtval_widths : seq (VarOrder.T * nat) := [::
 ((9886%num), 64);
 ((9500%num), 64);
 ((8134%num), 64);
 ((8834%num), 64);
 ((76328%num), 64);
 ((10523%num), 64);
 ((12569%num), 64);
 ((41170%num), 64);
 ((41176%num), 64);
 ((41181%num), 64);
 ((41187%num), 64);
 ((41193%num), 64);
 ((41225%num), 64);
 ((11498%num), 64);
 ((65266%num), 64);
 ((65117%num), 64);
 ((65033%num), 64);
 ((65009%num), 64);
 ((64983%num), 64);
 ((64957%num), 64);
 ((64931%num), 64);
 ((64905%num), 64);
 ((41148%num), 32);
 ((13837%num), 64);
 ((13840%num), 64);
 ((41134%num), 32);
 ((10376%num), 64);
 ((78800%num), 64);
 ((78837%num), 64);
 ((79022%num), 64)].
End CSRPortValueWriteCones.

Module CSRPortValueWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (7708%num); (8134%num); (8621%num); (8834%num); (9074%num); (9500%num); (9673%num); (9886%num);
 (10163%num); (10376%num); (10502%num); (10523%num); (11071%num); (11072%num); (11497%num); (11498%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11602%num); (12157%num); (12569%num); (75974%num); (76027%num); (76115%num); (76328%num); (76537%num);
 (76539%num); (76541%num); (76543%num); (76545%num); (76547%num); (76549%num); (76551%num); (76553%num);
 (76555%num); (76557%num); (76558%num); (76559%num); (76561%num); (76563%num); (76565%num); (76567%num);
 (76568%num); (76569%num); (76571%num); (76573%num); (76577%num); (76579%num); (76581%num); (76583%num);
 (76585%num); (76587%num); (76589%num); (76591%num); (76593%num); (76595%num); (76597%num); (76640%num);
 (76642%num); (76644%num)].
Definition regs : seq VarOrder.T := [::
 (76557%num); (76558%num); (76567%num); (76568%num); (11071%num); (11497%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74837; lo_module_0_stmt_74838; lo_module_0_stmt_74839; lo_module_0_stmt_74843; lo_module_0_stmt_74844; lo_module_0_stmt_74845; lo_module_0_stmt_74849; lo_module_0_stmt_74850;
 lo_module_0_stmt_74851; lo_module_0_stmt_51952; lo_module_0_stmt_51955; lo_module_0_stmt_51954; lo_module_0_stmt_51956; lo_module_0_stmt_51958; lo_module_0_stmt_51960; lo_module_0_stmt_51962;
 lo_module_0_stmt_51963; lo_module_0_stmt_51964; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414;
 lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422;
 lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430;
 lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438;
 lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_30366; lo_module_0_stmt_30367; lo_module_0_stmt_30368; lo_module_0_stmt_30369; lo_module_0_stmt_30370; lo_module_0_stmt_30371;
 lo_module_0_stmt_30372; lo_module_0_stmt_30373; lo_module_0_stmt_30374; lo_module_0_stmt_30375; lo_module_0_stmt_30376; lo_module_0_stmt_30377; lo_module_0_stmt_30378; lo_module_0_stmt_30379;
 lo_module_0_stmt_30380; lo_module_0_stmt_30381; lo_module_0_stmt_30382; lo_module_0_stmt_30383; lo_module_0_stmt_30384; lo_module_0_stmt_30385; lo_module_0_stmt_30386; lo_module_0_stmt_30387;
 lo_module_0_stmt_30388; lo_module_0_stmt_30389; lo_module_0_stmt_30390; lo_module_0_stmt_30391; lo_module_0_stmt_30392; lo_module_0_stmt_30393; lo_module_0_stmt_30394; lo_module_0_stmt_30395;
 lo_module_0_stmt_30396; lo_module_0_stmt_30397; lo_module_0_stmt_30398; lo_module_0_stmt_26618; lo_module_0_stmt_26476; lo_module_0_stmt_26479; lo_module_0_stmt_26482; lo_module_0_stmt_26485;
 lo_module_0_stmt_26488; lo_module_0_stmt_26491; lo_module_0_stmt_26494; lo_module_0_stmt_26497; lo_module_0_stmt_26500; lo_module_0_stmt_26503; lo_module_0_stmt_26506; lo_module_0_stmt_26509;
 lo_module_0_stmt_26512; lo_module_0_stmt_26515; lo_module_0_stmt_26518; lo_module_0_stmt_26521; lo_module_0_stmt_26524; lo_module_0_stmt_26527; lo_module_0_stmt_26530; lo_module_0_stmt_26533;
 lo_module_0_stmt_26536; lo_module_0_stmt_26539; lo_module_0_stmt_26542; lo_module_0_stmt_26545; lo_module_0_stmt_26548; lo_module_0_stmt_26551; lo_module_0_stmt_26554; lo_module_0_stmt_26557;
 lo_module_0_stmt_26560; lo_module_0_stmt_26563; lo_module_0_stmt_26566; lo_module_0_stmt_26569; lo_module_0_stmt_26572; lo_module_0_stmt_26575; lo_module_0_stmt_26578; lo_module_0_stmt_26579;
 lo_module_0_stmt_26580; lo_module_0_stmt_26581; lo_module_0_stmt_26582; lo_module_0_stmt_26583; lo_module_0_stmt_26584; lo_module_0_stmt_26585; lo_module_0_stmt_26586; lo_module_0_stmt_26587;
 lo_module_0_stmt_26588; lo_module_0_stmt_26589; lo_module_0_stmt_26590; lo_module_0_stmt_26591; lo_module_0_stmt_26592; lo_module_0_stmt_26593; lo_module_0_stmt_26594; lo_module_0_stmt_26595;
 lo_module_0_stmt_26596; lo_module_0_stmt_26597; lo_module_0_stmt_26598; lo_module_0_stmt_26599; lo_module_0_stmt_26600; lo_module_0_stmt_26601; lo_module_0_stmt_26602; lo_module_0_stmt_26603;
 lo_module_0_stmt_26604; lo_module_0_stmt_26605; lo_module_0_stmt_26606; lo_module_0_stmt_26607; lo_module_0_stmt_26608; lo_module_0_stmt_26609; lo_module_0_stmt_26610; lo_module_0_stmt_26611;
 lo_module_0_stmt_26612; lo_module_0_stmt_26613; lo_module_0_stmt_26614; lo_module_0_stmt_26615; lo_module_0_stmt_26619; lo_module_0_stmt_26622; lo_module_0_stmt_26623; lo_module_0_stmt_26626;
 lo_module_0_stmt_26627; lo_module_0_stmt_26630; lo_module_0_stmt_26631; lo_module_0_stmt_26634; lo_module_0_stmt_26635; lo_module_0_stmt_26638; lo_module_0_stmt_26639; lo_module_0_stmt_26642;
 lo_module_0_stmt_26643; lo_module_0_stmt_26646; lo_module_0_stmt_26647; lo_module_0_stmt_26650; lo_module_0_stmt_26651; lo_module_0_stmt_26654; lo_module_0_stmt_26655; lo_module_0_stmt_26658;
 lo_module_0_stmt_26659; lo_module_0_stmt_26678; lo_module_0_stmt_26665; lo_module_0_stmt_26666; lo_module_0_stmt_26667; lo_module_0_stmt_26668; lo_module_0_stmt_26669; lo_module_0_stmt_26670;
 lo_module_0_stmt_26671; lo_module_0_stmt_26672; lo_module_0_stmt_26673; lo_module_0_stmt_26674; lo_module_0_stmt_26675; lo_module_0_stmt_26679; lo_module_0_stmt_26680; lo_module_0_stmt_26681;
 lo_module_0_stmt_26682; lo_module_0_stmt_26683; lo_module_0_stmt_26684; lo_module_0_stmt_26685; lo_module_0_stmt_26686; lo_module_0_stmt_26687; lo_module_0_stmt_26688; lo_module_0_stmt_26689;
 lo_module_0_stmt_26690; lo_module_0_stmt_26691; lo_module_0_stmt_26692; lo_module_0_stmt_26693; lo_module_0_stmt_26694; lo_module_0_stmt_26695; lo_module_0_stmt_26696; lo_module_0_stmt_26697;
 lo_module_0_stmt_26698; lo_module_0_stmt_26699; lo_module_0_stmt_26700; lo_module_0_stmt_26701; lo_module_0_stmt_26704; lo_module_0_stmt_26705; lo_module_0_stmt_26706; lo_module_0_stmt_26707;
 lo_module_0_stmt_26708; lo_module_0_stmt_26709; lo_module_0_stmt_26710; lo_module_0_stmt_26711; lo_module_0_stmt_26712; lo_module_0_stmt_26713; lo_module_0_stmt_26714; lo_module_0_stmt_26715;
 lo_module_0_stmt_26716; lo_module_0_stmt_26722; lo_module_0_stmt_26723; lo_module_0_stmt_26724; lo_module_0_stmt_26725; lo_module_0_stmt_26726; lo_module_0_stmt_26727; lo_module_0_stmt_26728;
 lo_module_0_stmt_26729; lo_module_0_stmt_26730; lo_module_0_stmt_26731; lo_module_0_stmt_26732; lo_module_0_stmt_26733; lo_module_0_stmt_26734; lo_module_0_stmt_26748; lo_module_0_stmt_26735;
 lo_module_0_stmt_26736; lo_module_0_stmt_26737; lo_module_0_stmt_26738; lo_module_0_stmt_26739; lo_module_0_stmt_26740; lo_module_0_stmt_26741; lo_module_0_stmt_26742; lo_module_0_stmt_26743;
 lo_module_0_stmt_26744; lo_module_0_stmt_26745; lo_module_0_stmt_26749; lo_module_0_stmt_26750; lo_module_0_stmt_26751; lo_module_0_stmt_26752; lo_module_0_stmt_26753; lo_module_0_stmt_26754;
 lo_module_0_stmt_26755; lo_module_0_stmt_26756; lo_module_0_stmt_26757; lo_module_0_stmt_26758; lo_module_0_stmt_26759; lo_module_0_stmt_26760; lo_module_0_stmt_26761; lo_module_0_stmt_26762;
 lo_module_0_stmt_26763; lo_module_0_stmt_26764; lo_module_0_stmt_26765; lo_module_0_stmt_26766; lo_module_0_stmt_26767; lo_module_0_stmt_26768; lo_module_0_stmt_26769; lo_module_0_stmt_26770;
 lo_module_0_stmt_26771; lo_module_0_stmt_26775; lo_module_0_stmt_26776; lo_module_0_stmt_26777; lo_module_0_stmt_26778; lo_module_0_stmt_26779; lo_module_0_stmt_26780; lo_module_0_stmt_26781;
 lo_module_0_stmt_26782; lo_module_0_stmt_26783; lo_module_0_stmt_26784; lo_module_0_stmt_26785; lo_module_0_stmt_26801; lo_module_0_stmt_26788; lo_module_0_stmt_26789; lo_module_0_stmt_26790;
 lo_module_0_stmt_26791; lo_module_0_stmt_26792; lo_module_0_stmt_26793; lo_module_0_stmt_26794; lo_module_0_stmt_26795; lo_module_0_stmt_26796; lo_module_0_stmt_26797; lo_module_0_stmt_26798;
 lo_module_0_stmt_26802; lo_module_0_stmt_26821; lo_module_0_stmt_26803; lo_module_0_stmt_26804; lo_module_0_stmt_26805; lo_module_0_stmt_26806; lo_module_0_stmt_26807; lo_module_0_stmt_26808;
 lo_module_0_stmt_26809; lo_module_0_stmt_26810; lo_module_0_stmt_26811; lo_module_0_stmt_26812; lo_module_0_stmt_26813; lo_module_0_stmt_26814; lo_module_0_stmt_26815; lo_module_0_stmt_26816;
 lo_module_0_stmt_26817; lo_module_0_stmt_26818; lo_module_0_stmt_26822; lo_module_0_stmt_26841; lo_module_0_stmt_26823; lo_module_0_stmt_26824; lo_module_0_stmt_26825; lo_module_0_stmt_26826;
 lo_module_0_stmt_26827; lo_module_0_stmt_26828; lo_module_0_stmt_26829; lo_module_0_stmt_26830; lo_module_0_stmt_26831; lo_module_0_stmt_26832; lo_module_0_stmt_26833; lo_module_0_stmt_26834;
 lo_module_0_stmt_26835; lo_module_0_stmt_26836; lo_module_0_stmt_26837; lo_module_0_stmt_26838; lo_module_0_stmt_26842; lo_module_0_stmt_26870; lo_module_0_stmt_26846; lo_module_0_stmt_26847;
 lo_module_0_stmt_26848; lo_module_0_stmt_26849; lo_module_0_stmt_26850; lo_module_0_stmt_26851; lo_module_0_stmt_26852; lo_module_0_stmt_26853; lo_module_0_stmt_26854; lo_module_0_stmt_26855;
 lo_module_0_stmt_26856; lo_module_0_stmt_26857; lo_module_0_stmt_26858; lo_module_0_stmt_26859; lo_module_0_stmt_26860; lo_module_0_stmt_26861; lo_module_0_stmt_26862; lo_module_0_stmt_26863;
 lo_module_0_stmt_26864; lo_module_0_stmt_26865; lo_module_0_stmt_26866; lo_module_0_stmt_26867; lo_module_0_stmt_26871; lo_module_0_stmt_26898; lo_module_0_stmt_26874; lo_module_0_stmt_26875;
 lo_module_0_stmt_26876; lo_module_0_stmt_26877; lo_module_0_stmt_26878; lo_module_0_stmt_26879; lo_module_0_stmt_26880; lo_module_0_stmt_26881; lo_module_0_stmt_26882; lo_module_0_stmt_26883;
 lo_module_0_stmt_26884; lo_module_0_stmt_26885; lo_module_0_stmt_26886; lo_module_0_stmt_26887; lo_module_0_stmt_26888; lo_module_0_stmt_26889; lo_module_0_stmt_26890; lo_module_0_stmt_26891;
 lo_module_0_stmt_26892; lo_module_0_stmt_26893; lo_module_0_stmt_26894; lo_module_0_stmt_26895; lo_module_0_stmt_26899; lo_module_0_stmt_26900; lo_module_0_stmt_26901; lo_module_0_stmt_26902;
 lo_module_0_stmt_26903; lo_module_0_stmt_26904; lo_module_0_stmt_26905; lo_module_0_stmt_26906; lo_module_0_stmt_26907; lo_module_0_stmt_26908; lo_module_0_stmt_26909; lo_module_0_stmt_26910;
 lo_module_0_stmt_26911; lo_module_0_stmt_26912; lo_module_0_stmt_26913; lo_module_0_stmt_26914; lo_module_0_stmt_26915; lo_module_0_stmt_26916; lo_module_0_stmt_26917; lo_module_0_stmt_26918;
 lo_module_0_stmt_26919; lo_module_0_stmt_26920; lo_module_0_stmt_26921; lo_module_0_stmt_26924; lo_module_0_stmt_26925; lo_module_0_stmt_26926; lo_module_0_stmt_26927; lo_module_0_stmt_26928;
 lo_module_0_stmt_26929; lo_module_0_stmt_26930; lo_module_0_stmt_26931; lo_module_0_stmt_26932; lo_module_0_stmt_26933; lo_module_0_stmt_26934; lo_module_0_stmt_26935; lo_module_0_stmt_26936;
 lo_module_0_stmt_26942; lo_module_0_stmt_26943; lo_module_0_stmt_26944; lo_module_0_stmt_26945; lo_module_0_stmt_26946; lo_module_0_stmt_26947; lo_module_0_stmt_26948; lo_module_0_stmt_26949;
 lo_module_0_stmt_26950; lo_module_0_stmt_26951; lo_module_0_stmt_26952; lo_module_0_stmt_26953; lo_module_0_stmt_26954; lo_module_0_stmt_26957; lo_module_0_stmt_26958; lo_module_0_stmt_26961;
 lo_module_0_stmt_26962; lo_module_0_stmt_26965; lo_module_0_stmt_26966; lo_module_0_stmt_26969; lo_module_0_stmt_26970; lo_module_0_stmt_27018; lo_module_0_stmt_26973; lo_module_0_stmt_26976;
 lo_module_0_stmt_26979; lo_module_0_stmt_26982; lo_module_0_stmt_26983; lo_module_0_stmt_26984; lo_module_0_stmt_26985; lo_module_0_stmt_26986; lo_module_0_stmt_26987; lo_module_0_stmt_26988;
 lo_module_0_stmt_26993; lo_module_0_stmt_26998; lo_module_0_stmt_27003; lo_module_0_stmt_27008; lo_module_0_stmt_27009; lo_module_0_stmt_27010; lo_module_0_stmt_27011; lo_module_0_stmt_27012;
 lo_module_0_stmt_27013; lo_module_0_stmt_27014; lo_module_0_stmt_27015; lo_module_0_stmt_27019; lo_module_0_stmt_27022; lo_module_0_stmt_27023; lo_module_0_stmt_27026; lo_module_0_stmt_27027;
 lo_module_0_stmt_27030; lo_module_0_stmt_27031; lo_module_0_stmt_27034; lo_module_0_stmt_27035; lo_module_0_stmt_27038; lo_module_0_stmt_27039; lo_module_0_stmt_27042; lo_module_0_stmt_27043;
 lo_module_0_stmt_27046; lo_module_0_stmt_27047; lo_module_0_stmt_27050; lo_module_0_stmt_27051; lo_module_0_stmt_27054; lo_module_0_stmt_27055; lo_module_0_stmt_27058; lo_module_0_stmt_27059;
 lo_module_0_stmt_27062; lo_module_0_stmt_27063; lo_module_0_stmt_27066; lo_module_0_stmt_27067; lo_module_0_stmt_27070; lo_module_0_stmt_27071; lo_module_0_stmt_27074; lo_module_0_stmt_27075;
 lo_module_0_stmt_27079; lo_module_0_stmt_27076; lo_module_0_stmt_27080; lo_module_0_stmt_27084; lo_module_0_stmt_27081; lo_module_0_stmt_27085; lo_module_0_stmt_27089; lo_module_0_stmt_27086;
 lo_module_0_stmt_27090; lo_module_0_stmt_27093; lo_module_0_stmt_27094; lo_module_0_stmt_27097; lo_module_0_stmt_27098; lo_module_0_stmt_27101; lo_module_0_stmt_27102; lo_module_0_stmt_27105;
 lo_module_0_stmt_27106; lo_module_0_stmt_27109; lo_module_0_stmt_27110; lo_module_0_stmt_27227; lo_module_0_stmt_27113; lo_module_0_stmt_27116; lo_module_0_stmt_27119; lo_module_0_stmt_27122;
 lo_module_0_stmt_27125; lo_module_0_stmt_27128; lo_module_0_stmt_27129; lo_module_0_stmt_27130; lo_module_0_stmt_27131; lo_module_0_stmt_27132; lo_module_0_stmt_27133; lo_module_0_stmt_27134;
 lo_module_0_stmt_27135; lo_module_0_stmt_27136; lo_module_0_stmt_27143; lo_module_0_stmt_27150; lo_module_0_stmt_27157; lo_module_0_stmt_27164; lo_module_0_stmt_27171; lo_module_0_stmt_27178;
 lo_module_0_stmt_27183; lo_module_0_stmt_27184; lo_module_0_stmt_27185; lo_module_0_stmt_27186; lo_module_0_stmt_27187; lo_module_0_stmt_27188; lo_module_0_stmt_27189; lo_module_0_stmt_27190;
 lo_module_0_stmt_27191; lo_module_0_stmt_27192; lo_module_0_stmt_27193; lo_module_0_stmt_27194; lo_module_0_stmt_27195; lo_module_0_stmt_27196; lo_module_0_stmt_27197; lo_module_0_stmt_27198;
 lo_module_0_stmt_27199; lo_module_0_stmt_27200; lo_module_0_stmt_27201; lo_module_0_stmt_27202; lo_module_0_stmt_27203; lo_module_0_stmt_27204; lo_module_0_stmt_27205; lo_module_0_stmt_27206;
 lo_module_0_stmt_27207; lo_module_0_stmt_27208; lo_module_0_stmt_27209; lo_module_0_stmt_27210; lo_module_0_stmt_27211; lo_module_0_stmt_27212; lo_module_0_stmt_27213; lo_module_0_stmt_27214;
 lo_module_0_stmt_27215; lo_module_0_stmt_27216; lo_module_0_stmt_27217; lo_module_0_stmt_27218; lo_module_0_stmt_27219; lo_module_0_stmt_27220; lo_module_0_stmt_27221; lo_module_0_stmt_27222;
 lo_module_0_stmt_27223; lo_module_0_stmt_27224; lo_module_0_stmt_27228; lo_module_0_stmt_27235; lo_module_0_stmt_27229; lo_module_0_stmt_27230; lo_module_0_stmt_27231; lo_module_0_stmt_27232;
 lo_module_0_stmt_27236; lo_module_0_stmt_27243; lo_module_0_stmt_27237; lo_module_0_stmt_27238; lo_module_0_stmt_27239; lo_module_0_stmt_27240; lo_module_0_stmt_27244; lo_module_0_stmt_27251;
 lo_module_0_stmt_27245; lo_module_0_stmt_27246; lo_module_0_stmt_27247; lo_module_0_stmt_27248; lo_module_0_stmt_27252; lo_module_0_stmt_27259; lo_module_0_stmt_27253; lo_module_0_stmt_27254;
 lo_module_0_stmt_27255; lo_module_0_stmt_27256; lo_module_0_stmt_27260; lo_module_0_stmt_27267; lo_module_0_stmt_27261; lo_module_0_stmt_27262; lo_module_0_stmt_27263; lo_module_0_stmt_27264;
 lo_module_0_stmt_27268; lo_module_0_stmt_27271; lo_module_0_stmt_27272; lo_module_0_stmt_27292; lo_module_0_stmt_27273; lo_module_0_stmt_27274; lo_module_0_stmt_27275; lo_module_0_stmt_27276;
 lo_module_0_stmt_27278; lo_module_0_stmt_27279; lo_module_0_stmt_27280; lo_module_0_stmt_27281; lo_module_0_stmt_27282; lo_module_0_stmt_27283; lo_module_0_stmt_27284; lo_module_0_stmt_27285;
 lo_module_0_stmt_27286; lo_module_0_stmt_27287; lo_module_0_stmt_27288; lo_module_0_stmt_27289; lo_module_0_stmt_27293; lo_module_0_stmt_27307; lo_module_0_stmt_27296; lo_module_0_stmt_27299;
 lo_module_0_stmt_27300; lo_module_0_stmt_27301; lo_module_0_stmt_27302; lo_module_0_stmt_27303; lo_module_0_stmt_27304; lo_module_0_stmt_27308; lo_module_0_stmt_27312; lo_module_0_stmt_27309;
 lo_module_0_stmt_27313; lo_module_0_stmt_27314; lo_module_0_stmt_27315; lo_module_0_stmt_27316; lo_module_0_stmt_27317; lo_module_0_stmt_27318; lo_module_0_stmt_27319; lo_module_0_stmt_27320;
 lo_module_0_stmt_27321; lo_module_0_stmt_27322; lo_module_0_stmt_27323; lo_module_0_stmt_27324; lo_module_0_stmt_27325; lo_module_0_stmt_27326; lo_module_0_stmt_27327; lo_module_0_stmt_27328;
 lo_module_0_stmt_27329; lo_module_0_stmt_27330; lo_module_0_stmt_27331; lo_module_0_stmt_27332; lo_module_0_stmt_27333; lo_module_0_stmt_27334; lo_module_0_stmt_27335; lo_module_0_stmt_27336;
 lo_module_0_stmt_27337; lo_module_0_stmt_27338; lo_module_0_stmt_27339; lo_module_0_stmt_27340; lo_module_0_stmt_27341; lo_module_0_stmt_27342; lo_module_0_stmt_27343; lo_module_0_stmt_27344;
 lo_module_0_stmt_27345; lo_module_0_stmt_27346; lo_module_0_stmt_27347; lo_module_0_stmt_27348; lo_module_0_stmt_27349; lo_module_0_stmt_27350; lo_module_0_stmt_27351; lo_module_0_stmt_27352;
 lo_module_0_stmt_27353; lo_module_0_stmt_27354; lo_module_0_stmt_27355; lo_module_0_stmt_27356; lo_module_0_stmt_27357; lo_module_0_stmt_27358; lo_module_0_stmt_27359; lo_module_0_stmt_27360;
 lo_module_0_stmt_27361; lo_module_0_stmt_27362; lo_module_0_stmt_27363; lo_module_0_stmt_27364; lo_module_0_stmt_27365; lo_module_0_stmt_27366; lo_module_0_stmt_27367; lo_module_0_stmt_27368;
 lo_module_0_stmt_27369; lo_module_0_stmt_27370; lo_module_0_stmt_27371; lo_module_0_stmt_27372; lo_module_0_stmt_27373; lo_module_0_stmt_27374; lo_module_0_stmt_27375; lo_module_0_stmt_27376;
 lo_module_0_stmt_27377; lo_module_0_stmt_27378; lo_module_0_stmt_27379; lo_module_0_stmt_27380; lo_module_0_stmt_27381; lo_module_0_stmt_30399; lo_module_0_stmt_30400; lo_module_0_stmt_51966;
 lo_module_0_stmt_51968; lo_module_0_stmt_51970; lo_module_0_stmt_51971; lo_module_0_stmt_51972; lo_module_0_stmt_51973; lo_module_0_stmt_51978; lo_module_0_stmt_51983; lo_module_0_stmt_51997;
 lo_module_0_stmt_52002; lo_module_0_stmt_52003; lo_module_0_stmt_52019; lo_module_0_stmt_52089; lo_module_0_stmt_51099; lo_module_0_stmt_51102; lo_module_0_stmt_51101; lo_module_0_stmt_51103;
 lo_module_0_stmt_51105; lo_module_0_stmt_51107; lo_module_0_stmt_51109; lo_module_0_stmt_51110; lo_module_0_stmt_51111; lo_module_0_stmt_30623; lo_module_0_stmt_30624; lo_module_0_stmt_51113;
 lo_module_0_stmt_51115; lo_module_0_stmt_51117; lo_module_0_stmt_51118; lo_module_0_stmt_51119; lo_module_0_stmt_51120; lo_module_0_stmt_51125; lo_module_0_stmt_51130; lo_module_0_stmt_51144;
 lo_module_0_stmt_51149; lo_module_0_stmt_51150; lo_module_0_stmt_51166; lo_module_0_stmt_51203; lo_module_0_stmt_47963; lo_module_0_stmt_47966; lo_module_0_stmt_47965; lo_module_0_stmt_47967;
 lo_module_0_stmt_47969; lo_module_0_stmt_47971; lo_module_0_stmt_47973; lo_module_0_stmt_47974; lo_module_0_stmt_47975; lo_module_0_stmt_30848; lo_module_0_stmt_30849; lo_module_0_stmt_30850;
 lo_module_0_stmt_30851; lo_module_0_stmt_30852; lo_module_0_stmt_30853; lo_module_0_stmt_30854; lo_module_0_stmt_30855; lo_module_0_stmt_30856; lo_module_0_stmt_30857; lo_module_0_stmt_30858;
 lo_module_0_stmt_30859; lo_module_0_stmt_30860; lo_module_0_stmt_30861; lo_module_0_stmt_30862; lo_module_0_stmt_30863; lo_module_0_stmt_30864; lo_module_0_stmt_30865; lo_module_0_stmt_30866;
 lo_module_0_stmt_30867; lo_module_0_stmt_30868; lo_module_0_stmt_30869; lo_module_0_stmt_30870; lo_module_0_stmt_30871; lo_module_0_stmt_30872; lo_module_0_stmt_30873; lo_module_0_stmt_30874;
 lo_module_0_stmt_30875; lo_module_0_stmt_30876; lo_module_0_stmt_30877; lo_module_0_stmt_30878; lo_module_0_stmt_30879; lo_module_0_stmt_30880; lo_module_0_stmt_30881; lo_module_0_stmt_30882;
 lo_module_0_stmt_47977; lo_module_0_stmt_47979; lo_module_0_stmt_47981; lo_module_0_stmt_47982; lo_module_0_stmt_47983; lo_module_0_stmt_47984; lo_module_0_stmt_47989; lo_module_0_stmt_47994;
 lo_module_0_stmt_48008; lo_module_0_stmt_48013; lo_module_0_stmt_48014; lo_module_0_stmt_48030; lo_module_0_stmt_48100; lo_module_0_stmt_47048; lo_module_0_stmt_47051; lo_module_0_stmt_47050;
 lo_module_0_stmt_47052; lo_module_0_stmt_47054; lo_module_0_stmt_47056; lo_module_0_stmt_47058; lo_module_0_stmt_47059; lo_module_0_stmt_47060; lo_module_0_stmt_31105; lo_module_0_stmt_31106;
 lo_module_0_stmt_47062; lo_module_0_stmt_47064; lo_module_0_stmt_47066; lo_module_0_stmt_47067; lo_module_0_stmt_47068; lo_module_0_stmt_47069; lo_module_0_stmt_47074; lo_module_0_stmt_47079;
 lo_module_0_stmt_47093; lo_module_0_stmt_47098; lo_module_0_stmt_47099; lo_module_0_stmt_47115; lo_module_0_stmt_47152; lo_module_0_stmt_45123; lo_module_0_stmt_45126; lo_module_0_stmt_45125;
 lo_module_0_stmt_45127; lo_module_0_stmt_45129; lo_module_0_stmt_45131; lo_module_0_stmt_45133; lo_module_0_stmt_45134; lo_module_0_stmt_45135; lo_module_0_stmt_28721; lo_module_0_stmt_28722;
 lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730;
 lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738;
 lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746;
 lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_31329; lo_module_0_stmt_31330;
 lo_module_0_stmt_31331; lo_module_0_stmt_45137; lo_module_0_stmt_45139; lo_module_0_stmt_45141; lo_module_0_stmt_45142; lo_module_0_stmt_45143; lo_module_0_stmt_45144; lo_module_0_stmt_45149;
 lo_module_0_stmt_45154; lo_module_0_stmt_45168; lo_module_0_stmt_45173; lo_module_0_stmt_45174; lo_module_0_stmt_45190; lo_module_0_stmt_45226; lo_module_0_stmt_41630; lo_module_0_stmt_41633;
 lo_module_0_stmt_41632; lo_module_0_stmt_41634; lo_module_0_stmt_41636; lo_module_0_stmt_41638; lo_module_0_stmt_41640; lo_module_0_stmt_41641; lo_module_0_stmt_41642; lo_module_0_stmt_31554;
 lo_module_0_stmt_31555; lo_module_0_stmt_31556; lo_module_0_stmt_41644; lo_module_0_stmt_41646; lo_module_0_stmt_41648; lo_module_0_stmt_41649; lo_module_0_stmt_41650; lo_module_0_stmt_41651;
 lo_module_0_stmt_41656; lo_module_0_stmt_41661; lo_module_0_stmt_41675; lo_module_0_stmt_41680; lo_module_0_stmt_41681; lo_module_0_stmt_41697; lo_module_0_stmt_41733; lo_module_0_stmt_41277;
 lo_module_0_stmt_41280; lo_module_0_stmt_41279; lo_module_0_stmt_41281; lo_module_0_stmt_41283; lo_module_0_stmt_41285; lo_module_0_stmt_41287; lo_module_0_stmt_41288; lo_module_0_stmt_41289;
 lo_module_0_stmt_31779; lo_module_0_stmt_31780; lo_module_0_stmt_31781; lo_module_0_stmt_41291; lo_module_0_stmt_41293; lo_module_0_stmt_41295; lo_module_0_stmt_41296; lo_module_0_stmt_41297;
 lo_module_0_stmt_41298; lo_module_0_stmt_41303; lo_module_0_stmt_41308; lo_module_0_stmt_41322; lo_module_0_stmt_41327; lo_module_0_stmt_41328; lo_module_0_stmt_41344; lo_module_0_stmt_41380;
 lo_module_0_stmt_40920; lo_module_0_stmt_40923; lo_module_0_stmt_40922; lo_module_0_stmt_40924; lo_module_0_stmt_40926; lo_module_0_stmt_40928; lo_module_0_stmt_40930; lo_module_0_stmt_40931;
 lo_module_0_stmt_40932; lo_module_0_stmt_32004; lo_module_0_stmt_32005; lo_module_0_stmt_32006; lo_module_0_stmt_40934; lo_module_0_stmt_40936; lo_module_0_stmt_40938; lo_module_0_stmt_40939;
 lo_module_0_stmt_40940; lo_module_0_stmt_40941; lo_module_0_stmt_40946; lo_module_0_stmt_40951; lo_module_0_stmt_40965; lo_module_0_stmt_40970; lo_module_0_stmt_40971; lo_module_0_stmt_40987;
 lo_module_0_stmt_41024; lo_module_0_stmt_41025; lo_module_0_stmt_41026; lo_module_0_stmt_41381; lo_module_0_stmt_41734; lo_module_0_stmt_45227; lo_module_0_stmt_47153; lo_module_0_stmt_48101;
 lo_module_0_stmt_51204; lo_module_0_stmt_52090; lo_module_0_stmt_63870; lo_module_0_stmt_63871; lo_module_0_stmt_51455; lo_module_0_stmt_51458; lo_module_0_stmt_51457; lo_module_0_stmt_51459;
 lo_module_0_stmt_51461; lo_module_0_stmt_51463; lo_module_0_stmt_51465; lo_module_0_stmt_51466; lo_module_0_stmt_51467; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443;
 lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_26446; lo_module_0_stmt_26447; lo_module_0_stmt_26448; lo_module_0_stmt_26449; lo_module_0_stmt_26450; lo_module_0_stmt_26451;
 lo_module_0_stmt_26452; lo_module_0_stmt_26453; lo_module_0_stmt_26454; lo_module_0_stmt_26455; lo_module_0_stmt_26456; lo_module_0_stmt_26457; lo_module_0_stmt_26458; lo_module_0_stmt_26459;
 lo_module_0_stmt_26460; lo_module_0_stmt_26461; lo_module_0_stmt_26462; lo_module_0_stmt_26463; lo_module_0_stmt_26464; lo_module_0_stmt_26465; lo_module_0_stmt_26466; lo_module_0_stmt_26467;
 lo_module_0_stmt_26468; lo_module_0_stmt_26469; lo_module_0_stmt_26470; lo_module_0_stmt_26471; lo_module_0_stmt_26472; lo_module_0_stmt_26473; lo_module_0_stmt_27382; lo_module_0_stmt_27383;
 lo_module_0_stmt_51469; lo_module_0_stmt_51471; lo_module_0_stmt_51473; lo_module_0_stmt_51474; lo_module_0_stmt_51475; lo_module_0_stmt_51476; lo_module_0_stmt_51481; lo_module_0_stmt_51486;
 lo_module_0_stmt_51500; lo_module_0_stmt_51505; lo_module_0_stmt_51506; lo_module_0_stmt_51522; lo_module_0_stmt_51666; lo_module_0_stmt_50605; lo_module_0_stmt_50608; lo_module_0_stmt_50607;
 lo_module_0_stmt_50609; lo_module_0_stmt_50611; lo_module_0_stmt_50613; lo_module_0_stmt_50615; lo_module_0_stmt_50616; lo_module_0_stmt_50617; lo_module_0_stmt_27609; lo_module_0_stmt_27610;
 lo_module_0_stmt_50619; lo_module_0_stmt_50621; lo_module_0_stmt_50623; lo_module_0_stmt_50624; lo_module_0_stmt_50625; lo_module_0_stmt_50626; lo_module_0_stmt_50631; lo_module_0_stmt_50636;
 lo_module_0_stmt_50650; lo_module_0_stmt_50655; lo_module_0_stmt_50656; lo_module_0_stmt_50672; lo_module_0_stmt_50815; lo_module_0_stmt_47407; lo_module_0_stmt_47410; lo_module_0_stmt_47409;
 lo_module_0_stmt_47411; lo_module_0_stmt_47413; lo_module_0_stmt_47415; lo_module_0_stmt_47417; lo_module_0_stmt_47418; lo_module_0_stmt_47419; lo_module_0_stmt_27834; lo_module_0_stmt_27835;
 lo_module_0_stmt_27836; lo_module_0_stmt_27837; lo_module_0_stmt_27838; lo_module_0_stmt_27839; lo_module_0_stmt_27840; lo_module_0_stmt_27841; lo_module_0_stmt_27842; lo_module_0_stmt_27843;
 lo_module_0_stmt_27844; lo_module_0_stmt_27845; lo_module_0_stmt_27846; lo_module_0_stmt_27847; lo_module_0_stmt_27848; lo_module_0_stmt_27849; lo_module_0_stmt_27850; lo_module_0_stmt_27851;
 lo_module_0_stmt_27852; lo_module_0_stmt_27853; lo_module_0_stmt_27854; lo_module_0_stmt_27855; lo_module_0_stmt_27856; lo_module_0_stmt_27857; lo_module_0_stmt_27858; lo_module_0_stmt_27859;
 lo_module_0_stmt_27860; lo_module_0_stmt_27861; lo_module_0_stmt_27862; lo_module_0_stmt_27863; lo_module_0_stmt_27864; lo_module_0_stmt_27865; lo_module_0_stmt_27866; lo_module_0_stmt_27867;
 lo_module_0_stmt_27868; lo_module_0_stmt_47421; lo_module_0_stmt_47423; lo_module_0_stmt_47425; lo_module_0_stmt_47426; lo_module_0_stmt_47427; lo_module_0_stmt_47428; lo_module_0_stmt_47433;
 lo_module_0_stmt_47438; lo_module_0_stmt_47452; lo_module_0_stmt_47457; lo_module_0_stmt_47458; lo_module_0_stmt_47474; lo_module_0_stmt_47643; lo_module_0_stmt_46552; lo_module_0_stmt_46555;
 lo_module_0_stmt_46554; lo_module_0_stmt_46556; lo_module_0_stmt_46558; lo_module_0_stmt_46560; lo_module_0_stmt_46562; lo_module_0_stmt_46563; lo_module_0_stmt_46564; lo_module_0_stmt_28091;
 lo_module_0_stmt_28092; lo_module_0_stmt_46566; lo_module_0_stmt_46568; lo_module_0_stmt_46570; lo_module_0_stmt_46571; lo_module_0_stmt_46572; lo_module_0_stmt_46573; lo_module_0_stmt_46578;
 lo_module_0_stmt_46583; lo_module_0_stmt_46597; lo_module_0_stmt_46602; lo_module_0_stmt_46603; lo_module_0_stmt_46619; lo_module_0_stmt_46764; lo_module_0_stmt_44632; lo_module_0_stmt_44635;
 lo_module_0_stmt_44634; lo_module_0_stmt_44636; lo_module_0_stmt_44638; lo_module_0_stmt_44640; lo_module_0_stmt_44642; lo_module_0_stmt_44643; lo_module_0_stmt_44644; lo_module_0_stmt_28753;
 lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_44646; lo_module_0_stmt_44648; lo_module_0_stmt_44650; lo_module_0_stmt_44651; lo_module_0_stmt_44652; lo_module_0_stmt_44653;
 lo_module_0_stmt_44658; lo_module_0_stmt_44663; lo_module_0_stmt_44677; lo_module_0_stmt_44682; lo_module_0_stmt_44683; lo_module_0_stmt_44699; lo_module_0_stmt_44840; lo_module_0_stmt_44142;
 lo_module_0_stmt_44145; lo_module_0_stmt_44144; lo_module_0_stmt_44146; lo_module_0_stmt_44148; lo_module_0_stmt_44150; lo_module_0_stmt_44152; lo_module_0_stmt_44153; lo_module_0_stmt_44154;
 lo_module_0_stmt_28978; lo_module_0_stmt_28979; lo_module_0_stmt_28980; lo_module_0_stmt_44156; lo_module_0_stmt_44158; lo_module_0_stmt_44160; lo_module_0_stmt_44161; lo_module_0_stmt_44162;
 lo_module_0_stmt_44163; lo_module_0_stmt_44168; lo_module_0_stmt_44173; lo_module_0_stmt_44187; lo_module_0_stmt_44192; lo_module_0_stmt_44193; lo_module_0_stmt_44209; lo_module_0_stmt_44349;
 lo_module_0_stmt_40430; lo_module_0_stmt_40433; lo_module_0_stmt_40432; lo_module_0_stmt_40434; lo_module_0_stmt_40436; lo_module_0_stmt_40438; lo_module_0_stmt_40440; lo_module_0_stmt_40441;
 lo_module_0_stmt_40442; lo_module_0_stmt_29203; lo_module_0_stmt_29204; lo_module_0_stmt_29205; lo_module_0_stmt_40444; lo_module_0_stmt_40446; lo_module_0_stmt_40448; lo_module_0_stmt_40449;
 lo_module_0_stmt_40450; lo_module_0_stmt_40451; lo_module_0_stmt_40456; lo_module_0_stmt_40461; lo_module_0_stmt_40475; lo_module_0_stmt_40480; lo_module_0_stmt_40481; lo_module_0_stmt_40497;
 lo_module_0_stmt_40637; lo_module_0_stmt_39940; lo_module_0_stmt_39943; lo_module_0_stmt_39942; lo_module_0_stmt_39944; lo_module_0_stmt_39946; lo_module_0_stmt_39948; lo_module_0_stmt_39950;
 lo_module_0_stmt_39951; lo_module_0_stmt_39952; lo_module_0_stmt_29428; lo_module_0_stmt_29429; lo_module_0_stmt_29430; lo_module_0_stmt_39954; lo_module_0_stmt_39956; lo_module_0_stmt_39958;
 lo_module_0_stmt_39959; lo_module_0_stmt_39960; lo_module_0_stmt_39961; lo_module_0_stmt_39966; lo_module_0_stmt_39971; lo_module_0_stmt_39985; lo_module_0_stmt_39990; lo_module_0_stmt_39991;
 lo_module_0_stmt_40007; lo_module_0_stmt_40147; lo_module_0_stmt_39447; lo_module_0_stmt_39450; lo_module_0_stmt_39449; lo_module_0_stmt_39451; lo_module_0_stmt_39453; lo_module_0_stmt_39455;
 lo_module_0_stmt_39457; lo_module_0_stmt_39458; lo_module_0_stmt_39459; lo_module_0_stmt_29653; lo_module_0_stmt_29654; lo_module_0_stmt_29655; lo_module_0_stmt_39461; lo_module_0_stmt_39463;
 lo_module_0_stmt_39465; lo_module_0_stmt_39466; lo_module_0_stmt_39467; lo_module_0_stmt_39468; lo_module_0_stmt_39473; lo_module_0_stmt_39478; lo_module_0_stmt_39492; lo_module_0_stmt_39497;
 lo_module_0_stmt_39498; lo_module_0_stmt_39514; lo_module_0_stmt_39657; lo_module_0_stmt_38954; lo_module_0_stmt_38957; lo_module_0_stmt_38956; lo_module_0_stmt_38958; lo_module_0_stmt_38960;
 lo_module_0_stmt_38962; lo_module_0_stmt_38964; lo_module_0_stmt_38965; lo_module_0_stmt_38966; lo_module_0_stmt_29878; lo_module_0_stmt_29879; lo_module_0_stmt_29880; lo_module_0_stmt_38968;
 lo_module_0_stmt_38970; lo_module_0_stmt_38972; lo_module_0_stmt_38973; lo_module_0_stmt_38974; lo_module_0_stmt_38975; lo_module_0_stmt_38980; lo_module_0_stmt_38985; lo_module_0_stmt_38999;
 lo_module_0_stmt_39004; lo_module_0_stmt_39005; lo_module_0_stmt_39021; lo_module_0_stmt_39164; lo_module_0_stmt_38457; lo_module_0_stmt_38460; lo_module_0_stmt_38459; lo_module_0_stmt_38461;
 lo_module_0_stmt_38463; lo_module_0_stmt_38465; lo_module_0_stmt_38467; lo_module_0_stmt_38468; lo_module_0_stmt_38469; lo_module_0_stmt_30103; lo_module_0_stmt_30104; lo_module_0_stmt_30105;
 lo_module_0_stmt_38471; lo_module_0_stmt_38473; lo_module_0_stmt_38475; lo_module_0_stmt_38476; lo_module_0_stmt_38477; lo_module_0_stmt_38478; lo_module_0_stmt_38483; lo_module_0_stmt_38488;
 lo_module_0_stmt_38502; lo_module_0_stmt_38507; lo_module_0_stmt_38508; lo_module_0_stmt_38524; lo_module_0_stmt_38669; lo_module_0_stmt_38670; lo_module_0_stmt_38671; lo_module_0_stmt_39165;
 lo_module_0_stmt_39658; lo_module_0_stmt_40148; lo_module_0_stmt_40638; lo_module_0_stmt_44350; lo_module_0_stmt_44841; lo_module_0_stmt_46765; lo_module_0_stmt_47644; lo_module_0_stmt_50816;
 lo_module_0_stmt_51667; lo_module_0_stmt_63873; lo_module_0_stmt_63874; lo_module_0_stmt_74864; lo_module_0_stmt_74865; lo_module_0_stmt_74866; lo_module_0_stmt_74870; lo_module_0_stmt_74871;
 lo_module_0_stmt_74872; lo_module_0_stmt_74876; lo_module_0_stmt_74877; lo_module_0_stmt_74878; lo_module_0_stmt_54787; lo_module_0_stmt_74889; lo_module_0_stmt_74890; lo_module_0_stmt_74891;
 lo_module_0_stmt_55775; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328;
 lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28341; lo_module_0_stmt_28346; lo_module_0_stmt_28351; lo_module_0_stmt_28356;
 lo_module_0_stmt_28361; lo_module_0_stmt_28366; lo_module_0_stmt_28371; lo_module_0_stmt_28376; lo_module_0_stmt_28381; lo_module_0_stmt_28386; lo_module_0_stmt_28391; lo_module_0_stmt_28396;
 lo_module_0_stmt_28401; lo_module_0_stmt_28405; lo_module_0_stmt_28409; lo_module_0_stmt_28414; lo_module_0_stmt_28420; lo_module_0_stmt_28428; lo_module_0_stmt_28436; lo_module_0_stmt_28440;
 lo_module_0_stmt_28451; lo_module_0_stmt_28460; lo_module_0_stmt_28474; lo_module_0_stmt_28478; lo_module_0_stmt_28486; lo_module_0_stmt_28494; lo_module_0_stmt_28498; lo_module_0_stmt_28503;
 lo_module_0_stmt_28508; lo_module_0_stmt_28513; lo_module_0_stmt_28518; lo_module_0_stmt_28523; lo_module_0_stmt_28525; lo_module_0_stmt_28527; lo_module_0_stmt_28529; lo_module_0_stmt_28531;
 lo_module_0_stmt_28532; lo_module_0_stmt_28534; lo_module_0_stmt_28536; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28547; lo_module_0_stmt_28552;
 lo_module_0_stmt_28557; lo_module_0_stmt_28562; lo_module_0_stmt_28567; lo_module_0_stmt_28572; lo_module_0_stmt_28577; lo_module_0_stmt_28582; lo_module_0_stmt_28587; lo_module_0_stmt_28592;
 lo_module_0_stmt_28594; lo_module_0_stmt_28596; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608;
 lo_module_0_stmt_28610; lo_module_0_stmt_28611; lo_module_0_stmt_28612; lo_module_0_stmt_28613; lo_module_0_stmt_28615; lo_module_0_stmt_28617; lo_module_0_stmt_28619; lo_module_0_stmt_28621;
 lo_module_0_stmt_28623; lo_module_0_stmt_28624; lo_module_0_stmt_28625; lo_module_0_stmt_28626; lo_module_0_stmt_28627; lo_module_0_stmt_28628; lo_module_0_stmt_28629; lo_module_0_stmt_28631;
 lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28636; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639;
 lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647;
 lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655;
 lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663;
 lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671;
 lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679;
 lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687;
 lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695;
 lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703;
 lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711;
 lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719;
 lo_module_0_stmt_28720; lo_module_0_stmt_55776; lo_module_0_stmt_55777; lo_module_0_stmt_55778; lo_module_0_stmt_74892; lo_module_0_stmt_74893; lo_module_0_stmt_74894; lo_module_0_stmt_74896;
 lo_module_0_stmt_74897; lo_module_0_stmt_74898; lo_module_0_stmt_56986; lo_module_0_stmt_56987; lo_module_0_stmt_56988; lo_module_0_stmt_74899; lo_module_0_stmt_74900; lo_module_0_stmt_74901;
 lo_module_0_stmt_74903; lo_module_0_stmt_74904; lo_module_0_stmt_74905; lo_module_0_stmt_56996; lo_module_0_stmt_74906; lo_module_0_stmt_74907; lo_module_0_stmt_74908; lo_module_0_stmt_74910;
 lo_module_0_stmt_74911; lo_module_0_stmt_74912; lo_module_0_stmt_58204; lo_module_0_stmt_58205; lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_74913; lo_module_0_stmt_74914;
 lo_module_0_stmt_74915; lo_module_0_stmt_74917; lo_module_0_stmt_74918; lo_module_0_stmt_74919; lo_module_0_stmt_59415; lo_module_0_stmt_59416; lo_module_0_stmt_59417; lo_module_0_stmt_74920;
 lo_module_0_stmt_74921; lo_module_0_stmt_74922; lo_module_0_stmt_74824; lo_module_0_stmt_74825; lo_module_0_stmt_74826; lo_module_0_stmt_74828; lo_module_0_stmt_74827; lo_module_0_stmt_74829;
 lo_module_0_stmt_74830; lo_module_0_stmt_19931; lo_module_0_stmt_19717; lo_module_0_stmt_19771; lo_module_0_stmt_19772; lo_module_0_stmt_19715; lo_module_0_stmt_19774; lo_module_0_stmt_19775;
 lo_module_0_stmt_19776; lo_module_0_stmt_19762; lo_module_0_stmt_19778; lo_module_0_stmt_19779; lo_module_0_stmt_19780; lo_module_0_stmt_19756; lo_module_0_stmt_19782; lo_module_0_stmt_19783;
 lo_module_0_stmt_19784; lo_module_0_stmt_19684; lo_module_0_stmt_19786; lo_module_0_stmt_19787; lo_module_0_stmt_19788; lo_module_0_stmt_19723; lo_module_0_stmt_19790; lo_module_0_stmt_19791;
 lo_module_0_stmt_19792; lo_module_0_stmt_19680; lo_module_0_stmt_19794; lo_module_0_stmt_19795; lo_module_0_stmt_19796; lo_module_0_stmt_19686; lo_module_0_stmt_19798; lo_module_0_stmt_19799;
 lo_module_0_stmt_19800; lo_module_0_stmt_19736; lo_module_0_stmt_19802; lo_module_0_stmt_19803; lo_module_0_stmt_19804; lo_module_0_stmt_19730; lo_module_0_stmt_19806; lo_module_0_stmt_19807;
 lo_module_0_stmt_19808; lo_module_0_stmt_19716; lo_module_0_stmt_19810; lo_module_0_stmt_19811; lo_module_0_stmt_19812; lo_module_0_stmt_19814; lo_module_0_stmt_19815; lo_module_0_stmt_19816;
 lo_module_0_stmt_19587; lo_module_0_stmt_19707; lo_module_0_stmt_19586; lo_module_0_stmt_19708; lo_module_0_stmt_19709; lo_module_0_stmt_19585; lo_module_0_stmt_19710; lo_module_0_stmt_19711;
 lo_module_0_stmt_19584; lo_module_0_stmt_19702; lo_module_0_stmt_19583; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19582; lo_module_0_stmt_19705; lo_module_0_stmt_19706;
 lo_module_0_stmt_19712; lo_module_0_stmt_19581; lo_module_0_stmt_19696; lo_module_0_stmt_19580; lo_module_0_stmt_19697; lo_module_0_stmt_19698; lo_module_0_stmt_19579; lo_module_0_stmt_19699;
 lo_module_0_stmt_19700; lo_module_0_stmt_19578; lo_module_0_stmt_19691; lo_module_0_stmt_19577; lo_module_0_stmt_19692; lo_module_0_stmt_19693; lo_module_0_stmt_19576; lo_module_0_stmt_19694;
 lo_module_0_stmt_19695; lo_module_0_stmt_19701; lo_module_0_stmt_19713; lo_module_0_stmt_19818; lo_module_0_stmt_19819; lo_module_0_stmt_19820; lo_module_0_stmt_19644; lo_module_0_stmt_19822;
 lo_module_0_stmt_19823; lo_module_0_stmt_19824; lo_module_0_stmt_19728; lo_module_0_stmt_19826; lo_module_0_stmt_19827; lo_module_0_stmt_19828; lo_module_0_stmt_19726; lo_module_0_stmt_19830;
 lo_module_0_stmt_19831; lo_module_0_stmt_19832; lo_module_0_stmt_19667; lo_module_0_stmt_19834; lo_module_0_stmt_19835; lo_module_0_stmt_19836; lo_module_0_stmt_19766; lo_module_0_stmt_19838;
 lo_module_0_stmt_19839; lo_module_0_stmt_19840; lo_module_0_stmt_19690; lo_module_0_stmt_19842; lo_module_0_stmt_19843; lo_module_0_stmt_19844; lo_module_0_stmt_19722; lo_module_0_stmt_19846;
 lo_module_0_stmt_19847; lo_module_0_stmt_19848; lo_module_0_stmt_19720; lo_module_0_stmt_19850; lo_module_0_stmt_19851; lo_module_0_stmt_19852; lo_module_0_stmt_19665; lo_module_0_stmt_19854;
 lo_module_0_stmt_19855; lo_module_0_stmt_19856; lo_module_0_stmt_19760; lo_module_0_stmt_19858; lo_module_0_stmt_19859; lo_module_0_stmt_19860; lo_module_0_stmt_19746; lo_module_0_stmt_19747;
 lo_module_0_stmt_19744; lo_module_0_stmt_19745; lo_module_0_stmt_19748; lo_module_0_stmt_19741; lo_module_0_stmt_19742; lo_module_0_stmt_19739; lo_module_0_stmt_19740; lo_module_0_stmt_19743;
 lo_module_0_stmt_19749; lo_module_0_stmt_19750; lo_module_0_stmt_19862; lo_module_0_stmt_19863; lo_module_0_stmt_19864; lo_module_0_stmt_19669; lo_module_0_stmt_19866; lo_module_0_stmt_19867;
 lo_module_0_stmt_19868; lo_module_0_stmt_19758; lo_module_0_stmt_19870; lo_module_0_stmt_19871; lo_module_0_stmt_19872; lo_module_0_stmt_19724; lo_module_0_stmt_19874; lo_module_0_stmt_19875;
 lo_module_0_stmt_19876; lo_module_0_stmt_19764; lo_module_0_stmt_19878; lo_module_0_stmt_19879; lo_module_0_stmt_19880; lo_module_0_stmt_19718; lo_module_0_stmt_19882; lo_module_0_stmt_19883;
 lo_module_0_stmt_19884; lo_module_0_stmt_19754; lo_module_0_stmt_19886; lo_module_0_stmt_19887; lo_module_0_stmt_19888; lo_module_0_stmt_19732; lo_module_0_stmt_19890; lo_module_0_stmt_19891;
 lo_module_0_stmt_19892; lo_module_0_stmt_19719; lo_module_0_stmt_19894; lo_module_0_stmt_19895; lo_module_0_stmt_19896; lo_module_0_stmt_19734; lo_module_0_stmt_19898; lo_module_0_stmt_19899;
 lo_module_0_stmt_19900; lo_module_0_stmt_19738; lo_module_0_stmt_19902; lo_module_0_stmt_19903; lo_module_0_stmt_19904; lo_module_0_stmt_19682; lo_module_0_stmt_19906; lo_module_0_stmt_19907;
 lo_module_0_stmt_19908; lo_module_0_stmt_19752; lo_module_0_stmt_19910; lo_module_0_stmt_19911; lo_module_0_stmt_19912; lo_module_0_stmt_19688; lo_module_0_stmt_19914; lo_module_0_stmt_19915;
 lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19919; lo_module_0_stmt_19932; lo_module_0_stmt_19937; lo_module_0_stmt_19920; lo_module_0_stmt_19921;
 lo_module_0_stmt_19933; lo_module_0_stmt_19938; lo_module_0_stmt_19768; lo_module_0_stmt_19769; lo_module_0_stmt_19934; lo_module_0_stmt_19939; lo_module_0_stmt_19922; lo_module_0_stmt_19935;
 lo_module_0_stmt_19940; lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19936; lo_module_0_stmt_19941; lo_module_0_stmt_19942; lo_module_0_stmt_19689; lo_module_0_stmt_20115;
 lo_module_0_stmt_20116; lo_module_0_stmt_20117; lo_module_0_stmt_20118; lo_module_0_stmt_20421; lo_module_0_stmt_20418; lo_module_0_stmt_20422; lo_module_0_stmt_20426; lo_module_0_stmt_20423;
 lo_module_0_stmt_20427; lo_module_0_stmt_20428; lo_module_0_stmt_20432; lo_module_0_stmt_20429; lo_module_0_stmt_20433; lo_module_0_stmt_20434; lo_module_0_stmt_37881; lo_module_0_stmt_63800;
 lo_module_0_stmt_63801; lo_module_0_stmt_63802; lo_module_0_stmt_63803; lo_module_0_stmt_63804; lo_module_0_stmt_63805; lo_module_0_stmt_63807; lo_module_0_stmt_63808; lo_module_0_stmt_63809;
 lo_module_0_stmt_63810; lo_module_0_stmt_63811; lo_module_0_stmt_63812; lo_module_0_stmt_63814; lo_module_0_stmt_63815; lo_module_0_stmt_63816; lo_module_0_stmt_63817; lo_module_0_stmt_63818;
 lo_module_0_stmt_63819; lo_module_0_stmt_63821; lo_module_0_stmt_63822; lo_module_0_stmt_63823; lo_module_0_stmt_63824; lo_module_0_stmt_63825; lo_module_0_stmt_63826; lo_module_0_stmt_63828;
 lo_module_0_stmt_63829; lo_module_0_stmt_63830; lo_module_0_stmt_63831; lo_module_0_stmt_63832; lo_module_0_stmt_63833; lo_module_0_stmt_63789; lo_module_0_stmt_63790; lo_module_0_stmt_63791;
 lo_module_0_stmt_63793; lo_module_0_stmt_63792; lo_module_0_stmt_63794; lo_module_0_stmt_63795; lo_module_0_stmt_32487; lo_module_0_stmt_32636; lo_module_0_stmt_32637; lo_module_0_stmt_32618;
 lo_module_0_stmt_32619; lo_module_0_stmt_32597; lo_module_0_stmt_32598; lo_module_0_stmt_32576; lo_module_0_stmt_32577; lo_module_0_stmt_32555; lo_module_0_stmt_32556; lo_module_0_stmt_32532;
 lo_module_0_stmt_32533; lo_module_0_stmt_32509; lo_module_0_stmt_32510; lo_module_0_stmt_32488; lo_module_0_stmt_32489; lo_module_0_stmt_63865; lo_module_0_stmt_63866; lo_module_0_stmt_63867;
 lo_module_0_stmt_63884; lo_module_0_stmt_63885; lo_module_0_stmt_63886; lo_module_0_stmt_20463; lo_module_0_stmt_20460; lo_module_0_stmt_20464; lo_module_0_stmt_19737; lo_module_0_stmt_20229;
 lo_module_0_stmt_20230; lo_module_0_stmt_20231; lo_module_0_stmt_20232].
Definition positions : seq nat := [::
 74837; 74838; 74839; 74843; 74844; 74845; 74849; 74850;
 74851; 51952; 51955; 51954; 51956; 51958; 51960; 51962;
 51963; 51964; 26409; 26410; 26411; 26412; 26413; 26414;
 26415; 26416; 26417; 26418; 26419; 26420; 26421; 26422;
 26423; 26424; 26425; 26426; 26427; 26428; 26429; 26430;
 26431; 26432; 26433; 26434; 26435; 26436; 26437; 26438;
 26439; 26440; 30366; 30367; 30368; 30369; 30370; 30371;
 30372; 30373; 30374; 30375; 30376; 30377; 30378; 30379;
 30380; 30381; 30382; 30383; 30384; 30385; 30386; 30387;
 30388; 30389; 30390; 30391; 30392; 30393; 30394; 30395;
 30396; 30397; 30398; 26618; 26476; 26479; 26482; 26485;
 26488; 26491; 26494; 26497; 26500; 26503; 26506; 26509;
 26512; 26515; 26518; 26521; 26524; 26527; 26530; 26533;
 26536; 26539; 26542; 26545; 26548; 26551; 26554; 26557;
 26560; 26563; 26566; 26569; 26572; 26575; 26578; 26579;
 26580; 26581; 26582; 26583; 26584; 26585; 26586; 26587;
 26588; 26589; 26590; 26591; 26592; 26593; 26594; 26595;
 26596; 26597; 26598; 26599; 26600; 26601; 26602; 26603;
 26604; 26605; 26606; 26607; 26608; 26609; 26610; 26611;
 26612; 26613; 26614; 26615; 26619; 26622; 26623; 26626;
 26627; 26630; 26631; 26634; 26635; 26638; 26639; 26642;
 26643; 26646; 26647; 26650; 26651; 26654; 26655; 26658;
 26659; 26678; 26665; 26666; 26667; 26668; 26669; 26670;
 26671; 26672; 26673; 26674; 26675; 26679; 26680; 26681;
 26682; 26683; 26684; 26685; 26686; 26687; 26688; 26689;
 26690; 26691; 26692; 26693; 26694; 26695; 26696; 26697;
 26698; 26699; 26700; 26701; 26704; 26705; 26706; 26707;
 26708; 26709; 26710; 26711; 26712; 26713; 26714; 26715;
 26716; 26722; 26723; 26724; 26725; 26726; 26727; 26728;
 26729; 26730; 26731; 26732; 26733; 26734; 26748; 26735;
 26736; 26737; 26738; 26739; 26740; 26741; 26742; 26743;
 26744; 26745; 26749; 26750; 26751; 26752; 26753; 26754;
 26755; 26756; 26757; 26758; 26759; 26760; 26761; 26762;
 26763; 26764; 26765; 26766; 26767; 26768; 26769; 26770;
 26771; 26775; 26776; 26777; 26778; 26779; 26780; 26781;
 26782; 26783; 26784; 26785; 26801; 26788; 26789; 26790;
 26791; 26792; 26793; 26794; 26795; 26796; 26797; 26798;
 26802; 26821; 26803; 26804; 26805; 26806; 26807; 26808;
 26809; 26810; 26811; 26812; 26813; 26814; 26815; 26816;
 26817; 26818; 26822; 26841; 26823; 26824; 26825; 26826;
 26827; 26828; 26829; 26830; 26831; 26832; 26833; 26834;
 26835; 26836; 26837; 26838; 26842; 26870; 26846; 26847;
 26848; 26849; 26850; 26851; 26852; 26853; 26854; 26855;
 26856; 26857; 26858; 26859; 26860; 26861; 26862; 26863;
 26864; 26865; 26866; 26867; 26871; 26898; 26874; 26875;
 26876; 26877; 26878; 26879; 26880; 26881; 26882; 26883;
 26884; 26885; 26886; 26887; 26888; 26889; 26890; 26891;
 26892; 26893; 26894; 26895; 26899; 26900; 26901; 26902;
 26903; 26904; 26905; 26906; 26907; 26908; 26909; 26910;
 26911; 26912; 26913; 26914; 26915; 26916; 26917; 26918;
 26919; 26920; 26921; 26924; 26925; 26926; 26927; 26928;
 26929; 26930; 26931; 26932; 26933; 26934; 26935; 26936;
 26942; 26943; 26944; 26945; 26946; 26947; 26948; 26949;
 26950; 26951; 26952; 26953; 26954; 26957; 26958; 26961;
 26962; 26965; 26966; 26969; 26970; 27018; 26973; 26976;
 26979; 26982; 26983; 26984; 26985; 26986; 26987; 26988;
 26993; 26998; 27003; 27008; 27009; 27010; 27011; 27012;
 27013; 27014; 27015; 27019; 27022; 27023; 27026; 27027;
 27030; 27031; 27034; 27035; 27038; 27039; 27042; 27043;
 27046; 27047; 27050; 27051; 27054; 27055; 27058; 27059;
 27062; 27063; 27066; 27067; 27070; 27071; 27074; 27075;
 27079; 27076; 27080; 27084; 27081; 27085; 27089; 27086;
 27090; 27093; 27094; 27097; 27098; 27101; 27102; 27105;
 27106; 27109; 27110; 27227; 27113; 27116; 27119; 27122;
 27125; 27128; 27129; 27130; 27131; 27132; 27133; 27134;
 27135; 27136; 27143; 27150; 27157; 27164; 27171; 27178;
 27183; 27184; 27185; 27186; 27187; 27188; 27189; 27190;
 27191; 27192; 27193; 27194; 27195; 27196; 27197; 27198;
 27199; 27200; 27201; 27202; 27203; 27204; 27205; 27206;
 27207; 27208; 27209; 27210; 27211; 27212; 27213; 27214;
 27215; 27216; 27217; 27218; 27219; 27220; 27221; 27222;
 27223; 27224; 27228; 27235; 27229; 27230; 27231; 27232;
 27236; 27243; 27237; 27238; 27239; 27240; 27244; 27251;
 27245; 27246; 27247; 27248; 27252; 27259; 27253; 27254;
 27255; 27256; 27260; 27267; 27261; 27262; 27263; 27264;
 27268; 27271; 27272; 27292; 27273; 27274; 27275; 27276;
 27278; 27279; 27280; 27281; 27282; 27283; 27284; 27285;
 27286; 27287; 27288; 27289; 27293; 27307; 27296; 27299;
 27300; 27301; 27302; 27303; 27304; 27308; 27312; 27309;
 27313; 27314; 27315; 27316; 27317; 27318; 27319; 27320;
 27321; 27322; 27323; 27324; 27325; 27326; 27327; 27328;
 27329; 27330; 27331; 27332; 27333; 27334; 27335; 27336;
 27337; 27338; 27339; 27340; 27341; 27342; 27343; 27344;
 27345; 27346; 27347; 27348; 27349; 27350; 27351; 27352;
 27353; 27354; 27355; 27356; 27357; 27358; 27359; 27360;
 27361; 27362; 27363; 27364; 27365; 27366; 27367; 27368;
 27369; 27370; 27371; 27372; 27373; 27374; 27375; 27376;
 27377; 27378; 27379; 27380; 27381; 30399; 30400; 51966;
 51968; 51970; 51971; 51972; 51973; 51978; 51983; 51997;
 52002; 52003; 52019; 52089; 51099; 51102; 51101; 51103;
 51105; 51107; 51109; 51110; 51111; 30623; 30624; 51113;
 51115; 51117; 51118; 51119; 51120; 51125; 51130; 51144;
 51149; 51150; 51166; 51203; 47963; 47966; 47965; 47967;
 47969; 47971; 47973; 47974; 47975; 30848; 30849; 30850;
 30851; 30852; 30853; 30854; 30855; 30856; 30857; 30858;
 30859; 30860; 30861; 30862; 30863; 30864; 30865; 30866;
 30867; 30868; 30869; 30870; 30871; 30872; 30873; 30874;
 30875; 30876; 30877; 30878; 30879; 30880; 30881; 30882;
 47977; 47979; 47981; 47982; 47983; 47984; 47989; 47994;
 48008; 48013; 48014; 48030; 48100; 47048; 47051; 47050;
 47052; 47054; 47056; 47058; 47059; 47060; 31105; 31106;
 47062; 47064; 47066; 47067; 47068; 47069; 47074; 47079;
 47093; 47098; 47099; 47115; 47152; 45123; 45126; 45125;
 45127; 45129; 45131; 45133; 45134; 45135; 28721; 28722;
 28723; 28724; 28725; 28726; 28727; 28728; 28729; 28730;
 28731; 28732; 28733; 28734; 28735; 28736; 28737; 28738;
 28739; 28740; 28741; 28742; 28743; 28744; 28745; 28746;
 28747; 28748; 28749; 28750; 28751; 28752; 31329; 31330;
 31331; 45137; 45139; 45141; 45142; 45143; 45144; 45149;
 45154; 45168; 45173; 45174; 45190; 45226; 41630; 41633;
 41632; 41634; 41636; 41638; 41640; 41641; 41642; 31554;
 31555; 31556; 41644; 41646; 41648; 41649; 41650; 41651;
 41656; 41661; 41675; 41680; 41681; 41697; 41733; 41277;
 41280; 41279; 41281; 41283; 41285; 41287; 41288; 41289;
 31779; 31780; 31781; 41291; 41293; 41295; 41296; 41297;
 41298; 41303; 41308; 41322; 41327; 41328; 41344; 41380;
 40920; 40923; 40922; 40924; 40926; 40928; 40930; 40931;
 40932; 32004; 32005; 32006; 40934; 40936; 40938; 40939;
 40940; 40941; 40946; 40951; 40965; 40970; 40971; 40987;
 41024; 41025; 41026; 41381; 41734; 45227; 47153; 48101;
 51204; 52090; 63870; 63871; 51455; 51458; 51457; 51459;
 51461; 51463; 51465; 51466; 51467; 26441; 26442; 26443;
 26444; 26445; 26446; 26447; 26448; 26449; 26450; 26451;
 26452; 26453; 26454; 26455; 26456; 26457; 26458; 26459;
 26460; 26461; 26462; 26463; 26464; 26465; 26466; 26467;
 26468; 26469; 26470; 26471; 26472; 26473; 27382; 27383;
 51469; 51471; 51473; 51474; 51475; 51476; 51481; 51486;
 51500; 51505; 51506; 51522; 51666; 50605; 50608; 50607;
 50609; 50611; 50613; 50615; 50616; 50617; 27609; 27610;
 50619; 50621; 50623; 50624; 50625; 50626; 50631; 50636;
 50650; 50655; 50656; 50672; 50815; 47407; 47410; 47409;
 47411; 47413; 47415; 47417; 47418; 47419; 27834; 27835;
 27836; 27837; 27838; 27839; 27840; 27841; 27842; 27843;
 27844; 27845; 27846; 27847; 27848; 27849; 27850; 27851;
 27852; 27853; 27854; 27855; 27856; 27857; 27858; 27859;
 27860; 27861; 27862; 27863; 27864; 27865; 27866; 27867;
 27868; 47421; 47423; 47425; 47426; 47427; 47428; 47433;
 47438; 47452; 47457; 47458; 47474; 47643; 46552; 46555;
 46554; 46556; 46558; 46560; 46562; 46563; 46564; 28091;
 28092; 46566; 46568; 46570; 46571; 46572; 46573; 46578;
 46583; 46597; 46602; 46603; 46619; 46764; 44632; 44635;
 44634; 44636; 44638; 44640; 44642; 44643; 44644; 28753;
 28754; 28755; 44646; 44648; 44650; 44651; 44652; 44653;
 44658; 44663; 44677; 44682; 44683; 44699; 44840; 44142;
 44145; 44144; 44146; 44148; 44150; 44152; 44153; 44154;
 28978; 28979; 28980; 44156; 44158; 44160; 44161; 44162;
 44163; 44168; 44173; 44187; 44192; 44193; 44209; 44349;
 40430; 40433; 40432; 40434; 40436; 40438; 40440; 40441;
 40442; 29203; 29204; 29205; 40444; 40446; 40448; 40449;
 40450; 40451; 40456; 40461; 40475; 40480; 40481; 40497;
 40637; 39940; 39943; 39942; 39944; 39946; 39948; 39950;
 39951; 39952; 29428; 29429; 29430; 39954; 39956; 39958;
 39959; 39960; 39961; 39966; 39971; 39985; 39990; 39991;
 40007; 40147; 39447; 39450; 39449; 39451; 39453; 39455;
 39457; 39458; 39459; 29653; 29654; 29655; 39461; 39463;
 39465; 39466; 39467; 39468; 39473; 39478; 39492; 39497;
 39498; 39514; 39657; 38954; 38957; 38956; 38958; 38960;
 38962; 38964; 38965; 38966; 29878; 29879; 29880; 38968;
 38970; 38972; 38973; 38974; 38975; 38980; 38985; 38999;
 39004; 39005; 39021; 39164; 38457; 38460; 38459; 38461;
 38463; 38465; 38467; 38468; 38469; 30103; 30104; 30105;
 38471; 38473; 38475; 38476; 38477; 38478; 38483; 38488;
 38502; 38507; 38508; 38524; 38669; 38670; 38671; 39165;
 39658; 40148; 40638; 44350; 44841; 46765; 47644; 50816;
 51667; 63873; 63874; 74864; 74865; 74866; 74870; 74871;
 74872; 74876; 74877; 74878; 54787; 74889; 74890; 74891;
 55775; 28316; 28318; 28320; 28322; 28324; 28326; 28328;
 28330; 28332; 28334; 28336; 28341; 28346; 28351; 28356;
 28361; 28366; 28371; 28376; 28381; 28386; 28391; 28396;
 28401; 28405; 28409; 28414; 28420; 28428; 28436; 28440;
 28451; 28460; 28474; 28478; 28486; 28494; 28498; 28503;
 28508; 28513; 28518; 28523; 28525; 28527; 28529; 28531;
 28532; 28534; 28536; 28538; 28540; 28542; 28547; 28552;
 28557; 28562; 28567; 28572; 28577; 28582; 28587; 28592;
 28594; 28596; 28598; 28600; 28602; 28604; 28606; 28608;
 28610; 28611; 28612; 28613; 28615; 28617; 28619; 28621;
 28623; 28624; 28625; 28626; 28627; 28628; 28629; 28631;
 28632; 28633; 28634; 28635; 28636; 28637; 28638; 28639;
 28640; 28641; 28642; 28643; 28644; 28645; 28646; 28647;
 28648; 28649; 28650; 28651; 28652; 28653; 28654; 28655;
 28656; 28657; 28658; 28659; 28660; 28661; 28662; 28663;
 28664; 28665; 28666; 28667; 28668; 28669; 28670; 28671;
 28672; 28673; 28674; 28675; 28676; 28677; 28678; 28679;
 28680; 28681; 28682; 28683; 28684; 28685; 28686; 28687;
 28688; 28689; 28690; 28691; 28692; 28693; 28694; 28695;
 28696; 28697; 28698; 28699; 28700; 28701; 28702; 28703;
 28704; 28705; 28706; 28707; 28708; 28709; 28710; 28711;
 28712; 28713; 28714; 28715; 28716; 28717; 28718; 28719;
 28720; 55776; 55777; 55778; 74892; 74893; 74894; 74896;
 74897; 74898; 56986; 56987; 56988; 74899; 74900; 74901;
 74903; 74904; 74905; 56996; 74906; 74907; 74908; 74910;
 74911; 74912; 58204; 58205; 58206; 58207; 74913; 74914;
 74915; 74917; 74918; 74919; 59415; 59416; 59417; 74920;
 74921; 74922; 74824; 74825; 74826; 74828; 74827; 74829;
 74830; 19931; 19717; 19771; 19772; 19715; 19774; 19775;
 19776; 19762; 19778; 19779; 19780; 19756; 19782; 19783;
 19784; 19684; 19786; 19787; 19788; 19723; 19790; 19791;
 19792; 19680; 19794; 19795; 19796; 19686; 19798; 19799;
 19800; 19736; 19802; 19803; 19804; 19730; 19806; 19807;
 19808; 19716; 19810; 19811; 19812; 19814; 19815; 19816;
 19587; 19707; 19586; 19708; 19709; 19585; 19710; 19711;
 19584; 19702; 19583; 19703; 19704; 19582; 19705; 19706;
 19712; 19581; 19696; 19580; 19697; 19698; 19579; 19699;
 19700; 19578; 19691; 19577; 19692; 19693; 19576; 19694;
 19695; 19701; 19713; 19818; 19819; 19820; 19644; 19822;
 19823; 19824; 19728; 19826; 19827; 19828; 19726; 19830;
 19831; 19832; 19667; 19834; 19835; 19836; 19766; 19838;
 19839; 19840; 19690; 19842; 19843; 19844; 19722; 19846;
 19847; 19848; 19720; 19850; 19851; 19852; 19665; 19854;
 19855; 19856; 19760; 19858; 19859; 19860; 19746; 19747;
 19744; 19745; 19748; 19741; 19742; 19739; 19740; 19743;
 19749; 19750; 19862; 19863; 19864; 19669; 19866; 19867;
 19868; 19758; 19870; 19871; 19872; 19724; 19874; 19875;
 19876; 19764; 19878; 19879; 19880; 19718; 19882; 19883;
 19884; 19754; 19886; 19887; 19888; 19732; 19890; 19891;
 19892; 19719; 19894; 19895; 19896; 19734; 19898; 19899;
 19900; 19738; 19902; 19903; 19904; 19682; 19906; 19907;
 19908; 19752; 19910; 19911; 19912; 19688; 19914; 19915;
 19916; 19917; 19918; 19919; 19932; 19937; 19920; 19921;
 19933; 19938; 19768; 19769; 19934; 19939; 19922; 19935;
 19940; 19923; 19924; 19936; 19941; 19942; 19689; 20115;
 20116; 20117; 20118; 20421; 20418; 20422; 20426; 20423;
 20427; 20428; 20432; 20429; 20433; 20434; 37881; 63800;
 63801; 63802; 63803; 63804; 63805; 63807; 63808; 63809;
 63810; 63811; 63812; 63814; 63815; 63816; 63817; 63818;
 63819; 63821; 63822; 63823; 63824; 63825; 63826; 63828;
 63829; 63830; 63831; 63832; 63833; 63789; 63790; 63791;
 63793; 63792; 63794; 63795; 32487; 32636; 32637; 32618;
 32619; 32597; 32598; 32576; 32577; 32555; 32556; 32532;
 32533; 32509; 32510; 32488; 32489; 63865; 63866; 63867;
 63884; 63885; 63886; 20463; 20460; 20464; 19737; 20229;
 20230; 20231; 20232; 22479; 22806; 23452; 93829; 94456;
 92978; 93299; 92642; 74839; 74845; 74851; 63871; 63874;
 74855; 74856; 74857; 74858; 74859; 74860; 74866; 74872;
 74878; 74882; 74883; 74884; 74885; 74886; 74887; 74894;
 74901; 74908; 74915; 74922; 74830; 91274; 54787; 74831;
 74923; 74924; 74925; 74926; 74927; 74928; 74929; 74930;
 74931; 74932; 74933; 74934; 74935; 74936; 74937; 74938;
 74939; 74940; 74941; 74942; 74943; 74944; 74945; 74946;
 74947; 74948; 74949; 74950; 74951; 74952; 74953; 74954;
 74955; 88774; 90725; 91977; 90103; 90104; 90105; 92331;
 89372; 20118; 20119; 20434; 20437; 20455; 21388; 21405;
 21485; 22067; 22593; 23239; 93616; 94243; 92765; 93086;
 92429; 63805; 63812; 63819; 63826; 63833; 63795; 91061;
 37881; 32637; 37882; 37921; 32619; 38030; 38074; 32598;
 38080; 38084; 38096; 32577; 38102; 38106; 38116; 32556;
 38122; 38126; 38136; 32533; 38142; 38146; 38156; 32510;
 38162; 38166; 38176; 32489; 38182; 38186; 38196; 63796;
 63834; 63835; 63836; 63837; 63838; 63839; 63840; 63841;
 63842; 63843; 63844; 63845; 63846; 63847; 63848; 63849;
 63850; 63851; 63852; 63853; 63854; 63855; 63856; 63857;
 63858; 63859; 63860; 63867; 63871; 63874; 63875; 63876;
 63877; 63878; 63879; 63886; 63890; 63891; 63892; 63893;
 63894; 63895; 63896; 63897; 63898; 63899; 63900; 88561;
 90512; 91949; 89464; 89465; 89466; 92118; 89159; 20464;
 20434; 20232; 20233; 20436; 20454; 20481; 21393; 21416;
 21488].
Definition statements := type_slice ++ CSRPortValueWriteCones.stval_slice ++ CSRPortValueWriteCones.mtval_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortValueWriteCones.stval_widths ++ CSRPortValueWriteCones.mtval_widths.
Definition initial := LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts.
Definition supported st := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma type_ready : CSRTypePath.CSRTypePath.ready leaves type_slice = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_verified : let te := CSRTypePath.CSRTypePath.infer initial type_slice in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_available : let ids := CSRTypePath.CSRTypePath.outputs leaves type_slice in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_positions : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma support : all supported statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition frames (p:seq LoCircuit.LoCircuit.stmt) :=
 all (fun i => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside i) p) leaves &&
 all (fun i => all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets i) p) regs.
Lemma frame_checked : frames nut_pending = true.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
End CSRPortValueWriteCertificate.

Module CSRPortValueWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortValueWriteCertificate.type_slice CSRPortValueWriteCertificate.leaves CSRPortValueWriteCertificate.required CSRPortValueWriteCertificate.positions CSRPortValueWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortValueWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortValueWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortValueWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortValueWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortValueWriteCertificate.leaves te CSRPortValueWriteCertificate.initial ->
 CSRPortValueWriteCones.widths te CSRPortValueWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortValueWriteCertificate.type_slice CSRPortValueWriteCertificate.leaves CSRPortValueWriteCertificate.initial Nodes CSRPortValueWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortValueWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortValueWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortValueWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortValueWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortValueWriteCones.widths te CSRPortValueWriteCertificate.required /\
 CSRPortValueWriteCones.equations choices phase te s CSRPortValueWriteCones.stval_slice /\
 CSRPortValueWriteCones.equations choices phase te s CSRPortValueWriteCones.mtval_slice.

Lemma type_congruence id before after : TE.find id before = TE.find id after -> TE.vtyp id before = TE.vtyp id after.
Proof. unfold TE.vtyp. move=> Eq. by rewrite Eq. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Strategy -100 [nut_pending nut_initial_known].
Theorem settled choices phase modules memories reads child fuel sample start children s te known kids :
 LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase [::] modules memories reads child fuel
   (LoCircuit.LoCircuit.pending lo_module_0_stmts) (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   start (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) children =
   Some (s,te,known,kids) ->
 view choices phase te start s.
Proof.
 move=> Valid Settle.
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
  nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes := LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Settle nut_pending_targets_nodup Disjoint.
 have Connections := X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Settle nut_pending_targets_nodup Disjoint.
 have All st : List.In st CSRPortValueWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortValueWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortValueWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortValueWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortValueWriteCertificate.initial Frame).
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by left.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by right.
Qed.
Print Assumptions settled.
End CSRPortValueWriteEvaluation.

Module CSRPortValueBindings.

Definition stval_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76654%num))).
Lemma stval_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76557%num) 64 (76031%num) 19649 22841 stval_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stval_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76557%num)).
Lemma stval_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76558%num) 64 (76031%num) 21600 22894 stval_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stval_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11621%num)) (@Eref VarOrder.T (11620%num))).
Lemma stval_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11071%num) 64 (10445%num) 89103 90994 stval_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtval_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76677%num))).
Lemma mtval_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76567%num) 64 (76031%num) 19512 22816 mtval_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtval_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76567%num)).
Lemma mtval_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76568%num) 64 (76031%num) 21595 22889 mtval_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtval_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12047%num)) (@Eref VarOrder.T (12046%num))).
Lemma mtval_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11497%num) 64 (10445%num) 88890 90781 mtval_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortValueBindings.

Module CSRPortValueStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition stval_zero (s : Store.t) :=
 Store.acc (76557%num) s = zeros 64 /\ Store.acc (76558%num) s = zeros 64 /\
 Store.acc (11071%num) s = zeros 64.

Theorem stval_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => stval_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 stval_zero s' /\ stval_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortValueBindings.stval_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortValueBindings.stval_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortValueBindings.stval_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition mtval_zero (s : Store.t) :=
 Store.acc (76567%num) s = zeros 64 /\ Store.acc (76568%num) s = zeros 64 /\
 Store.acc (11497%num) s = zeros 64.

Theorem mtval_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mtval_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mtval_zero s' /\ mtval_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortValueBindings.mtval_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortValueBindings.mtval_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortValueBindings.mtval_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortValueStep.
Module CSRPortValueHistory.
Definition ids s := CSRPortValueStep.stval_zero s /\ CSRPortValueStep.mtval_zero s.
Definition selected (s:Store.t) :=
 exists choices phase state, LoCircuit.LoCircuit.current_values state = s /\
 (CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_stval choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_mtval choices phase state).
Definition checks (s : Store.t) := selected s ->
 Store.acc (9984%num) s = [::true] /\ Store.acc (9998%num) s = [::true].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortValueStep.stval_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 H1]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortValueStep.mtval_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 H1]; exact H1|exact I]) Init.
 exact (conj (conj A0 A1) (conj B0 B1)).
Qed.
End CSRPortValueHistory.
