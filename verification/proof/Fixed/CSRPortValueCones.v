From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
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
 lo_module_0_stmt_22485;
 lo_module_0_stmt_22812;
 lo_module_0_stmt_23458;
 lo_module_0_stmt_93847;
 lo_module_0_stmt_94474;
 lo_module_0_stmt_92996;
 lo_module_0_stmt_93317;
 lo_module_0_stmt_92660;
 lo_module_0_stmt_74857;
 lo_module_0_stmt_74863;
 lo_module_0_stmt_74869;
 lo_module_0_stmt_63889;
 lo_module_0_stmt_63892;
 lo_module_0_stmt_74873;
 lo_module_0_stmt_74874;
 lo_module_0_stmt_74875;
 lo_module_0_stmt_74876;
 lo_module_0_stmt_74877;
 lo_module_0_stmt_74878;
 lo_module_0_stmt_74884;
 lo_module_0_stmt_74890;
 lo_module_0_stmt_74896;
 lo_module_0_stmt_74900;
 lo_module_0_stmt_74901;
 lo_module_0_stmt_74902;
 lo_module_0_stmt_74903;
 lo_module_0_stmt_74904;
 lo_module_0_stmt_74905;
 lo_module_0_stmt_74912;
 lo_module_0_stmt_74919;
 lo_module_0_stmt_74926;
 lo_module_0_stmt_74933;
 lo_module_0_stmt_74940;
 lo_module_0_stmt_74848;
 lo_module_0_stmt_91292;
 lo_module_0_stmt_54805;
 lo_module_0_stmt_74849;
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
 lo_module_0_stmt_74956;
 lo_module_0_stmt_74957;
 lo_module_0_stmt_74958;
 lo_module_0_stmt_74959;
 lo_module_0_stmt_74960;
 lo_module_0_stmt_74961;
 lo_module_0_stmt_74962;
 lo_module_0_stmt_74963;
 lo_module_0_stmt_74964;
 lo_module_0_stmt_74965;
 lo_module_0_stmt_74966;
 lo_module_0_stmt_74967;
 lo_module_0_stmt_74968;
 lo_module_0_stmt_74969;
 lo_module_0_stmt_74970;
 lo_module_0_stmt_74971;
 lo_module_0_stmt_74972;
 lo_module_0_stmt_74973;
 lo_module_0_stmt_88792;
 lo_module_0_stmt_90743;
 lo_module_0_stmt_91995;
 lo_module_0_stmt_90121;
 lo_module_0_stmt_90122;
 lo_module_0_stmt_90123;
 lo_module_0_stmt_92349;
 lo_module_0_stmt_89390;
 lo_module_0_stmt_20124;
 lo_module_0_stmt_20125;
 lo_module_0_stmt_20440;
 lo_module_0_stmt_20443;
 lo_module_0_stmt_20461;
 lo_module_0_stmt_21394;
 lo_module_0_stmt_21411;
 lo_module_0_stmt_21491].
Definition stval_widths : seq (VarOrder.T * nat) := [::
 ((9673%num), 64);
 ((9074%num), 64);
 ((7708%num), 64);
 ((8621%num), 64);
 ((76127%num), 64);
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
 ((79124%num), 64);
 ((78849%num), 64)].
Definition mtval_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22073;
 lo_module_0_stmt_22599;
 lo_module_0_stmt_23245;
 lo_module_0_stmt_93634;
 lo_module_0_stmt_94261;
 lo_module_0_stmt_92783;
 lo_module_0_stmt_93104;
 lo_module_0_stmt_92447;
 lo_module_0_stmt_63823;
 lo_module_0_stmt_63830;
 lo_module_0_stmt_63837;
 lo_module_0_stmt_63844;
 lo_module_0_stmt_63851;
 lo_module_0_stmt_63813;
 lo_module_0_stmt_91079;
 lo_module_0_stmt_37899;
 lo_module_0_stmt_32643;
 lo_module_0_stmt_37900;
 lo_module_0_stmt_37939;
 lo_module_0_stmt_32625;
 lo_module_0_stmt_38048;
 lo_module_0_stmt_38092;
 lo_module_0_stmt_32604;
 lo_module_0_stmt_38098;
 lo_module_0_stmt_38102;
 lo_module_0_stmt_38114;
 lo_module_0_stmt_32583;
 lo_module_0_stmt_38120;
 lo_module_0_stmt_38124;
 lo_module_0_stmt_38134;
 lo_module_0_stmt_32562;
 lo_module_0_stmt_38140;
 lo_module_0_stmt_38144;
 lo_module_0_stmt_38154;
 lo_module_0_stmt_32539;
 lo_module_0_stmt_38160;
 lo_module_0_stmt_38164;
 lo_module_0_stmt_38174;
 lo_module_0_stmt_32516;
 lo_module_0_stmt_38180;
 lo_module_0_stmt_38184;
 lo_module_0_stmt_38194;
 lo_module_0_stmt_32495;
 lo_module_0_stmt_38200;
 lo_module_0_stmt_38204;
 lo_module_0_stmt_38214;
 lo_module_0_stmt_63814;
 lo_module_0_stmt_63852;
 lo_module_0_stmt_63853;
 lo_module_0_stmt_63854;
 lo_module_0_stmt_63855;
 lo_module_0_stmt_63856;
 lo_module_0_stmt_63857;
 lo_module_0_stmt_63858;
 lo_module_0_stmt_63859;
 lo_module_0_stmt_63860;
 lo_module_0_stmt_63861;
 lo_module_0_stmt_63862;
 lo_module_0_stmt_63863;
 lo_module_0_stmt_63864;
 lo_module_0_stmt_63865;
 lo_module_0_stmt_63866;
 lo_module_0_stmt_63867;
 lo_module_0_stmt_63868;
 lo_module_0_stmt_63869;
 lo_module_0_stmt_63870;
 lo_module_0_stmt_63871;
 lo_module_0_stmt_63872;
 lo_module_0_stmt_63873;
 lo_module_0_stmt_63874;
 lo_module_0_stmt_63875;
 lo_module_0_stmt_63876;
 lo_module_0_stmt_63877;
 lo_module_0_stmt_63878;
 lo_module_0_stmt_63885;
 lo_module_0_stmt_63889;
 lo_module_0_stmt_63892;
 lo_module_0_stmt_63893;
 lo_module_0_stmt_63894;
 lo_module_0_stmt_63895;
 lo_module_0_stmt_63896;
 lo_module_0_stmt_63897;
 lo_module_0_stmt_63904;
 lo_module_0_stmt_63908;
 lo_module_0_stmt_63909;
 lo_module_0_stmt_63910;
 lo_module_0_stmt_63911;
 lo_module_0_stmt_63912;
 lo_module_0_stmt_63913;
 lo_module_0_stmt_63914;
 lo_module_0_stmt_63915;
 lo_module_0_stmt_63916;
 lo_module_0_stmt_63917;
 lo_module_0_stmt_63918;
 lo_module_0_stmt_88579;
 lo_module_0_stmt_90530;
 lo_module_0_stmt_91967;
 lo_module_0_stmt_89482;
 lo_module_0_stmt_89483;
 lo_module_0_stmt_89484;
 lo_module_0_stmt_92136;
 lo_module_0_stmt_89177;
 lo_module_0_stmt_20470;
 lo_module_0_stmt_20440;
 lo_module_0_stmt_20238;
 lo_module_0_stmt_20239;
 lo_module_0_stmt_20442;
 lo_module_0_stmt_20460;
 lo_module_0_stmt_20487;
 lo_module_0_stmt_21399;
 lo_module_0_stmt_21422;
 lo_module_0_stmt_21494].
Definition mtval_widths : seq (VarOrder.T * nat) := [::
 ((9886%num), 64);
 ((9500%num), 64);
 ((8134%num), 64);
 ((8834%num), 64);
 ((76340%num), 64);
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
 ((78812%num), 64);
 ((78849%num), 64);
 ((79034%num), 64)].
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
 (11602%num); (12157%num); (12569%num); (75986%num); (76039%num); (76127%num); (76340%num); (76549%num);
 (76551%num); (76553%num); (76555%num); (76557%num); (76559%num); (76561%num); (76563%num); (76565%num);
 (76567%num); (76569%num); (76570%num); (76571%num); (76573%num); (76575%num); (76577%num); (76579%num);
 (76580%num); (76581%num); (76583%num); (76585%num); (76589%num); (76591%num); (76593%num); (76595%num);
 (76597%num); (76599%num); (76601%num); (76603%num); (76605%num); (76607%num); (76609%num); (76652%num);
 (76654%num); (76656%num)].
Definition regs : seq VarOrder.T := [::
 (76569%num); (76570%num); (76579%num); (76580%num); (11071%num); (11497%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74855; lo_module_0_stmt_74856; lo_module_0_stmt_74857; lo_module_0_stmt_74861; lo_module_0_stmt_74862; lo_module_0_stmt_74863; lo_module_0_stmt_74867; lo_module_0_stmt_74868;
 lo_module_0_stmt_74869; lo_module_0_stmt_51970; lo_module_0_stmt_51973; lo_module_0_stmt_51972; lo_module_0_stmt_51974; lo_module_0_stmt_51976; lo_module_0_stmt_51978; lo_module_0_stmt_51980;
 lo_module_0_stmt_51981; lo_module_0_stmt_51982; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420;
 lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428;
 lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436;
 lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444;
 lo_module_0_stmt_26445; lo_module_0_stmt_26446; lo_module_0_stmt_30372; lo_module_0_stmt_30373; lo_module_0_stmt_30374; lo_module_0_stmt_30375; lo_module_0_stmt_30376; lo_module_0_stmt_30377;
 lo_module_0_stmt_30378; lo_module_0_stmt_30379; lo_module_0_stmt_30380; lo_module_0_stmt_30381; lo_module_0_stmt_30382; lo_module_0_stmt_30383; lo_module_0_stmt_30384; lo_module_0_stmt_30385;
 lo_module_0_stmt_30386; lo_module_0_stmt_30387; lo_module_0_stmt_30388; lo_module_0_stmt_30389; lo_module_0_stmt_30390; lo_module_0_stmt_30391; lo_module_0_stmt_30392; lo_module_0_stmt_30393;
 lo_module_0_stmt_30394; lo_module_0_stmt_30395; lo_module_0_stmt_30396; lo_module_0_stmt_30397; lo_module_0_stmt_30398; lo_module_0_stmt_30399; lo_module_0_stmt_30400; lo_module_0_stmt_30401;
 lo_module_0_stmt_30402; lo_module_0_stmt_30403; lo_module_0_stmt_30404; lo_module_0_stmt_26624; lo_module_0_stmt_26482; lo_module_0_stmt_26485; lo_module_0_stmt_26488; lo_module_0_stmt_26491;
 lo_module_0_stmt_26494; lo_module_0_stmt_26497; lo_module_0_stmt_26500; lo_module_0_stmt_26503; lo_module_0_stmt_26506; lo_module_0_stmt_26509; lo_module_0_stmt_26512; lo_module_0_stmt_26515;
 lo_module_0_stmt_26518; lo_module_0_stmt_26521; lo_module_0_stmt_26524; lo_module_0_stmt_26527; lo_module_0_stmt_26530; lo_module_0_stmt_26533; lo_module_0_stmt_26536; lo_module_0_stmt_26539;
 lo_module_0_stmt_26542; lo_module_0_stmt_26545; lo_module_0_stmt_26548; lo_module_0_stmt_26551; lo_module_0_stmt_26554; lo_module_0_stmt_26557; lo_module_0_stmt_26560; lo_module_0_stmt_26563;
 lo_module_0_stmt_26566; lo_module_0_stmt_26569; lo_module_0_stmt_26572; lo_module_0_stmt_26575; lo_module_0_stmt_26578; lo_module_0_stmt_26581; lo_module_0_stmt_26584; lo_module_0_stmt_26585;
 lo_module_0_stmt_26586; lo_module_0_stmt_26587; lo_module_0_stmt_26588; lo_module_0_stmt_26589; lo_module_0_stmt_26590; lo_module_0_stmt_26591; lo_module_0_stmt_26592; lo_module_0_stmt_26593;
 lo_module_0_stmt_26594; lo_module_0_stmt_26595; lo_module_0_stmt_26596; lo_module_0_stmt_26597; lo_module_0_stmt_26598; lo_module_0_stmt_26599; lo_module_0_stmt_26600; lo_module_0_stmt_26601;
 lo_module_0_stmt_26602; lo_module_0_stmt_26603; lo_module_0_stmt_26604; lo_module_0_stmt_26605; lo_module_0_stmt_26606; lo_module_0_stmt_26607; lo_module_0_stmt_26608; lo_module_0_stmt_26609;
 lo_module_0_stmt_26610; lo_module_0_stmt_26611; lo_module_0_stmt_26612; lo_module_0_stmt_26613; lo_module_0_stmt_26614; lo_module_0_stmt_26615; lo_module_0_stmt_26616; lo_module_0_stmt_26617;
 lo_module_0_stmt_26618; lo_module_0_stmt_26619; lo_module_0_stmt_26620; lo_module_0_stmt_26621; lo_module_0_stmt_26625; lo_module_0_stmt_26628; lo_module_0_stmt_26629; lo_module_0_stmt_26632;
 lo_module_0_stmt_26633; lo_module_0_stmt_26636; lo_module_0_stmt_26637; lo_module_0_stmt_26640; lo_module_0_stmt_26641; lo_module_0_stmt_26644; lo_module_0_stmt_26645; lo_module_0_stmt_26648;
 lo_module_0_stmt_26649; lo_module_0_stmt_26652; lo_module_0_stmt_26653; lo_module_0_stmt_26656; lo_module_0_stmt_26657; lo_module_0_stmt_26660; lo_module_0_stmt_26661; lo_module_0_stmt_26664;
 lo_module_0_stmt_26665; lo_module_0_stmt_26684; lo_module_0_stmt_26671; lo_module_0_stmt_26672; lo_module_0_stmt_26673; lo_module_0_stmt_26674; lo_module_0_stmt_26675; lo_module_0_stmt_26676;
 lo_module_0_stmt_26677; lo_module_0_stmt_26678; lo_module_0_stmt_26679; lo_module_0_stmt_26680; lo_module_0_stmt_26681; lo_module_0_stmt_26685; lo_module_0_stmt_26686; lo_module_0_stmt_26687;
 lo_module_0_stmt_26688; lo_module_0_stmt_26689; lo_module_0_stmt_26690; lo_module_0_stmt_26691; lo_module_0_stmt_26692; lo_module_0_stmt_26693; lo_module_0_stmt_26694; lo_module_0_stmt_26695;
 lo_module_0_stmt_26696; lo_module_0_stmt_26697; lo_module_0_stmt_26698; lo_module_0_stmt_26699; lo_module_0_stmt_26700; lo_module_0_stmt_26701; lo_module_0_stmt_26702; lo_module_0_stmt_26703;
 lo_module_0_stmt_26704; lo_module_0_stmt_26705; lo_module_0_stmt_26706; lo_module_0_stmt_26707; lo_module_0_stmt_26710; lo_module_0_stmt_26711; lo_module_0_stmt_26712; lo_module_0_stmt_26713;
 lo_module_0_stmt_26714; lo_module_0_stmt_26715; lo_module_0_stmt_26716; lo_module_0_stmt_26717; lo_module_0_stmt_26718; lo_module_0_stmt_26719; lo_module_0_stmt_26720; lo_module_0_stmt_26721;
 lo_module_0_stmt_26722; lo_module_0_stmt_26728; lo_module_0_stmt_26729; lo_module_0_stmt_26730; lo_module_0_stmt_26731; lo_module_0_stmt_26732; lo_module_0_stmt_26733; lo_module_0_stmt_26734;
 lo_module_0_stmt_26735; lo_module_0_stmt_26736; lo_module_0_stmt_26737; lo_module_0_stmt_26738; lo_module_0_stmt_26739; lo_module_0_stmt_26740; lo_module_0_stmt_26754; lo_module_0_stmt_26741;
 lo_module_0_stmt_26742; lo_module_0_stmt_26743; lo_module_0_stmt_26744; lo_module_0_stmt_26745; lo_module_0_stmt_26746; lo_module_0_stmt_26747; lo_module_0_stmt_26748; lo_module_0_stmt_26749;
 lo_module_0_stmt_26750; lo_module_0_stmt_26751; lo_module_0_stmt_26755; lo_module_0_stmt_26756; lo_module_0_stmt_26757; lo_module_0_stmt_26758; lo_module_0_stmt_26759; lo_module_0_stmt_26760;
 lo_module_0_stmt_26761; lo_module_0_stmt_26762; lo_module_0_stmt_26763; lo_module_0_stmt_26764; lo_module_0_stmt_26765; lo_module_0_stmt_26766; lo_module_0_stmt_26767; lo_module_0_stmt_26768;
 lo_module_0_stmt_26769; lo_module_0_stmt_26770; lo_module_0_stmt_26771; lo_module_0_stmt_26772; lo_module_0_stmt_26773; lo_module_0_stmt_26774; lo_module_0_stmt_26775; lo_module_0_stmt_26776;
 lo_module_0_stmt_26777; lo_module_0_stmt_26781; lo_module_0_stmt_26782; lo_module_0_stmt_26783; lo_module_0_stmt_26784; lo_module_0_stmt_26785; lo_module_0_stmt_26786; lo_module_0_stmt_26787;
 lo_module_0_stmt_26788; lo_module_0_stmt_26789; lo_module_0_stmt_26790; lo_module_0_stmt_26791; lo_module_0_stmt_26807; lo_module_0_stmt_26794; lo_module_0_stmt_26795; lo_module_0_stmt_26796;
 lo_module_0_stmt_26797; lo_module_0_stmt_26798; lo_module_0_stmt_26799; lo_module_0_stmt_26800; lo_module_0_stmt_26801; lo_module_0_stmt_26802; lo_module_0_stmt_26803; lo_module_0_stmt_26804;
 lo_module_0_stmt_26808; lo_module_0_stmt_26827; lo_module_0_stmt_26809; lo_module_0_stmt_26810; lo_module_0_stmt_26811; lo_module_0_stmt_26812; lo_module_0_stmt_26813; lo_module_0_stmt_26814;
 lo_module_0_stmt_26815; lo_module_0_stmt_26816; lo_module_0_stmt_26817; lo_module_0_stmt_26818; lo_module_0_stmt_26819; lo_module_0_stmt_26820; lo_module_0_stmt_26821; lo_module_0_stmt_26822;
 lo_module_0_stmt_26823; lo_module_0_stmt_26824; lo_module_0_stmt_26828; lo_module_0_stmt_26847; lo_module_0_stmt_26829; lo_module_0_stmt_26830; lo_module_0_stmt_26831; lo_module_0_stmt_26832;
 lo_module_0_stmt_26833; lo_module_0_stmt_26834; lo_module_0_stmt_26835; lo_module_0_stmt_26836; lo_module_0_stmt_26837; lo_module_0_stmt_26838; lo_module_0_stmt_26839; lo_module_0_stmt_26840;
 lo_module_0_stmt_26841; lo_module_0_stmt_26842; lo_module_0_stmt_26843; lo_module_0_stmt_26844; lo_module_0_stmt_26848; lo_module_0_stmt_26876; lo_module_0_stmt_26852; lo_module_0_stmt_26853;
 lo_module_0_stmt_26854; lo_module_0_stmt_26855; lo_module_0_stmt_26856; lo_module_0_stmt_26857; lo_module_0_stmt_26858; lo_module_0_stmt_26859; lo_module_0_stmt_26860; lo_module_0_stmt_26861;
 lo_module_0_stmt_26862; lo_module_0_stmt_26863; lo_module_0_stmt_26864; lo_module_0_stmt_26865; lo_module_0_stmt_26866; lo_module_0_stmt_26867; lo_module_0_stmt_26868; lo_module_0_stmt_26869;
 lo_module_0_stmt_26870; lo_module_0_stmt_26871; lo_module_0_stmt_26872; lo_module_0_stmt_26873; lo_module_0_stmt_26877; lo_module_0_stmt_26904; lo_module_0_stmt_26880; lo_module_0_stmt_26881;
 lo_module_0_stmt_26882; lo_module_0_stmt_26883; lo_module_0_stmt_26884; lo_module_0_stmt_26885; lo_module_0_stmt_26886; lo_module_0_stmt_26887; lo_module_0_stmt_26888; lo_module_0_stmt_26889;
 lo_module_0_stmt_26890; lo_module_0_stmt_26891; lo_module_0_stmt_26892; lo_module_0_stmt_26893; lo_module_0_stmt_26894; lo_module_0_stmt_26895; lo_module_0_stmt_26896; lo_module_0_stmt_26897;
 lo_module_0_stmt_26898; lo_module_0_stmt_26899; lo_module_0_stmt_26900; lo_module_0_stmt_26901; lo_module_0_stmt_26905; lo_module_0_stmt_26906; lo_module_0_stmt_26907; lo_module_0_stmt_26908;
 lo_module_0_stmt_26909; lo_module_0_stmt_26910; lo_module_0_stmt_26911; lo_module_0_stmt_26912; lo_module_0_stmt_26913; lo_module_0_stmt_26914; lo_module_0_stmt_26915; lo_module_0_stmt_26916;
 lo_module_0_stmt_26917; lo_module_0_stmt_26918; lo_module_0_stmt_26919; lo_module_0_stmt_26920; lo_module_0_stmt_26921; lo_module_0_stmt_26922; lo_module_0_stmt_26923; lo_module_0_stmt_26924;
 lo_module_0_stmt_26925; lo_module_0_stmt_26926; lo_module_0_stmt_26927; lo_module_0_stmt_26930; lo_module_0_stmt_26931; lo_module_0_stmt_26932; lo_module_0_stmt_26933; lo_module_0_stmt_26934;
 lo_module_0_stmt_26935; lo_module_0_stmt_26936; lo_module_0_stmt_26937; lo_module_0_stmt_26938; lo_module_0_stmt_26939; lo_module_0_stmt_26940; lo_module_0_stmt_26941; lo_module_0_stmt_26942;
 lo_module_0_stmt_26948; lo_module_0_stmt_26949; lo_module_0_stmt_26950; lo_module_0_stmt_26951; lo_module_0_stmt_26952; lo_module_0_stmt_26953; lo_module_0_stmt_26954; lo_module_0_stmt_26955;
 lo_module_0_stmt_26956; lo_module_0_stmt_26957; lo_module_0_stmt_26958; lo_module_0_stmt_26959; lo_module_0_stmt_26960; lo_module_0_stmt_26963; lo_module_0_stmt_26964; lo_module_0_stmt_26967;
 lo_module_0_stmt_26968; lo_module_0_stmt_26971; lo_module_0_stmt_26972; lo_module_0_stmt_26975; lo_module_0_stmt_26976; lo_module_0_stmt_27024; lo_module_0_stmt_26979; lo_module_0_stmt_26982;
 lo_module_0_stmt_26985; lo_module_0_stmt_26988; lo_module_0_stmt_26989; lo_module_0_stmt_26990; lo_module_0_stmt_26991; lo_module_0_stmt_26992; lo_module_0_stmt_26993; lo_module_0_stmt_26994;
 lo_module_0_stmt_26999; lo_module_0_stmt_27004; lo_module_0_stmt_27009; lo_module_0_stmt_27014; lo_module_0_stmt_27015; lo_module_0_stmt_27016; lo_module_0_stmt_27017; lo_module_0_stmt_27018;
 lo_module_0_stmt_27019; lo_module_0_stmt_27020; lo_module_0_stmt_27021; lo_module_0_stmt_27025; lo_module_0_stmt_27028; lo_module_0_stmt_27029; lo_module_0_stmt_27032; lo_module_0_stmt_27033;
 lo_module_0_stmt_27036; lo_module_0_stmt_27037; lo_module_0_stmt_27040; lo_module_0_stmt_27041; lo_module_0_stmt_27044; lo_module_0_stmt_27045; lo_module_0_stmt_27048; lo_module_0_stmt_27049;
 lo_module_0_stmt_27052; lo_module_0_stmt_27053; lo_module_0_stmt_27056; lo_module_0_stmt_27057; lo_module_0_stmt_27060; lo_module_0_stmt_27061; lo_module_0_stmt_27064; lo_module_0_stmt_27065;
 lo_module_0_stmt_27068; lo_module_0_stmt_27069; lo_module_0_stmt_27072; lo_module_0_stmt_27073; lo_module_0_stmt_27076; lo_module_0_stmt_27077; lo_module_0_stmt_27080; lo_module_0_stmt_27081;
 lo_module_0_stmt_27085; lo_module_0_stmt_27082; lo_module_0_stmt_27086; lo_module_0_stmt_27090; lo_module_0_stmt_27087; lo_module_0_stmt_27091; lo_module_0_stmt_27095; lo_module_0_stmt_27092;
 lo_module_0_stmt_27096; lo_module_0_stmt_27099; lo_module_0_stmt_27100; lo_module_0_stmt_27103; lo_module_0_stmt_27104; lo_module_0_stmt_27107; lo_module_0_stmt_27108; lo_module_0_stmt_27111;
 lo_module_0_stmt_27112; lo_module_0_stmt_27115; lo_module_0_stmt_27116; lo_module_0_stmt_27233; lo_module_0_stmt_27119; lo_module_0_stmt_27122; lo_module_0_stmt_27125; lo_module_0_stmt_27128;
 lo_module_0_stmt_27131; lo_module_0_stmt_27134; lo_module_0_stmt_27135; lo_module_0_stmt_27136; lo_module_0_stmt_27137; lo_module_0_stmt_27138; lo_module_0_stmt_27139; lo_module_0_stmt_27140;
 lo_module_0_stmt_27141; lo_module_0_stmt_27142; lo_module_0_stmt_27149; lo_module_0_stmt_27156; lo_module_0_stmt_27163; lo_module_0_stmt_27170; lo_module_0_stmt_27177; lo_module_0_stmt_27184;
 lo_module_0_stmt_27189; lo_module_0_stmt_27190; lo_module_0_stmt_27191; lo_module_0_stmt_27192; lo_module_0_stmt_27193; lo_module_0_stmt_27194; lo_module_0_stmt_27195; lo_module_0_stmt_27196;
 lo_module_0_stmt_27197; lo_module_0_stmt_27198; lo_module_0_stmt_27199; lo_module_0_stmt_27200; lo_module_0_stmt_27201; lo_module_0_stmt_27202; lo_module_0_stmt_27203; lo_module_0_stmt_27204;
 lo_module_0_stmt_27205; lo_module_0_stmt_27206; lo_module_0_stmt_27207; lo_module_0_stmt_27208; lo_module_0_stmt_27209; lo_module_0_stmt_27210; lo_module_0_stmt_27211; lo_module_0_stmt_27212;
 lo_module_0_stmt_27213; lo_module_0_stmt_27214; lo_module_0_stmt_27215; lo_module_0_stmt_27216; lo_module_0_stmt_27217; lo_module_0_stmt_27218; lo_module_0_stmt_27219; lo_module_0_stmt_27220;
 lo_module_0_stmt_27221; lo_module_0_stmt_27222; lo_module_0_stmt_27223; lo_module_0_stmt_27224; lo_module_0_stmt_27225; lo_module_0_stmt_27226; lo_module_0_stmt_27227; lo_module_0_stmt_27228;
 lo_module_0_stmt_27229; lo_module_0_stmt_27230; lo_module_0_stmt_27234; lo_module_0_stmt_27241; lo_module_0_stmt_27235; lo_module_0_stmt_27236; lo_module_0_stmt_27237; lo_module_0_stmt_27238;
 lo_module_0_stmt_27242; lo_module_0_stmt_27249; lo_module_0_stmt_27243; lo_module_0_stmt_27244; lo_module_0_stmt_27245; lo_module_0_stmt_27246; lo_module_0_stmt_27250; lo_module_0_stmt_27257;
 lo_module_0_stmt_27251; lo_module_0_stmt_27252; lo_module_0_stmt_27253; lo_module_0_stmt_27254; lo_module_0_stmt_27258; lo_module_0_stmt_27265; lo_module_0_stmt_27259; lo_module_0_stmt_27260;
 lo_module_0_stmt_27261; lo_module_0_stmt_27262; lo_module_0_stmt_27266; lo_module_0_stmt_27273; lo_module_0_stmt_27267; lo_module_0_stmt_27268; lo_module_0_stmt_27269; lo_module_0_stmt_27270;
 lo_module_0_stmt_27274; lo_module_0_stmt_27277; lo_module_0_stmt_27278; lo_module_0_stmt_27298; lo_module_0_stmt_27279; lo_module_0_stmt_27280; lo_module_0_stmt_27281; lo_module_0_stmt_27282;
 lo_module_0_stmt_27284; lo_module_0_stmt_27285; lo_module_0_stmt_27286; lo_module_0_stmt_27287; lo_module_0_stmt_27288; lo_module_0_stmt_27289; lo_module_0_stmt_27290; lo_module_0_stmt_27291;
 lo_module_0_stmt_27292; lo_module_0_stmt_27293; lo_module_0_stmt_27294; lo_module_0_stmt_27295; lo_module_0_stmt_27299; lo_module_0_stmt_27313; lo_module_0_stmt_27302; lo_module_0_stmt_27305;
 lo_module_0_stmt_27306; lo_module_0_stmt_27307; lo_module_0_stmt_27308; lo_module_0_stmt_27309; lo_module_0_stmt_27310; lo_module_0_stmt_27314; lo_module_0_stmt_27318; lo_module_0_stmt_27315;
 lo_module_0_stmt_27319; lo_module_0_stmt_27320; lo_module_0_stmt_27321; lo_module_0_stmt_27322; lo_module_0_stmt_27323; lo_module_0_stmt_27324; lo_module_0_stmt_27325; lo_module_0_stmt_27326;
 lo_module_0_stmt_27327; lo_module_0_stmt_27328; lo_module_0_stmt_27329; lo_module_0_stmt_27330; lo_module_0_stmt_27331; lo_module_0_stmt_27332; lo_module_0_stmt_27333; lo_module_0_stmt_27334;
 lo_module_0_stmt_27335; lo_module_0_stmt_27336; lo_module_0_stmt_27337; lo_module_0_stmt_27338; lo_module_0_stmt_27339; lo_module_0_stmt_27340; lo_module_0_stmt_27341; lo_module_0_stmt_27342;
 lo_module_0_stmt_27343; lo_module_0_stmt_27344; lo_module_0_stmt_27345; lo_module_0_stmt_27346; lo_module_0_stmt_27347; lo_module_0_stmt_27348; lo_module_0_stmt_27349; lo_module_0_stmt_27350;
 lo_module_0_stmt_27351; lo_module_0_stmt_27352; lo_module_0_stmt_27353; lo_module_0_stmt_27354; lo_module_0_stmt_27355; lo_module_0_stmt_27356; lo_module_0_stmt_27357; lo_module_0_stmt_27358;
 lo_module_0_stmt_27359; lo_module_0_stmt_27360; lo_module_0_stmt_27361; lo_module_0_stmt_27362; lo_module_0_stmt_27363; lo_module_0_stmt_27364; lo_module_0_stmt_27365; lo_module_0_stmt_27366;
 lo_module_0_stmt_27367; lo_module_0_stmt_27368; lo_module_0_stmt_27369; lo_module_0_stmt_27370; lo_module_0_stmt_27371; lo_module_0_stmt_27372; lo_module_0_stmt_27373; lo_module_0_stmt_27374;
 lo_module_0_stmt_27375; lo_module_0_stmt_27376; lo_module_0_stmt_27377; lo_module_0_stmt_27378; lo_module_0_stmt_27379; lo_module_0_stmt_27380; lo_module_0_stmt_27381; lo_module_0_stmt_27382;
 lo_module_0_stmt_27383; lo_module_0_stmt_27384; lo_module_0_stmt_27385; lo_module_0_stmt_27386; lo_module_0_stmt_27387; lo_module_0_stmt_30405; lo_module_0_stmt_30406; lo_module_0_stmt_51984;
 lo_module_0_stmt_51986; lo_module_0_stmt_51988; lo_module_0_stmt_51989; lo_module_0_stmt_51990; lo_module_0_stmt_51991; lo_module_0_stmt_51996; lo_module_0_stmt_52001; lo_module_0_stmt_52015;
 lo_module_0_stmt_52020; lo_module_0_stmt_52021; lo_module_0_stmt_52037; lo_module_0_stmt_52107; lo_module_0_stmt_51117; lo_module_0_stmt_51120; lo_module_0_stmt_51119; lo_module_0_stmt_51121;
 lo_module_0_stmt_51123; lo_module_0_stmt_51125; lo_module_0_stmt_51127; lo_module_0_stmt_51128; lo_module_0_stmt_51129; lo_module_0_stmt_30629; lo_module_0_stmt_30630; lo_module_0_stmt_51131;
 lo_module_0_stmt_51133; lo_module_0_stmt_51135; lo_module_0_stmt_51136; lo_module_0_stmt_51137; lo_module_0_stmt_51138; lo_module_0_stmt_51143; lo_module_0_stmt_51148; lo_module_0_stmt_51162;
 lo_module_0_stmt_51167; lo_module_0_stmt_51168; lo_module_0_stmt_51184; lo_module_0_stmt_51221; lo_module_0_stmt_47981; lo_module_0_stmt_47984; lo_module_0_stmt_47983; lo_module_0_stmt_47985;
 lo_module_0_stmt_47987; lo_module_0_stmt_47989; lo_module_0_stmt_47991; lo_module_0_stmt_47992; lo_module_0_stmt_47993; lo_module_0_stmt_30854; lo_module_0_stmt_30855; lo_module_0_stmt_30856;
 lo_module_0_stmt_30857; lo_module_0_stmt_30858; lo_module_0_stmt_30859; lo_module_0_stmt_30860; lo_module_0_stmt_30861; lo_module_0_stmt_30862; lo_module_0_stmt_30863; lo_module_0_stmt_30864;
 lo_module_0_stmt_30865; lo_module_0_stmt_30866; lo_module_0_stmt_30867; lo_module_0_stmt_30868; lo_module_0_stmt_30869; lo_module_0_stmt_30870; lo_module_0_stmt_30871; lo_module_0_stmt_30872;
 lo_module_0_stmt_30873; lo_module_0_stmt_30874; lo_module_0_stmt_30875; lo_module_0_stmt_30876; lo_module_0_stmt_30877; lo_module_0_stmt_30878; lo_module_0_stmt_30879; lo_module_0_stmt_30880;
 lo_module_0_stmt_30881; lo_module_0_stmt_30882; lo_module_0_stmt_30883; lo_module_0_stmt_30884; lo_module_0_stmt_30885; lo_module_0_stmt_30886; lo_module_0_stmt_30887; lo_module_0_stmt_30888;
 lo_module_0_stmt_47995; lo_module_0_stmt_47997; lo_module_0_stmt_47999; lo_module_0_stmt_48000; lo_module_0_stmt_48001; lo_module_0_stmt_48002; lo_module_0_stmt_48007; lo_module_0_stmt_48012;
 lo_module_0_stmt_48026; lo_module_0_stmt_48031; lo_module_0_stmt_48032; lo_module_0_stmt_48048; lo_module_0_stmt_48118; lo_module_0_stmt_47066; lo_module_0_stmt_47069; lo_module_0_stmt_47068;
 lo_module_0_stmt_47070; lo_module_0_stmt_47072; lo_module_0_stmt_47074; lo_module_0_stmt_47076; lo_module_0_stmt_47077; lo_module_0_stmt_47078; lo_module_0_stmt_31111; lo_module_0_stmt_31112;
 lo_module_0_stmt_47080; lo_module_0_stmt_47082; lo_module_0_stmt_47084; lo_module_0_stmt_47085; lo_module_0_stmt_47086; lo_module_0_stmt_47087; lo_module_0_stmt_47092; lo_module_0_stmt_47097;
 lo_module_0_stmt_47111; lo_module_0_stmt_47116; lo_module_0_stmt_47117; lo_module_0_stmt_47133; lo_module_0_stmt_47170; lo_module_0_stmt_45141; lo_module_0_stmt_45144; lo_module_0_stmt_45143;
 lo_module_0_stmt_45145; lo_module_0_stmt_45147; lo_module_0_stmt_45149; lo_module_0_stmt_45151; lo_module_0_stmt_45152; lo_module_0_stmt_45153; lo_module_0_stmt_28727; lo_module_0_stmt_28728;
 lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736;
 lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744;
 lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752;
 lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757; lo_module_0_stmt_28758; lo_module_0_stmt_31335; lo_module_0_stmt_31336;
 lo_module_0_stmt_31337; lo_module_0_stmt_45155; lo_module_0_stmt_45157; lo_module_0_stmt_45159; lo_module_0_stmt_45160; lo_module_0_stmt_45161; lo_module_0_stmt_45162; lo_module_0_stmt_45167;
 lo_module_0_stmt_45172; lo_module_0_stmt_45186; lo_module_0_stmt_45191; lo_module_0_stmt_45192; lo_module_0_stmt_45208; lo_module_0_stmt_45244; lo_module_0_stmt_41648; lo_module_0_stmt_41651;
 lo_module_0_stmt_41650; lo_module_0_stmt_41652; lo_module_0_stmt_41654; lo_module_0_stmt_41656; lo_module_0_stmt_41658; lo_module_0_stmt_41659; lo_module_0_stmt_41660; lo_module_0_stmt_31560;
 lo_module_0_stmt_31561; lo_module_0_stmt_31562; lo_module_0_stmt_41662; lo_module_0_stmt_41664; lo_module_0_stmt_41666; lo_module_0_stmt_41667; lo_module_0_stmt_41668; lo_module_0_stmt_41669;
 lo_module_0_stmt_41674; lo_module_0_stmt_41679; lo_module_0_stmt_41693; lo_module_0_stmt_41698; lo_module_0_stmt_41699; lo_module_0_stmt_41715; lo_module_0_stmt_41751; lo_module_0_stmt_41295;
 lo_module_0_stmt_41298; lo_module_0_stmt_41297; lo_module_0_stmt_41299; lo_module_0_stmt_41301; lo_module_0_stmt_41303; lo_module_0_stmt_41305; lo_module_0_stmt_41306; lo_module_0_stmt_41307;
 lo_module_0_stmt_31785; lo_module_0_stmt_31786; lo_module_0_stmt_31787; lo_module_0_stmt_41309; lo_module_0_stmt_41311; lo_module_0_stmt_41313; lo_module_0_stmt_41314; lo_module_0_stmt_41315;
 lo_module_0_stmt_41316; lo_module_0_stmt_41321; lo_module_0_stmt_41326; lo_module_0_stmt_41340; lo_module_0_stmt_41345; lo_module_0_stmt_41346; lo_module_0_stmt_41362; lo_module_0_stmt_41398;
 lo_module_0_stmt_40938; lo_module_0_stmt_40941; lo_module_0_stmt_40940; lo_module_0_stmt_40942; lo_module_0_stmt_40944; lo_module_0_stmt_40946; lo_module_0_stmt_40948; lo_module_0_stmt_40949;
 lo_module_0_stmt_40950; lo_module_0_stmt_32010; lo_module_0_stmt_32011; lo_module_0_stmt_32012; lo_module_0_stmt_40952; lo_module_0_stmt_40954; lo_module_0_stmt_40956; lo_module_0_stmt_40957;
 lo_module_0_stmt_40958; lo_module_0_stmt_40959; lo_module_0_stmt_40964; lo_module_0_stmt_40969; lo_module_0_stmt_40983; lo_module_0_stmt_40988; lo_module_0_stmt_40989; lo_module_0_stmt_41005;
 lo_module_0_stmt_41042; lo_module_0_stmt_41043; lo_module_0_stmt_41044; lo_module_0_stmt_41399; lo_module_0_stmt_41752; lo_module_0_stmt_45245; lo_module_0_stmt_47171; lo_module_0_stmt_48119;
 lo_module_0_stmt_51222; lo_module_0_stmt_52108; lo_module_0_stmt_63888; lo_module_0_stmt_63889; lo_module_0_stmt_51473; lo_module_0_stmt_51476; lo_module_0_stmt_51475; lo_module_0_stmt_51477;
 lo_module_0_stmt_51479; lo_module_0_stmt_51481; lo_module_0_stmt_51483; lo_module_0_stmt_51484; lo_module_0_stmt_51485; lo_module_0_stmt_26447; lo_module_0_stmt_26448; lo_module_0_stmt_26449;
 lo_module_0_stmt_26450; lo_module_0_stmt_26451; lo_module_0_stmt_26452; lo_module_0_stmt_26453; lo_module_0_stmt_26454; lo_module_0_stmt_26455; lo_module_0_stmt_26456; lo_module_0_stmt_26457;
 lo_module_0_stmt_26458; lo_module_0_stmt_26459; lo_module_0_stmt_26460; lo_module_0_stmt_26461; lo_module_0_stmt_26462; lo_module_0_stmt_26463; lo_module_0_stmt_26464; lo_module_0_stmt_26465;
 lo_module_0_stmt_26466; lo_module_0_stmt_26467; lo_module_0_stmt_26468; lo_module_0_stmt_26469; lo_module_0_stmt_26470; lo_module_0_stmt_26471; lo_module_0_stmt_26472; lo_module_0_stmt_26473;
 lo_module_0_stmt_26474; lo_module_0_stmt_26475; lo_module_0_stmt_26476; lo_module_0_stmt_26477; lo_module_0_stmt_26478; lo_module_0_stmt_26479; lo_module_0_stmt_27388; lo_module_0_stmt_27389;
 lo_module_0_stmt_51487; lo_module_0_stmt_51489; lo_module_0_stmt_51491; lo_module_0_stmt_51492; lo_module_0_stmt_51493; lo_module_0_stmt_51494; lo_module_0_stmt_51499; lo_module_0_stmt_51504;
 lo_module_0_stmt_51518; lo_module_0_stmt_51523; lo_module_0_stmt_51524; lo_module_0_stmt_51540; lo_module_0_stmt_51684; lo_module_0_stmt_50623; lo_module_0_stmt_50626; lo_module_0_stmt_50625;
 lo_module_0_stmt_50627; lo_module_0_stmt_50629; lo_module_0_stmt_50631; lo_module_0_stmt_50633; lo_module_0_stmt_50634; lo_module_0_stmt_50635; lo_module_0_stmt_27615; lo_module_0_stmt_27616;
 lo_module_0_stmt_50637; lo_module_0_stmt_50639; lo_module_0_stmt_50641; lo_module_0_stmt_50642; lo_module_0_stmt_50643; lo_module_0_stmt_50644; lo_module_0_stmt_50649; lo_module_0_stmt_50654;
 lo_module_0_stmt_50668; lo_module_0_stmt_50673; lo_module_0_stmt_50674; lo_module_0_stmt_50690; lo_module_0_stmt_50833; lo_module_0_stmt_47425; lo_module_0_stmt_47428; lo_module_0_stmt_47427;
 lo_module_0_stmt_47429; lo_module_0_stmt_47431; lo_module_0_stmt_47433; lo_module_0_stmt_47435; lo_module_0_stmt_47436; lo_module_0_stmt_47437; lo_module_0_stmt_27840; lo_module_0_stmt_27841;
 lo_module_0_stmt_27842; lo_module_0_stmt_27843; lo_module_0_stmt_27844; lo_module_0_stmt_27845; lo_module_0_stmt_27846; lo_module_0_stmt_27847; lo_module_0_stmt_27848; lo_module_0_stmt_27849;
 lo_module_0_stmt_27850; lo_module_0_stmt_27851; lo_module_0_stmt_27852; lo_module_0_stmt_27853; lo_module_0_stmt_27854; lo_module_0_stmt_27855; lo_module_0_stmt_27856; lo_module_0_stmt_27857;
 lo_module_0_stmt_27858; lo_module_0_stmt_27859; lo_module_0_stmt_27860; lo_module_0_stmt_27861; lo_module_0_stmt_27862; lo_module_0_stmt_27863; lo_module_0_stmt_27864; lo_module_0_stmt_27865;
 lo_module_0_stmt_27866; lo_module_0_stmt_27867; lo_module_0_stmt_27868; lo_module_0_stmt_27869; lo_module_0_stmt_27870; lo_module_0_stmt_27871; lo_module_0_stmt_27872; lo_module_0_stmt_27873;
 lo_module_0_stmt_27874; lo_module_0_stmt_47439; lo_module_0_stmt_47441; lo_module_0_stmt_47443; lo_module_0_stmt_47444; lo_module_0_stmt_47445; lo_module_0_stmt_47446; lo_module_0_stmt_47451;
 lo_module_0_stmt_47456; lo_module_0_stmt_47470; lo_module_0_stmt_47475; lo_module_0_stmt_47476; lo_module_0_stmt_47492; lo_module_0_stmt_47661; lo_module_0_stmt_46570; lo_module_0_stmt_46573;
 lo_module_0_stmt_46572; lo_module_0_stmt_46574; lo_module_0_stmt_46576; lo_module_0_stmt_46578; lo_module_0_stmt_46580; lo_module_0_stmt_46581; lo_module_0_stmt_46582; lo_module_0_stmt_28097;
 lo_module_0_stmt_28098; lo_module_0_stmt_46584; lo_module_0_stmt_46586; lo_module_0_stmt_46588; lo_module_0_stmt_46589; lo_module_0_stmt_46590; lo_module_0_stmt_46591; lo_module_0_stmt_46596;
 lo_module_0_stmt_46601; lo_module_0_stmt_46615; lo_module_0_stmt_46620; lo_module_0_stmt_46621; lo_module_0_stmt_46637; lo_module_0_stmt_46782; lo_module_0_stmt_44650; lo_module_0_stmt_44653;
 lo_module_0_stmt_44652; lo_module_0_stmt_44654; lo_module_0_stmt_44656; lo_module_0_stmt_44658; lo_module_0_stmt_44660; lo_module_0_stmt_44661; lo_module_0_stmt_44662; lo_module_0_stmt_28759;
 lo_module_0_stmt_28760; lo_module_0_stmt_28761; lo_module_0_stmt_44664; lo_module_0_stmt_44666; lo_module_0_stmt_44668; lo_module_0_stmt_44669; lo_module_0_stmt_44670; lo_module_0_stmt_44671;
 lo_module_0_stmt_44676; lo_module_0_stmt_44681; lo_module_0_stmt_44695; lo_module_0_stmt_44700; lo_module_0_stmt_44701; lo_module_0_stmt_44717; lo_module_0_stmt_44858; lo_module_0_stmt_44160;
 lo_module_0_stmt_44163; lo_module_0_stmt_44162; lo_module_0_stmt_44164; lo_module_0_stmt_44166; lo_module_0_stmt_44168; lo_module_0_stmt_44170; lo_module_0_stmt_44171; lo_module_0_stmt_44172;
 lo_module_0_stmt_28984; lo_module_0_stmt_28985; lo_module_0_stmt_28986; lo_module_0_stmt_44174; lo_module_0_stmt_44176; lo_module_0_stmt_44178; lo_module_0_stmt_44179; lo_module_0_stmt_44180;
 lo_module_0_stmt_44181; lo_module_0_stmt_44186; lo_module_0_stmt_44191; lo_module_0_stmt_44205; lo_module_0_stmt_44210; lo_module_0_stmt_44211; lo_module_0_stmt_44227; lo_module_0_stmt_44367;
 lo_module_0_stmt_40448; lo_module_0_stmt_40451; lo_module_0_stmt_40450; lo_module_0_stmt_40452; lo_module_0_stmt_40454; lo_module_0_stmt_40456; lo_module_0_stmt_40458; lo_module_0_stmt_40459;
 lo_module_0_stmt_40460; lo_module_0_stmt_29209; lo_module_0_stmt_29210; lo_module_0_stmt_29211; lo_module_0_stmt_40462; lo_module_0_stmt_40464; lo_module_0_stmt_40466; lo_module_0_stmt_40467;
 lo_module_0_stmt_40468; lo_module_0_stmt_40469; lo_module_0_stmt_40474; lo_module_0_stmt_40479; lo_module_0_stmt_40493; lo_module_0_stmt_40498; lo_module_0_stmt_40499; lo_module_0_stmt_40515;
 lo_module_0_stmt_40655; lo_module_0_stmt_39958; lo_module_0_stmt_39961; lo_module_0_stmt_39960; lo_module_0_stmt_39962; lo_module_0_stmt_39964; lo_module_0_stmt_39966; lo_module_0_stmt_39968;
 lo_module_0_stmt_39969; lo_module_0_stmt_39970; lo_module_0_stmt_29434; lo_module_0_stmt_29435; lo_module_0_stmt_29436; lo_module_0_stmt_39972; lo_module_0_stmt_39974; lo_module_0_stmt_39976;
 lo_module_0_stmt_39977; lo_module_0_stmt_39978; lo_module_0_stmt_39979; lo_module_0_stmt_39984; lo_module_0_stmt_39989; lo_module_0_stmt_40003; lo_module_0_stmt_40008; lo_module_0_stmt_40009;
 lo_module_0_stmt_40025; lo_module_0_stmt_40165; lo_module_0_stmt_39465; lo_module_0_stmt_39468; lo_module_0_stmt_39467; lo_module_0_stmt_39469; lo_module_0_stmt_39471; lo_module_0_stmt_39473;
 lo_module_0_stmt_39475; lo_module_0_stmt_39476; lo_module_0_stmt_39477; lo_module_0_stmt_29659; lo_module_0_stmt_29660; lo_module_0_stmt_29661; lo_module_0_stmt_39479; lo_module_0_stmt_39481;
 lo_module_0_stmt_39483; lo_module_0_stmt_39484; lo_module_0_stmt_39485; lo_module_0_stmt_39486; lo_module_0_stmt_39491; lo_module_0_stmt_39496; lo_module_0_stmt_39510; lo_module_0_stmt_39515;
 lo_module_0_stmt_39516; lo_module_0_stmt_39532; lo_module_0_stmt_39675; lo_module_0_stmt_38972; lo_module_0_stmt_38975; lo_module_0_stmt_38974; lo_module_0_stmt_38976; lo_module_0_stmt_38978;
 lo_module_0_stmt_38980; lo_module_0_stmt_38982; lo_module_0_stmt_38983; lo_module_0_stmt_38984; lo_module_0_stmt_29884; lo_module_0_stmt_29885; lo_module_0_stmt_29886; lo_module_0_stmt_38986;
 lo_module_0_stmt_38988; lo_module_0_stmt_38990; lo_module_0_stmt_38991; lo_module_0_stmt_38992; lo_module_0_stmt_38993; lo_module_0_stmt_38998; lo_module_0_stmt_39003; lo_module_0_stmt_39017;
 lo_module_0_stmt_39022; lo_module_0_stmt_39023; lo_module_0_stmt_39039; lo_module_0_stmt_39182; lo_module_0_stmt_38475; lo_module_0_stmt_38478; lo_module_0_stmt_38477; lo_module_0_stmt_38479;
 lo_module_0_stmt_38481; lo_module_0_stmt_38483; lo_module_0_stmt_38485; lo_module_0_stmt_38486; lo_module_0_stmt_38487; lo_module_0_stmt_30109; lo_module_0_stmt_30110; lo_module_0_stmt_30111;
 lo_module_0_stmt_38489; lo_module_0_stmt_38491; lo_module_0_stmt_38493; lo_module_0_stmt_38494; lo_module_0_stmt_38495; lo_module_0_stmt_38496; lo_module_0_stmt_38501; lo_module_0_stmt_38506;
 lo_module_0_stmt_38520; lo_module_0_stmt_38525; lo_module_0_stmt_38526; lo_module_0_stmt_38542; lo_module_0_stmt_38687; lo_module_0_stmt_38688; lo_module_0_stmt_38689; lo_module_0_stmt_39183;
 lo_module_0_stmt_39676; lo_module_0_stmt_40166; lo_module_0_stmt_40656; lo_module_0_stmt_44368; lo_module_0_stmt_44859; lo_module_0_stmt_46783; lo_module_0_stmt_47662; lo_module_0_stmt_50834;
 lo_module_0_stmt_51685; lo_module_0_stmt_63891; lo_module_0_stmt_63892; lo_module_0_stmt_74882; lo_module_0_stmt_74883; lo_module_0_stmt_74884; lo_module_0_stmt_74888; lo_module_0_stmt_74889;
 lo_module_0_stmt_74890; lo_module_0_stmt_74894; lo_module_0_stmt_74895; lo_module_0_stmt_74896; lo_module_0_stmt_54805; lo_module_0_stmt_74907; lo_module_0_stmt_74908; lo_module_0_stmt_74909;
 lo_module_0_stmt_55793; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334;
 lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362;
 lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402;
 lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426; lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446;
 lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484; lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509;
 lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537;
 lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558;
 lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598;
 lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614;
 lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627;
 lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637;
 lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645;
 lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653;
 lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661;
 lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669;
 lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677;
 lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685;
 lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693;
 lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701;
 lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709;
 lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717;
 lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725;
 lo_module_0_stmt_28726; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796; lo_module_0_stmt_74910; lo_module_0_stmt_74911; lo_module_0_stmt_74912; lo_module_0_stmt_74914;
 lo_module_0_stmt_74915; lo_module_0_stmt_74916; lo_module_0_stmt_57004; lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_74917; lo_module_0_stmt_74918; lo_module_0_stmt_74919;
 lo_module_0_stmt_74921; lo_module_0_stmt_74922; lo_module_0_stmt_74923; lo_module_0_stmt_57014; lo_module_0_stmt_74924; lo_module_0_stmt_74925; lo_module_0_stmt_74926; lo_module_0_stmt_74928;
 lo_module_0_stmt_74929; lo_module_0_stmt_74930; lo_module_0_stmt_58222; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_74931; lo_module_0_stmt_74932;
 lo_module_0_stmt_74933; lo_module_0_stmt_74935; lo_module_0_stmt_74936; lo_module_0_stmt_74937; lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_74938;
 lo_module_0_stmt_74939; lo_module_0_stmt_74940; lo_module_0_stmt_74842; lo_module_0_stmt_74843; lo_module_0_stmt_74844; lo_module_0_stmt_74846; lo_module_0_stmt_74845; lo_module_0_stmt_74847;
 lo_module_0_stmt_74848; lo_module_0_stmt_19937; lo_module_0_stmt_19723; lo_module_0_stmt_19777; lo_module_0_stmt_19778; lo_module_0_stmt_19721; lo_module_0_stmt_19780; lo_module_0_stmt_19781;
 lo_module_0_stmt_19782; lo_module_0_stmt_19768; lo_module_0_stmt_19784; lo_module_0_stmt_19785; lo_module_0_stmt_19786; lo_module_0_stmt_19762; lo_module_0_stmt_19788; lo_module_0_stmt_19789;
 lo_module_0_stmt_19790; lo_module_0_stmt_19690; lo_module_0_stmt_19792; lo_module_0_stmt_19793; lo_module_0_stmt_19794; lo_module_0_stmt_19729; lo_module_0_stmt_19796; lo_module_0_stmt_19797;
 lo_module_0_stmt_19798; lo_module_0_stmt_19686; lo_module_0_stmt_19800; lo_module_0_stmt_19801; lo_module_0_stmt_19802; lo_module_0_stmt_19692; lo_module_0_stmt_19804; lo_module_0_stmt_19805;
 lo_module_0_stmt_19806; lo_module_0_stmt_19742; lo_module_0_stmt_19808; lo_module_0_stmt_19809; lo_module_0_stmt_19810; lo_module_0_stmt_19736; lo_module_0_stmt_19812; lo_module_0_stmt_19813;
 lo_module_0_stmt_19814; lo_module_0_stmt_19722; lo_module_0_stmt_19816; lo_module_0_stmt_19817; lo_module_0_stmt_19818; lo_module_0_stmt_19820; lo_module_0_stmt_19821; lo_module_0_stmt_19822;
 lo_module_0_stmt_19593; lo_module_0_stmt_19713; lo_module_0_stmt_19592; lo_module_0_stmt_19714; lo_module_0_stmt_19715; lo_module_0_stmt_19591; lo_module_0_stmt_19716; lo_module_0_stmt_19717;
 lo_module_0_stmt_19590; lo_module_0_stmt_19708; lo_module_0_stmt_19589; lo_module_0_stmt_19709; lo_module_0_stmt_19710; lo_module_0_stmt_19588; lo_module_0_stmt_19711; lo_module_0_stmt_19712;
 lo_module_0_stmt_19718; lo_module_0_stmt_19587; lo_module_0_stmt_19702; lo_module_0_stmt_19586; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19585; lo_module_0_stmt_19705;
 lo_module_0_stmt_19706; lo_module_0_stmt_19584; lo_module_0_stmt_19697; lo_module_0_stmt_19583; lo_module_0_stmt_19698; lo_module_0_stmt_19699; lo_module_0_stmt_19582; lo_module_0_stmt_19700;
 lo_module_0_stmt_19701; lo_module_0_stmt_19707; lo_module_0_stmt_19719; lo_module_0_stmt_19824; lo_module_0_stmt_19825; lo_module_0_stmt_19826; lo_module_0_stmt_19650; lo_module_0_stmt_19828;
 lo_module_0_stmt_19829; lo_module_0_stmt_19830; lo_module_0_stmt_19734; lo_module_0_stmt_19832; lo_module_0_stmt_19833; lo_module_0_stmt_19834; lo_module_0_stmt_19732; lo_module_0_stmt_19836;
 lo_module_0_stmt_19837; lo_module_0_stmt_19838; lo_module_0_stmt_19673; lo_module_0_stmt_19840; lo_module_0_stmt_19841; lo_module_0_stmt_19842; lo_module_0_stmt_19772; lo_module_0_stmt_19844;
 lo_module_0_stmt_19845; lo_module_0_stmt_19846; lo_module_0_stmt_19696; lo_module_0_stmt_19848; lo_module_0_stmt_19849; lo_module_0_stmt_19850; lo_module_0_stmt_19728; lo_module_0_stmt_19852;
 lo_module_0_stmt_19853; lo_module_0_stmt_19854; lo_module_0_stmt_19726; lo_module_0_stmt_19856; lo_module_0_stmt_19857; lo_module_0_stmt_19858; lo_module_0_stmt_19671; lo_module_0_stmt_19860;
 lo_module_0_stmt_19861; lo_module_0_stmt_19862; lo_module_0_stmt_19766; lo_module_0_stmt_19864; lo_module_0_stmt_19865; lo_module_0_stmt_19866; lo_module_0_stmt_19752; lo_module_0_stmt_19753;
 lo_module_0_stmt_19750; lo_module_0_stmt_19751; lo_module_0_stmt_19754; lo_module_0_stmt_19747; lo_module_0_stmt_19748; lo_module_0_stmt_19745; lo_module_0_stmt_19746; lo_module_0_stmt_19749;
 lo_module_0_stmt_19755; lo_module_0_stmt_19756; lo_module_0_stmt_19868; lo_module_0_stmt_19869; lo_module_0_stmt_19870; lo_module_0_stmt_19675; lo_module_0_stmt_19872; lo_module_0_stmt_19873;
 lo_module_0_stmt_19874; lo_module_0_stmt_19764; lo_module_0_stmt_19876; lo_module_0_stmt_19877; lo_module_0_stmt_19878; lo_module_0_stmt_19730; lo_module_0_stmt_19880; lo_module_0_stmt_19881;
 lo_module_0_stmt_19882; lo_module_0_stmt_19770; lo_module_0_stmt_19884; lo_module_0_stmt_19885; lo_module_0_stmt_19886; lo_module_0_stmt_19724; lo_module_0_stmt_19888; lo_module_0_stmt_19889;
 lo_module_0_stmt_19890; lo_module_0_stmt_19760; lo_module_0_stmt_19892; lo_module_0_stmt_19893; lo_module_0_stmt_19894; lo_module_0_stmt_19738; lo_module_0_stmt_19896; lo_module_0_stmt_19897;
 lo_module_0_stmt_19898; lo_module_0_stmt_19725; lo_module_0_stmt_19900; lo_module_0_stmt_19901; lo_module_0_stmt_19902; lo_module_0_stmt_19740; lo_module_0_stmt_19904; lo_module_0_stmt_19905;
 lo_module_0_stmt_19906; lo_module_0_stmt_19744; lo_module_0_stmt_19908; lo_module_0_stmt_19909; lo_module_0_stmt_19910; lo_module_0_stmt_19688; lo_module_0_stmt_19912; lo_module_0_stmt_19913;
 lo_module_0_stmt_19914; lo_module_0_stmt_19758; lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19694; lo_module_0_stmt_19920; lo_module_0_stmt_19921;
 lo_module_0_stmt_19922; lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927;
 lo_module_0_stmt_19939; lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941;
 lo_module_0_stmt_19946; lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19695; lo_module_0_stmt_20121;
 lo_module_0_stmt_20122; lo_module_0_stmt_20123; lo_module_0_stmt_20124; lo_module_0_stmt_20427; lo_module_0_stmt_20424; lo_module_0_stmt_20428; lo_module_0_stmt_20432; lo_module_0_stmt_20429;
 lo_module_0_stmt_20433; lo_module_0_stmt_20434; lo_module_0_stmt_20438; lo_module_0_stmt_20435; lo_module_0_stmt_20439; lo_module_0_stmt_20440; lo_module_0_stmt_37899; lo_module_0_stmt_63818;
 lo_module_0_stmt_63819; lo_module_0_stmt_63820; lo_module_0_stmt_63821; lo_module_0_stmt_63822; lo_module_0_stmt_63823; lo_module_0_stmt_63825; lo_module_0_stmt_63826; lo_module_0_stmt_63827;
 lo_module_0_stmt_63828; lo_module_0_stmt_63829; lo_module_0_stmt_63830; lo_module_0_stmt_63832; lo_module_0_stmt_63833; lo_module_0_stmt_63834; lo_module_0_stmt_63835; lo_module_0_stmt_63836;
 lo_module_0_stmt_63837; lo_module_0_stmt_63839; lo_module_0_stmt_63840; lo_module_0_stmt_63841; lo_module_0_stmt_63842; lo_module_0_stmt_63843; lo_module_0_stmt_63844; lo_module_0_stmt_63846;
 lo_module_0_stmt_63847; lo_module_0_stmt_63848; lo_module_0_stmt_63849; lo_module_0_stmt_63850; lo_module_0_stmt_63851; lo_module_0_stmt_63807; lo_module_0_stmt_63808; lo_module_0_stmt_63809;
 lo_module_0_stmt_63811; lo_module_0_stmt_63810; lo_module_0_stmt_63812; lo_module_0_stmt_63813; lo_module_0_stmt_32493; lo_module_0_stmt_32642; lo_module_0_stmt_32643; lo_module_0_stmt_32624;
 lo_module_0_stmt_32625; lo_module_0_stmt_32603; lo_module_0_stmt_32604; lo_module_0_stmt_32582; lo_module_0_stmt_32583; lo_module_0_stmt_32561; lo_module_0_stmt_32562; lo_module_0_stmt_32538;
 lo_module_0_stmt_32539; lo_module_0_stmt_32515; lo_module_0_stmt_32516; lo_module_0_stmt_32494; lo_module_0_stmt_32495; lo_module_0_stmt_63883; lo_module_0_stmt_63884; lo_module_0_stmt_63885;
 lo_module_0_stmt_63902; lo_module_0_stmt_63903; lo_module_0_stmt_63904; lo_module_0_stmt_20469; lo_module_0_stmt_20466; lo_module_0_stmt_20470; lo_module_0_stmt_19743; lo_module_0_stmt_20235;
 lo_module_0_stmt_20236; lo_module_0_stmt_20237; lo_module_0_stmt_20238].
Definition positions : seq nat := [::
 74855; 74856; 74857; 74861; 74862; 74863; 74867; 74868;
 74869; 51970; 51973; 51972; 51974; 51976; 51978; 51980;
 51981; 51982; 26415; 26416; 26417; 26418; 26419; 26420;
 26421; 26422; 26423; 26424; 26425; 26426; 26427; 26428;
 26429; 26430; 26431; 26432; 26433; 26434; 26435; 26436;
 26437; 26438; 26439; 26440; 26441; 26442; 26443; 26444;
 26445; 26446; 30372; 30373; 30374; 30375; 30376; 30377;
 30378; 30379; 30380; 30381; 30382; 30383; 30384; 30385;
 30386; 30387; 30388; 30389; 30390; 30391; 30392; 30393;
 30394; 30395; 30396; 30397; 30398; 30399; 30400; 30401;
 30402; 30403; 30404; 26624; 26482; 26485; 26488; 26491;
 26494; 26497; 26500; 26503; 26506; 26509; 26512; 26515;
 26518; 26521; 26524; 26527; 26530; 26533; 26536; 26539;
 26542; 26545; 26548; 26551; 26554; 26557; 26560; 26563;
 26566; 26569; 26572; 26575; 26578; 26581; 26584; 26585;
 26586; 26587; 26588; 26589; 26590; 26591; 26592; 26593;
 26594; 26595; 26596; 26597; 26598; 26599; 26600; 26601;
 26602; 26603; 26604; 26605; 26606; 26607; 26608; 26609;
 26610; 26611; 26612; 26613; 26614; 26615; 26616; 26617;
 26618; 26619; 26620; 26621; 26625; 26628; 26629; 26632;
 26633; 26636; 26637; 26640; 26641; 26644; 26645; 26648;
 26649; 26652; 26653; 26656; 26657; 26660; 26661; 26664;
 26665; 26684; 26671; 26672; 26673; 26674; 26675; 26676;
 26677; 26678; 26679; 26680; 26681; 26685; 26686; 26687;
 26688; 26689; 26690; 26691; 26692; 26693; 26694; 26695;
 26696; 26697; 26698; 26699; 26700; 26701; 26702; 26703;
 26704; 26705; 26706; 26707; 26710; 26711; 26712; 26713;
 26714; 26715; 26716; 26717; 26718; 26719; 26720; 26721;
 26722; 26728; 26729; 26730; 26731; 26732; 26733; 26734;
 26735; 26736; 26737; 26738; 26739; 26740; 26754; 26741;
 26742; 26743; 26744; 26745; 26746; 26747; 26748; 26749;
 26750; 26751; 26755; 26756; 26757; 26758; 26759; 26760;
 26761; 26762; 26763; 26764; 26765; 26766; 26767; 26768;
 26769; 26770; 26771; 26772; 26773; 26774; 26775; 26776;
 26777; 26781; 26782; 26783; 26784; 26785; 26786; 26787;
 26788; 26789; 26790; 26791; 26807; 26794; 26795; 26796;
 26797; 26798; 26799; 26800; 26801; 26802; 26803; 26804;
 26808; 26827; 26809; 26810; 26811; 26812; 26813; 26814;
 26815; 26816; 26817; 26818; 26819; 26820; 26821; 26822;
 26823; 26824; 26828; 26847; 26829; 26830; 26831; 26832;
 26833; 26834; 26835; 26836; 26837; 26838; 26839; 26840;
 26841; 26842; 26843; 26844; 26848; 26876; 26852; 26853;
 26854; 26855; 26856; 26857; 26858; 26859; 26860; 26861;
 26862; 26863; 26864; 26865; 26866; 26867; 26868; 26869;
 26870; 26871; 26872; 26873; 26877; 26904; 26880; 26881;
 26882; 26883; 26884; 26885; 26886; 26887; 26888; 26889;
 26890; 26891; 26892; 26893; 26894; 26895; 26896; 26897;
 26898; 26899; 26900; 26901; 26905; 26906; 26907; 26908;
 26909; 26910; 26911; 26912; 26913; 26914; 26915; 26916;
 26917; 26918; 26919; 26920; 26921; 26922; 26923; 26924;
 26925; 26926; 26927; 26930; 26931; 26932; 26933; 26934;
 26935; 26936; 26937; 26938; 26939; 26940; 26941; 26942;
 26948; 26949; 26950; 26951; 26952; 26953; 26954; 26955;
 26956; 26957; 26958; 26959; 26960; 26963; 26964; 26967;
 26968; 26971; 26972; 26975; 26976; 27024; 26979; 26982;
 26985; 26988; 26989; 26990; 26991; 26992; 26993; 26994;
 26999; 27004; 27009; 27014; 27015; 27016; 27017; 27018;
 27019; 27020; 27021; 27025; 27028; 27029; 27032; 27033;
 27036; 27037; 27040; 27041; 27044; 27045; 27048; 27049;
 27052; 27053; 27056; 27057; 27060; 27061; 27064; 27065;
 27068; 27069; 27072; 27073; 27076; 27077; 27080; 27081;
 27085; 27082; 27086; 27090; 27087; 27091; 27095; 27092;
 27096; 27099; 27100; 27103; 27104; 27107; 27108; 27111;
 27112; 27115; 27116; 27233; 27119; 27122; 27125; 27128;
 27131; 27134; 27135; 27136; 27137; 27138; 27139; 27140;
 27141; 27142; 27149; 27156; 27163; 27170; 27177; 27184;
 27189; 27190; 27191; 27192; 27193; 27194; 27195; 27196;
 27197; 27198; 27199; 27200; 27201; 27202; 27203; 27204;
 27205; 27206; 27207; 27208; 27209; 27210; 27211; 27212;
 27213; 27214; 27215; 27216; 27217; 27218; 27219; 27220;
 27221; 27222; 27223; 27224; 27225; 27226; 27227; 27228;
 27229; 27230; 27234; 27241; 27235; 27236; 27237; 27238;
 27242; 27249; 27243; 27244; 27245; 27246; 27250; 27257;
 27251; 27252; 27253; 27254; 27258; 27265; 27259; 27260;
 27261; 27262; 27266; 27273; 27267; 27268; 27269; 27270;
 27274; 27277; 27278; 27298; 27279; 27280; 27281; 27282;
 27284; 27285; 27286; 27287; 27288; 27289; 27290; 27291;
 27292; 27293; 27294; 27295; 27299; 27313; 27302; 27305;
 27306; 27307; 27308; 27309; 27310; 27314; 27318; 27315;
 27319; 27320; 27321; 27322; 27323; 27324; 27325; 27326;
 27327; 27328; 27329; 27330; 27331; 27332; 27333; 27334;
 27335; 27336; 27337; 27338; 27339; 27340; 27341; 27342;
 27343; 27344; 27345; 27346; 27347; 27348; 27349; 27350;
 27351; 27352; 27353; 27354; 27355; 27356; 27357; 27358;
 27359; 27360; 27361; 27362; 27363; 27364; 27365; 27366;
 27367; 27368; 27369; 27370; 27371; 27372; 27373; 27374;
 27375; 27376; 27377; 27378; 27379; 27380; 27381; 27382;
 27383; 27384; 27385; 27386; 27387; 30405; 30406; 51984;
 51986; 51988; 51989; 51990; 51991; 51996; 52001; 52015;
 52020; 52021; 52037; 52107; 51117; 51120; 51119; 51121;
 51123; 51125; 51127; 51128; 51129; 30629; 30630; 51131;
 51133; 51135; 51136; 51137; 51138; 51143; 51148; 51162;
 51167; 51168; 51184; 51221; 47981; 47984; 47983; 47985;
 47987; 47989; 47991; 47992; 47993; 30854; 30855; 30856;
 30857; 30858; 30859; 30860; 30861; 30862; 30863; 30864;
 30865; 30866; 30867; 30868; 30869; 30870; 30871; 30872;
 30873; 30874; 30875; 30876; 30877; 30878; 30879; 30880;
 30881; 30882; 30883; 30884; 30885; 30886; 30887; 30888;
 47995; 47997; 47999; 48000; 48001; 48002; 48007; 48012;
 48026; 48031; 48032; 48048; 48118; 47066; 47069; 47068;
 47070; 47072; 47074; 47076; 47077; 47078; 31111; 31112;
 47080; 47082; 47084; 47085; 47086; 47087; 47092; 47097;
 47111; 47116; 47117; 47133; 47170; 45141; 45144; 45143;
 45145; 45147; 45149; 45151; 45152; 45153; 28727; 28728;
 28729; 28730; 28731; 28732; 28733; 28734; 28735; 28736;
 28737; 28738; 28739; 28740; 28741; 28742; 28743; 28744;
 28745; 28746; 28747; 28748; 28749; 28750; 28751; 28752;
 28753; 28754; 28755; 28756; 28757; 28758; 31335; 31336;
 31337; 45155; 45157; 45159; 45160; 45161; 45162; 45167;
 45172; 45186; 45191; 45192; 45208; 45244; 41648; 41651;
 41650; 41652; 41654; 41656; 41658; 41659; 41660; 31560;
 31561; 31562; 41662; 41664; 41666; 41667; 41668; 41669;
 41674; 41679; 41693; 41698; 41699; 41715; 41751; 41295;
 41298; 41297; 41299; 41301; 41303; 41305; 41306; 41307;
 31785; 31786; 31787; 41309; 41311; 41313; 41314; 41315;
 41316; 41321; 41326; 41340; 41345; 41346; 41362; 41398;
 40938; 40941; 40940; 40942; 40944; 40946; 40948; 40949;
 40950; 32010; 32011; 32012; 40952; 40954; 40956; 40957;
 40958; 40959; 40964; 40969; 40983; 40988; 40989; 41005;
 41042; 41043; 41044; 41399; 41752; 45245; 47171; 48119;
 51222; 52108; 63888; 63889; 51473; 51476; 51475; 51477;
 51479; 51481; 51483; 51484; 51485; 26447; 26448; 26449;
 26450; 26451; 26452; 26453; 26454; 26455; 26456; 26457;
 26458; 26459; 26460; 26461; 26462; 26463; 26464; 26465;
 26466; 26467; 26468; 26469; 26470; 26471; 26472; 26473;
 26474; 26475; 26476; 26477; 26478; 26479; 27388; 27389;
 51487; 51489; 51491; 51492; 51493; 51494; 51499; 51504;
 51518; 51523; 51524; 51540; 51684; 50623; 50626; 50625;
 50627; 50629; 50631; 50633; 50634; 50635; 27615; 27616;
 50637; 50639; 50641; 50642; 50643; 50644; 50649; 50654;
 50668; 50673; 50674; 50690; 50833; 47425; 47428; 47427;
 47429; 47431; 47433; 47435; 47436; 47437; 27840; 27841;
 27842; 27843; 27844; 27845; 27846; 27847; 27848; 27849;
 27850; 27851; 27852; 27853; 27854; 27855; 27856; 27857;
 27858; 27859; 27860; 27861; 27862; 27863; 27864; 27865;
 27866; 27867; 27868; 27869; 27870; 27871; 27872; 27873;
 27874; 47439; 47441; 47443; 47444; 47445; 47446; 47451;
 47456; 47470; 47475; 47476; 47492; 47661; 46570; 46573;
 46572; 46574; 46576; 46578; 46580; 46581; 46582; 28097;
 28098; 46584; 46586; 46588; 46589; 46590; 46591; 46596;
 46601; 46615; 46620; 46621; 46637; 46782; 44650; 44653;
 44652; 44654; 44656; 44658; 44660; 44661; 44662; 28759;
 28760; 28761; 44664; 44666; 44668; 44669; 44670; 44671;
 44676; 44681; 44695; 44700; 44701; 44717; 44858; 44160;
 44163; 44162; 44164; 44166; 44168; 44170; 44171; 44172;
 28984; 28985; 28986; 44174; 44176; 44178; 44179; 44180;
 44181; 44186; 44191; 44205; 44210; 44211; 44227; 44367;
 40448; 40451; 40450; 40452; 40454; 40456; 40458; 40459;
 40460; 29209; 29210; 29211; 40462; 40464; 40466; 40467;
 40468; 40469; 40474; 40479; 40493; 40498; 40499; 40515;
 40655; 39958; 39961; 39960; 39962; 39964; 39966; 39968;
 39969; 39970; 29434; 29435; 29436; 39972; 39974; 39976;
 39977; 39978; 39979; 39984; 39989; 40003; 40008; 40009;
 40025; 40165; 39465; 39468; 39467; 39469; 39471; 39473;
 39475; 39476; 39477; 29659; 29660; 29661; 39479; 39481;
 39483; 39484; 39485; 39486; 39491; 39496; 39510; 39515;
 39516; 39532; 39675; 38972; 38975; 38974; 38976; 38978;
 38980; 38982; 38983; 38984; 29884; 29885; 29886; 38986;
 38988; 38990; 38991; 38992; 38993; 38998; 39003; 39017;
 39022; 39023; 39039; 39182; 38475; 38478; 38477; 38479;
 38481; 38483; 38485; 38486; 38487; 30109; 30110; 30111;
 38489; 38491; 38493; 38494; 38495; 38496; 38501; 38506;
 38520; 38525; 38526; 38542; 38687; 38688; 38689; 39183;
 39676; 40166; 40656; 44368; 44859; 46783; 47662; 50834;
 51685; 63891; 63892; 74882; 74883; 74884; 74888; 74889;
 74890; 74894; 74895; 74896; 54805; 74907; 74908; 74909;
 55793; 28322; 28324; 28326; 28328; 28330; 28332; 28334;
 28336; 28338; 28340; 28342; 28347; 28352; 28357; 28362;
 28367; 28372; 28377; 28382; 28387; 28392; 28397; 28402;
 28407; 28411; 28415; 28420; 28426; 28434; 28442; 28446;
 28457; 28466; 28480; 28484; 28492; 28500; 28504; 28509;
 28514; 28519; 28524; 28529; 28531; 28533; 28535; 28537;
 28538; 28540; 28542; 28544; 28546; 28548; 28553; 28558;
 28563; 28568; 28573; 28578; 28583; 28588; 28593; 28598;
 28600; 28602; 28604; 28606; 28608; 28610; 28612; 28614;
 28616; 28617; 28618; 28619; 28621; 28623; 28625; 28627;
 28629; 28630; 28631; 28632; 28633; 28634; 28635; 28637;
 28638; 28639; 28640; 28641; 28642; 28643; 28644; 28645;
 28646; 28647; 28648; 28649; 28650; 28651; 28652; 28653;
 28654; 28655; 28656; 28657; 28658; 28659; 28660; 28661;
 28662; 28663; 28664; 28665; 28666; 28667; 28668; 28669;
 28670; 28671; 28672; 28673; 28674; 28675; 28676; 28677;
 28678; 28679; 28680; 28681; 28682; 28683; 28684; 28685;
 28686; 28687; 28688; 28689; 28690; 28691; 28692; 28693;
 28694; 28695; 28696; 28697; 28698; 28699; 28700; 28701;
 28702; 28703; 28704; 28705; 28706; 28707; 28708; 28709;
 28710; 28711; 28712; 28713; 28714; 28715; 28716; 28717;
 28718; 28719; 28720; 28721; 28722; 28723; 28724; 28725;
 28726; 55794; 55795; 55796; 74910; 74911; 74912; 74914;
 74915; 74916; 57004; 57005; 57006; 74917; 74918; 74919;
 74921; 74922; 74923; 57014; 74924; 74925; 74926; 74928;
 74929; 74930; 58222; 58223; 58224; 58225; 74931; 74932;
 74933; 74935; 74936; 74937; 59433; 59434; 59435; 74938;
 74939; 74940; 74842; 74843; 74844; 74846; 74845; 74847;
 74848; 19937; 19723; 19777; 19778; 19721; 19780; 19781;
 19782; 19768; 19784; 19785; 19786; 19762; 19788; 19789;
 19790; 19690; 19792; 19793; 19794; 19729; 19796; 19797;
 19798; 19686; 19800; 19801; 19802; 19692; 19804; 19805;
 19806; 19742; 19808; 19809; 19810; 19736; 19812; 19813;
 19814; 19722; 19816; 19817; 19818; 19820; 19821; 19822;
 19593; 19713; 19592; 19714; 19715; 19591; 19716; 19717;
 19590; 19708; 19589; 19709; 19710; 19588; 19711; 19712;
 19718; 19587; 19702; 19586; 19703; 19704; 19585; 19705;
 19706; 19584; 19697; 19583; 19698; 19699; 19582; 19700;
 19701; 19707; 19719; 19824; 19825; 19826; 19650; 19828;
 19829; 19830; 19734; 19832; 19833; 19834; 19732; 19836;
 19837; 19838; 19673; 19840; 19841; 19842; 19772; 19844;
 19845; 19846; 19696; 19848; 19849; 19850; 19728; 19852;
 19853; 19854; 19726; 19856; 19857; 19858; 19671; 19860;
 19861; 19862; 19766; 19864; 19865; 19866; 19752; 19753;
 19750; 19751; 19754; 19747; 19748; 19745; 19746; 19749;
 19755; 19756; 19868; 19869; 19870; 19675; 19872; 19873;
 19874; 19764; 19876; 19877; 19878; 19730; 19880; 19881;
 19882; 19770; 19884; 19885; 19886; 19724; 19888; 19889;
 19890; 19760; 19892; 19893; 19894; 19738; 19896; 19897;
 19898; 19725; 19900; 19901; 19902; 19740; 19904; 19905;
 19906; 19744; 19908; 19909; 19910; 19688; 19912; 19913;
 19914; 19758; 19916; 19917; 19918; 19694; 19920; 19921;
 19922; 19923; 19924; 19925; 19938; 19943; 19926; 19927;
 19939; 19944; 19774; 19775; 19940; 19945; 19928; 19941;
 19946; 19929; 19930; 19942; 19947; 19948; 19695; 20121;
 20122; 20123; 20124; 20427; 20424; 20428; 20432; 20429;
 20433; 20434; 20438; 20435; 20439; 20440; 37899; 63818;
 63819; 63820; 63821; 63822; 63823; 63825; 63826; 63827;
 63828; 63829; 63830; 63832; 63833; 63834; 63835; 63836;
 63837; 63839; 63840; 63841; 63842; 63843; 63844; 63846;
 63847; 63848; 63849; 63850; 63851; 63807; 63808; 63809;
 63811; 63810; 63812; 63813; 32493; 32642; 32643; 32624;
 32625; 32603; 32604; 32582; 32583; 32561; 32562; 32538;
 32539; 32515; 32516; 32494; 32495; 63883; 63884; 63885;
 63902; 63903; 63904; 20469; 20466; 20470; 19743; 20235;
 20236; 20237; 20238; 22485; 22812; 23458; 93847; 94474;
 92996; 93317; 92660; 74857; 74863; 74869; 63889; 63892;
 74873; 74874; 74875; 74876; 74877; 74878; 74884; 74890;
 74896; 74900; 74901; 74902; 74903; 74904; 74905; 74912;
 74919; 74926; 74933; 74940; 74848; 91292; 54805; 74849;
 74941; 74942; 74943; 74944; 74945; 74946; 74947; 74948;
 74949; 74950; 74951; 74952; 74953; 74954; 74955; 74956;
 74957; 74958; 74959; 74960; 74961; 74962; 74963; 74964;
 74965; 74966; 74967; 74968; 74969; 74970; 74971; 74972;
 74973; 88792; 90743; 91995; 90121; 90122; 90123; 92349;
 89390; 20124; 20125; 20440; 20443; 20461; 21394; 21411;
 21491; 22073; 22599; 23245; 93634; 94261; 92783; 93104;
 92447; 63823; 63830; 63837; 63844; 63851; 63813; 91079;
 37899; 32643; 37900; 37939; 32625; 38048; 38092; 32604;
 38098; 38102; 38114; 32583; 38120; 38124; 38134; 32562;
 38140; 38144; 38154; 32539; 38160; 38164; 38174; 32516;
 38180; 38184; 38194; 32495; 38200; 38204; 38214; 63814;
 63852; 63853; 63854; 63855; 63856; 63857; 63858; 63859;
 63860; 63861; 63862; 63863; 63864; 63865; 63866; 63867;
 63868; 63869; 63870; 63871; 63872; 63873; 63874; 63875;
 63876; 63877; 63878; 63885; 63889; 63892; 63893; 63894;
 63895; 63896; 63897; 63904; 63908; 63909; 63910; 63911;
 63912; 63913; 63914; 63915; 63916; 63917; 63918; 88579;
 90530; 91967; 89482; 89483; 89484; 92136; 89177; 20470;
 20440; 20238; 20239; 20442; 20460; 20487; 21399; 21422;
 21494].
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

Definition stval_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76666%num))).
Lemma stval_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76569%num) 64 (76043%num) 19655 22847 stval_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stval_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76569%num)).
Lemma stval_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76570%num) 64 (76043%num) 21606 22900 stval_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stval_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11621%num)) (@Eref VarOrder.T (11620%num))).
Lemma stval_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11071%num) 64 (10445%num) 89121 91012 stval_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtval_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76689%num))).
Lemma mtval_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76579%num) 64 (76043%num) 19518 22822 mtval_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtval_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76579%num)).
Lemma mtval_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76580%num) 64 (76043%num) 21601 22895 mtval_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtval_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12047%num)) (@Eref VarOrder.T (12046%num))).
Lemma mtval_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11497%num) 64 (10445%num) 88908 90799 mtval_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortValueBindings.

Module CSRPortValueStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition stval_zero (s : Store.t) :=
 Store.acc (76569%num) s = zeros 64 /\ Store.acc (76570%num) s = zeros 64 /\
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
 Store.acc (76579%num) s = zeros 64 /\ Store.acc (76580%num) s = zeros 64 /\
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
