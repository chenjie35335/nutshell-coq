From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortWrites CSRPortAdvance CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortConfigEdges CSRPortLocal.
Module CSRPortConfigSourceCones.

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

Definition pmpcfg3_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_19931;
 lo_module_0_stmt_19937;
 lo_module_0_stmt_19932;
 lo_module_0_stmt_19925;
 lo_module_0_stmt_19938;
 lo_module_0_stmt_19943;
 lo_module_0_stmt_19933;
 lo_module_0_stmt_19926;
 lo_module_0_stmt_19927;
 lo_module_0_stmt_19939;
 lo_module_0_stmt_19944;
 lo_module_0_stmt_19934;
 lo_module_0_stmt_19774;
 lo_module_0_stmt_19775;
 lo_module_0_stmt_19940;
 lo_module_0_stmt_19945;
 lo_module_0_stmt_19935;
 lo_module_0_stmt_19928;
 lo_module_0_stmt_19941;
 lo_module_0_stmt_19946;
 lo_module_0_stmt_19936;
 lo_module_0_stmt_19929;
 lo_module_0_stmt_19930;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_19947;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_55794;
 lo_module_0_stmt_55795;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_57005;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_58223;
 lo_module_0_stmt_58224;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_59434;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_26483;
 lo_module_0_stmt_26484;
 lo_module_0_stmt_26486;
 lo_module_0_stmt_26487;
 lo_module_0_stmt_26489;
 lo_module_0_stmt_26490;
 lo_module_0_stmt_26492;
 lo_module_0_stmt_26493;
 lo_module_0_stmt_26495;
 lo_module_0_stmt_26496;
 lo_module_0_stmt_26498;
 lo_module_0_stmt_26499;
 lo_module_0_stmt_68285;
 lo_module_0_stmt_68282;
 lo_module_0_stmt_68283;
 lo_module_0_stmt_68284;
 lo_module_0_stmt_68286;
 lo_module_0_stmt_68287;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_68292;
 lo_module_0_stmt_68289;
 lo_module_0_stmt_68290;
 lo_module_0_stmt_68291;
 lo_module_0_stmt_68293;
 lo_module_0_stmt_68294;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_68299;
 lo_module_0_stmt_68296;
 lo_module_0_stmt_68297;
 lo_module_0_stmt_68298;
 lo_module_0_stmt_68300;
 lo_module_0_stmt_68301;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_68306;
 lo_module_0_stmt_68303;
 lo_module_0_stmt_68304;
 lo_module_0_stmt_68305;
 lo_module_0_stmt_68307;
 lo_module_0_stmt_68308;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_68313;
 lo_module_0_stmt_68310;
 lo_module_0_stmt_68311;
 lo_module_0_stmt_68312;
 lo_module_0_stmt_68314;
 lo_module_0_stmt_68315;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_68274;
 lo_module_0_stmt_68271;
 lo_module_0_stmt_68272;
 lo_module_0_stmt_68273;
 lo_module_0_stmt_68276;
 lo_module_0_stmt_68277;
 lo_module_0_stmt_68275;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19763;
 lo_module_0_stmt_20194;
 lo_module_0_stmt_20195;
 lo_module_0_stmt_20193;
 lo_module_0_stmt_20196;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20192;
 lo_module_0_stmt_20191;
 lo_module_0_stmt_68281;
 lo_module_0_stmt_68288;
 lo_module_0_stmt_68295;
 lo_module_0_stmt_68302;
 lo_module_0_stmt_68309;
 lo_module_0_stmt_68269].
Definition pmpcfg3_widths : seq (VarOrder.T * nat) := [::
 ((76039%num), 64);
 ((76035%num), 64);
 ((76944%num), 64);
 ((30773%num), 64);
 ((49028%num), 64);
 ((47823%num), 64);
 ((46612%num), 64);
 ((45407%num), 64);
 ((76037%num), 7);
 ((78898%num), 12);
 ((19671%num), 12);
 ((26367%num), 5);
 ((19145%num), 32);
 ((79019%num), 1);
 ((76557%num), 64);
 ((21304%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((37170%num), 64);
 ((78921%num), 64)].
Definition pmpcfg2_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_68208;
 lo_module_0_stmt_68205;
 lo_module_0_stmt_68206;
 lo_module_0_stmt_68207;
 lo_module_0_stmt_68209;
 lo_module_0_stmt_68210;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_68215;
 lo_module_0_stmt_68212;
 lo_module_0_stmt_68213;
 lo_module_0_stmt_68214;
 lo_module_0_stmt_68216;
 lo_module_0_stmt_68217;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_68222;
 lo_module_0_stmt_68219;
 lo_module_0_stmt_68220;
 lo_module_0_stmt_68221;
 lo_module_0_stmt_68223;
 lo_module_0_stmt_68224;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_68229;
 lo_module_0_stmt_68226;
 lo_module_0_stmt_68227;
 lo_module_0_stmt_68228;
 lo_module_0_stmt_68230;
 lo_module_0_stmt_68231;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_68236;
 lo_module_0_stmt_68233;
 lo_module_0_stmt_68234;
 lo_module_0_stmt_68235;
 lo_module_0_stmt_68237;
 lo_module_0_stmt_68238;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_68197;
 lo_module_0_stmt_68194;
 lo_module_0_stmt_68195;
 lo_module_0_stmt_68196;
 lo_module_0_stmt_68199;
 lo_module_0_stmt_68200;
 lo_module_0_stmt_68198;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19761;
 lo_module_0_stmt_20001;
 lo_module_0_stmt_20002;
 lo_module_0_stmt_20000;
 lo_module_0_stmt_20003;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_19999;
 lo_module_0_stmt_19998;
 lo_module_0_stmt_68204;
 lo_module_0_stmt_68211;
 lo_module_0_stmt_68218;
 lo_module_0_stmt_68225;
 lo_module_0_stmt_68232;
 lo_module_0_stmt_68192].
Definition pmpcfg2_widths : seq (VarOrder.T * nat) := [::
 ((76559%num), 64);
 ((21307%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((37241%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition stvec_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74382;
 lo_module_0_stmt_74379;
 lo_module_0_stmt_74380;
 lo_module_0_stmt_74381;
 lo_module_0_stmt_74383;
 lo_module_0_stmt_74384;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_74389;
 lo_module_0_stmt_74386;
 lo_module_0_stmt_74387;
 lo_module_0_stmt_74388;
 lo_module_0_stmt_74390;
 lo_module_0_stmt_74391;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_74396;
 lo_module_0_stmt_74393;
 lo_module_0_stmt_74394;
 lo_module_0_stmt_74395;
 lo_module_0_stmt_74397;
 lo_module_0_stmt_74398;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_74403;
 lo_module_0_stmt_74400;
 lo_module_0_stmt_74401;
 lo_module_0_stmt_74402;
 lo_module_0_stmt_74404;
 lo_module_0_stmt_74405;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_74410;
 lo_module_0_stmt_74407;
 lo_module_0_stmt_74408;
 lo_module_0_stmt_74409;
 lo_module_0_stmt_74411;
 lo_module_0_stmt_74412;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_74371;
 lo_module_0_stmt_74368;
 lo_module_0_stmt_74369;
 lo_module_0_stmt_74370;
 lo_module_0_stmt_74373;
 lo_module_0_stmt_74374;
 lo_module_0_stmt_74372;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19685;
 lo_module_0_stmt_20022;
 lo_module_0_stmt_20023;
 lo_module_0_stmt_20021;
 lo_module_0_stmt_20024;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20020;
 lo_module_0_stmt_20019;
 lo_module_0_stmt_74378;
 lo_module_0_stmt_74385;
 lo_module_0_stmt_74392;
 lo_module_0_stmt_74399;
 lo_module_0_stmt_74406;
 lo_module_0_stmt_74366].
Definition stvec_widths : seq (VarOrder.T * nat) := [::
 ((76573%num), 64);
 ((19460%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31543%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition scounteren_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74459;
 lo_module_0_stmt_74456;
 lo_module_0_stmt_74457;
 lo_module_0_stmt_74458;
 lo_module_0_stmt_74460;
 lo_module_0_stmt_74461;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_74466;
 lo_module_0_stmt_74463;
 lo_module_0_stmt_74464;
 lo_module_0_stmt_74465;
 lo_module_0_stmt_74467;
 lo_module_0_stmt_74468;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_74473;
 lo_module_0_stmt_74470;
 lo_module_0_stmt_74471;
 lo_module_0_stmt_74472;
 lo_module_0_stmt_74474;
 lo_module_0_stmt_74475;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_74480;
 lo_module_0_stmt_74477;
 lo_module_0_stmt_74478;
 lo_module_0_stmt_74479;
 lo_module_0_stmt_74481;
 lo_module_0_stmt_74482;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_74487;
 lo_module_0_stmt_74484;
 lo_module_0_stmt_74485;
 lo_module_0_stmt_74486;
 lo_module_0_stmt_74488;
 lo_module_0_stmt_74489;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_74448;
 lo_module_0_stmt_74445;
 lo_module_0_stmt_74446;
 lo_module_0_stmt_74447;
 lo_module_0_stmt_74450;
 lo_module_0_stmt_74451;
 lo_module_0_stmt_74449;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19687;
 lo_module_0_stmt_20243;
 lo_module_0_stmt_20244;
 lo_module_0_stmt_20242;
 lo_module_0_stmt_20245;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20241;
 lo_module_0_stmt_20240;
 lo_module_0_stmt_74455;
 lo_module_0_stmt_74462;
 lo_module_0_stmt_74469;
 lo_module_0_stmt_74476;
 lo_module_0_stmt_74483;
 lo_module_0_stmt_74443].
Definition scounteren_widths : seq (VarOrder.T * nat) := [::
 ((76577%num), 64);
 ((21053%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31472%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
End CSRPortConfigSourceCones.

Module CSRPortConfigSourceCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11083%num); (11084%num); (11085%num); (11086%num); (11481%num); (11482%num); (11483%num); (11484%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11611%num); (75992%num); (76035%num); (76037%num); (76039%num); (76041%num); (76549%num); (76551%num);
 (76553%num); (76555%num); (76557%num); (76558%num); (76559%num); (76560%num); (76561%num); (76563%num);
 (76565%num); (76567%num); (76569%num); (76571%num); (76573%num); (76574%num); (76575%num); (76577%num);
 (76578%num); (76579%num); (76581%num); (76583%num); (76585%num); (76589%num); (76591%num); (76593%num);
 (76595%num); (76597%num); (76599%num); (76601%num); (76603%num); (76605%num); (76607%num); (76609%num);
 (76652%num); (76654%num); (76656%num); (76658%num)].
Definition regs : seq VarOrder.T := [::
 (76557%num); (76558%num); (76559%num); (76560%num); (76573%num); (76574%num); (76577%num); (76578%num);
 (11481%num); (11483%num); (11085%num); (11083%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_19723; lo_module_0_stmt_19777; lo_module_0_stmt_19778; lo_module_0_stmt_19721; lo_module_0_stmt_19780; lo_module_0_stmt_19781; lo_module_0_stmt_19782; lo_module_0_stmt_19768;
 lo_module_0_stmt_19784; lo_module_0_stmt_19785; lo_module_0_stmt_19786; lo_module_0_stmt_19762; lo_module_0_stmt_19788; lo_module_0_stmt_19789; lo_module_0_stmt_19790; lo_module_0_stmt_19690;
 lo_module_0_stmt_19792; lo_module_0_stmt_19793; lo_module_0_stmt_19794; lo_module_0_stmt_19729; lo_module_0_stmt_19796; lo_module_0_stmt_19797; lo_module_0_stmt_19798; lo_module_0_stmt_19686;
 lo_module_0_stmt_19800; lo_module_0_stmt_19801; lo_module_0_stmt_19802; lo_module_0_stmt_19692; lo_module_0_stmt_19804; lo_module_0_stmt_19805; lo_module_0_stmt_19806; lo_module_0_stmt_19742;
 lo_module_0_stmt_19808; lo_module_0_stmt_19809; lo_module_0_stmt_19810; lo_module_0_stmt_19736; lo_module_0_stmt_19812; lo_module_0_stmt_19813; lo_module_0_stmt_19814; lo_module_0_stmt_19722;
 lo_module_0_stmt_19816; lo_module_0_stmt_19817; lo_module_0_stmt_19818; lo_module_0_stmt_19820; lo_module_0_stmt_19821; lo_module_0_stmt_19822; lo_module_0_stmt_19593; lo_module_0_stmt_19713;
 lo_module_0_stmt_19592; lo_module_0_stmt_19714; lo_module_0_stmt_19715; lo_module_0_stmt_19591; lo_module_0_stmt_19716; lo_module_0_stmt_19717; lo_module_0_stmt_19590; lo_module_0_stmt_19708;
 lo_module_0_stmt_19589; lo_module_0_stmt_19709; lo_module_0_stmt_19710; lo_module_0_stmt_19588; lo_module_0_stmt_19711; lo_module_0_stmt_19712; lo_module_0_stmt_19718; lo_module_0_stmt_19587;
 lo_module_0_stmt_19702; lo_module_0_stmt_19586; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19585; lo_module_0_stmt_19705; lo_module_0_stmt_19706; lo_module_0_stmt_19584;
 lo_module_0_stmt_19697; lo_module_0_stmt_19583; lo_module_0_stmt_19698; lo_module_0_stmt_19699; lo_module_0_stmt_19582; lo_module_0_stmt_19700; lo_module_0_stmt_19701; lo_module_0_stmt_19707;
 lo_module_0_stmt_19719; lo_module_0_stmt_19824; lo_module_0_stmt_19825; lo_module_0_stmt_19826; lo_module_0_stmt_19650; lo_module_0_stmt_19828; lo_module_0_stmt_19829; lo_module_0_stmt_19830;
 lo_module_0_stmt_19734; lo_module_0_stmt_19832; lo_module_0_stmt_19833; lo_module_0_stmt_19834; lo_module_0_stmt_19732; lo_module_0_stmt_19836; lo_module_0_stmt_19837; lo_module_0_stmt_19838;
 lo_module_0_stmt_19673; lo_module_0_stmt_19840; lo_module_0_stmt_19841; lo_module_0_stmt_19842; lo_module_0_stmt_19772; lo_module_0_stmt_19844; lo_module_0_stmt_19845; lo_module_0_stmt_19846;
 lo_module_0_stmt_19696; lo_module_0_stmt_19848; lo_module_0_stmt_19849; lo_module_0_stmt_19850; lo_module_0_stmt_19728; lo_module_0_stmt_19852; lo_module_0_stmt_19853; lo_module_0_stmt_19854;
 lo_module_0_stmt_19726; lo_module_0_stmt_19856; lo_module_0_stmt_19857; lo_module_0_stmt_19858; lo_module_0_stmt_19671; lo_module_0_stmt_19860; lo_module_0_stmt_19861; lo_module_0_stmt_19862;
 lo_module_0_stmt_19766; lo_module_0_stmt_19864; lo_module_0_stmt_19865; lo_module_0_stmt_19866; lo_module_0_stmt_19752; lo_module_0_stmt_19753; lo_module_0_stmt_19750; lo_module_0_stmt_19751;
 lo_module_0_stmt_19754; lo_module_0_stmt_19747; lo_module_0_stmt_19748; lo_module_0_stmt_19745; lo_module_0_stmt_19746; lo_module_0_stmt_19749; lo_module_0_stmt_19755; lo_module_0_stmt_19756;
 lo_module_0_stmt_19868; lo_module_0_stmt_19869; lo_module_0_stmt_19870; lo_module_0_stmt_19675; lo_module_0_stmt_19872; lo_module_0_stmt_19873; lo_module_0_stmt_19874; lo_module_0_stmt_19764;
 lo_module_0_stmt_19876; lo_module_0_stmt_19877; lo_module_0_stmt_19878; lo_module_0_stmt_19730; lo_module_0_stmt_19880; lo_module_0_stmt_19881; lo_module_0_stmt_19882; lo_module_0_stmt_19770;
 lo_module_0_stmt_19884; lo_module_0_stmt_19885; lo_module_0_stmt_19886; lo_module_0_stmt_19724; lo_module_0_stmt_19888; lo_module_0_stmt_19889; lo_module_0_stmt_19890; lo_module_0_stmt_19760;
 lo_module_0_stmt_19892; lo_module_0_stmt_19893; lo_module_0_stmt_19894; lo_module_0_stmt_19738; lo_module_0_stmt_19896; lo_module_0_stmt_19897; lo_module_0_stmt_19898; lo_module_0_stmt_19725;
 lo_module_0_stmt_19900; lo_module_0_stmt_19901; lo_module_0_stmt_19902; lo_module_0_stmt_19740; lo_module_0_stmt_19904; lo_module_0_stmt_19905; lo_module_0_stmt_19906; lo_module_0_stmt_19744;
 lo_module_0_stmt_19908; lo_module_0_stmt_19909; lo_module_0_stmt_19910; lo_module_0_stmt_19688; lo_module_0_stmt_19912; lo_module_0_stmt_19913; lo_module_0_stmt_19914; lo_module_0_stmt_19758;
 lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19694; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19922; lo_module_0_stmt_19923;
 lo_module_0_stmt_19924; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421;
 lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429;
 lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437;
 lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445;
 lo_module_0_stmt_26446; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733;
 lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741;
 lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749;
 lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757;
 lo_module_0_stmt_28758; lo_module_0_stmt_55793; lo_module_0_stmt_57004; lo_module_0_stmt_58222; lo_module_0_stmt_59433; lo_module_0_stmt_19773; lo_module_0_stmt_32800; lo_module_0_stmt_32801;
 lo_module_0_stmt_32802; lo_module_0_stmt_32803; lo_module_0_stmt_32804; lo_module_0_stmt_32805; lo_module_0_stmt_32806; lo_module_0_stmt_32807; lo_module_0_stmt_32808; lo_module_0_stmt_32809;
 lo_module_0_stmt_32810; lo_module_0_stmt_32811; lo_module_0_stmt_32812; lo_module_0_stmt_32813; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328;
 lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347;
 lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387;
 lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426;
 lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484; lo_module_0_stmt_28492;
 lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524; lo_module_0_stmt_28529; lo_module_0_stmt_28531;
 lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546;
 lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583;
 lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608;
 lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621;
 lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633;
 lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642;
 lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650;
 lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658;
 lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666;
 lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674;
 lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682;
 lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690;
 lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698;
 lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706;
 lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714;
 lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722;
 lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_26307; lo_module_0_stmt_26308; lo_module_0_stmt_26309; lo_module_0_stmt_19962;
 lo_module_0_stmt_19963; lo_module_0_stmt_19964; lo_module_0_stmt_19952; lo_module_0_stmt_19953; lo_module_0_stmt_19954; lo_module_0_stmt_19958; lo_module_0_stmt_19959; lo_module_0_stmt_19960;
 lo_module_0_stmt_19961; lo_module_0_stmt_19965; lo_module_0_stmt_19966; lo_module_0_stmt_19967; lo_module_0_stmt_19968; lo_module_0_stmt_19969; lo_module_0_stmt_19970; lo_module_0_stmt_19976;
 lo_module_0_stmt_19977; lo_module_0_stmt_19978; lo_module_0_stmt_19971; lo_module_0_stmt_19972; lo_module_0_stmt_19973; lo_module_0_stmt_19974; lo_module_0_stmt_19975; lo_module_0_stmt_19979;
 lo_module_0_stmt_19980; lo_module_0_stmt_19981; lo_module_0_stmt_19982; lo_module_0_stmt_19983; lo_module_0_stmt_54983; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796;
 lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_57014; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_59434; lo_module_0_stmt_59435;
 lo_module_0_stmt_68275; lo_module_0_stmt_19937; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939;
 lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946;
 lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_54985; lo_module_0_stmt_68198; lo_module_0_stmt_54818;
 lo_module_0_stmt_74372; lo_module_0_stmt_54816; lo_module_0_stmt_74449].
Definition positions : seq nat := [::
 19723; 19777; 19778; 19721; 19780; 19781; 19782; 19768;
 19784; 19785; 19786; 19762; 19788; 19789; 19790; 19690;
 19792; 19793; 19794; 19729; 19796; 19797; 19798; 19686;
 19800; 19801; 19802; 19692; 19804; 19805; 19806; 19742;
 19808; 19809; 19810; 19736; 19812; 19813; 19814; 19722;
 19816; 19817; 19818; 19820; 19821; 19822; 19593; 19713;
 19592; 19714; 19715; 19591; 19716; 19717; 19590; 19708;
 19589; 19709; 19710; 19588; 19711; 19712; 19718; 19587;
 19702; 19586; 19703; 19704; 19585; 19705; 19706; 19584;
 19697; 19583; 19698; 19699; 19582; 19700; 19701; 19707;
 19719; 19824; 19825; 19826; 19650; 19828; 19829; 19830;
 19734; 19832; 19833; 19834; 19732; 19836; 19837; 19838;
 19673; 19840; 19841; 19842; 19772; 19844; 19845; 19846;
 19696; 19848; 19849; 19850; 19728; 19852; 19853; 19854;
 19726; 19856; 19857; 19858; 19671; 19860; 19861; 19862;
 19766; 19864; 19865; 19866; 19752; 19753; 19750; 19751;
 19754; 19747; 19748; 19745; 19746; 19749; 19755; 19756;
 19868; 19869; 19870; 19675; 19872; 19873; 19874; 19764;
 19876; 19877; 19878; 19730; 19880; 19881; 19882; 19770;
 19884; 19885; 19886; 19724; 19888; 19889; 19890; 19760;
 19892; 19893; 19894; 19738; 19896; 19897; 19898; 19725;
 19900; 19901; 19902; 19740; 19904; 19905; 19906; 19744;
 19908; 19909; 19910; 19688; 19912; 19913; 19914; 19758;
 19916; 19917; 19918; 19694; 19920; 19921; 19922; 19923;
 19924; 26415; 26416; 26417; 26418; 26419; 26420; 26421;
 26422; 26423; 26424; 26425; 26426; 26427; 26428; 26429;
 26430; 26431; 26432; 26433; 26434; 26435; 26436; 26437;
 26438; 26439; 26440; 26441; 26442; 26443; 26444; 26445;
 26446; 28727; 28728; 28729; 28730; 28731; 28732; 28733;
 28734; 28735; 28736; 28737; 28738; 28739; 28740; 28741;
 28742; 28743; 28744; 28745; 28746; 28747; 28748; 28749;
 28750; 28751; 28752; 28753; 28754; 28755; 28756; 28757;
 28758; 55793; 57004; 58222; 59433; 19773; 32800; 32801;
 32802; 32803; 32804; 32805; 32806; 32807; 32808; 32809;
 32810; 32811; 32812; 32813; 28322; 28324; 28326; 28328;
 28330; 28332; 28334; 28336; 28338; 28340; 28342; 28347;
 28352; 28357; 28362; 28367; 28372; 28377; 28382; 28387;
 28392; 28397; 28402; 28407; 28411; 28415; 28420; 28426;
 28434; 28442; 28446; 28457; 28466; 28480; 28484; 28492;
 28500; 28504; 28509; 28514; 28519; 28524; 28529; 28531;
 28533; 28535; 28537; 28538; 28540; 28542; 28544; 28546;
 28548; 28553; 28558; 28563; 28568; 28573; 28578; 28583;
 28588; 28593; 28598; 28600; 28602; 28604; 28606; 28608;
 28610; 28612; 28614; 28616; 28617; 28618; 28619; 28621;
 28623; 28625; 28627; 28629; 28630; 28631; 28632; 28633;
 28634; 28635; 28637; 28638; 28639; 28640; 28641; 28642;
 28643; 28644; 28645; 28646; 28647; 28648; 28649; 28650;
 28651; 28652; 28653; 28654; 28655; 28656; 28657; 28658;
 28659; 28660; 28661; 28662; 28663; 28664; 28665; 28666;
 28667; 28668; 28669; 28670; 28671; 28672; 28673; 28674;
 28675; 28676; 28677; 28678; 28679; 28680; 28681; 28682;
 28683; 28684; 28685; 28686; 28687; 28688; 28689; 28690;
 28691; 28692; 28693; 28694; 28695; 28696; 28697; 28698;
 28699; 28700; 28701; 28702; 28703; 28704; 28705; 28706;
 28707; 28708; 28709; 28710; 28711; 28712; 28713; 28714;
 28715; 28716; 28717; 28718; 28719; 28720; 28721; 28722;
 28723; 28724; 28725; 28726; 26307; 26308; 26309; 19962;
 19963; 19964; 19952; 19953; 19954; 19958; 19959; 19960;
 19961; 19965; 19966; 19967; 19968; 19969; 19970; 19976;
 19977; 19978; 19971; 19972; 19973; 19974; 19975; 19979;
 19980; 19981; 19982; 19983; 54983; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 68275; 19937; 19925; 19938; 19943; 19926; 19927; 19939;
 19944; 19774; 19775; 19940; 19945; 19928; 19941; 19946;
 19929; 19930; 19942; 19947; 19948; 54985; 68198; 54818;
 74372; 54816; 74449; 19931; 19937; 19932; 19925; 19938;
 19943; 19933; 19926; 19927; 19939; 19944; 19934; 19774;
 19775; 19940; 19945; 19935; 19928; 19941; 19946; 19936;
 19929; 19930; 19942; 19947; 19948; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 26483; 26484; 26486; 26487; 26489; 26490; 26492; 26493;
 26495; 26496; 26498; 26499; 68285; 68282; 68283; 68284;
 68286; 68287; 55796; 68292; 68289; 68290; 68291; 68293;
 68294; 57006; 68299; 68296; 68297; 68298; 68300; 68301;
 57014; 68306; 68303; 68304; 68305; 68307; 68308; 58225;
 68313; 68310; 68311; 68312; 68314; 68315; 59435; 68274;
 68271; 68272; 68273; 68276; 68277; 68275; 28758; 19763;
 20194; 20195; 20193; 20196; 19948; 20192; 20191; 68281;
 68288; 68295; 68302; 68309; 68269; 68208; 68205; 68206;
 68207; 68209; 68210; 55796; 68215; 68212; 68213; 68214;
 68216; 68217; 57006; 68222; 68219; 68220; 68221; 68223;
 68224; 57014; 68229; 68226; 68227; 68228; 68230; 68231;
 58225; 68236; 68233; 68234; 68235; 68237; 68238; 59435;
 68197; 68194; 68195; 68196; 68199; 68200; 68198; 28758;
 19761; 20001; 20002; 20000; 20003; 19948; 19999; 19998;
 68204; 68211; 68218; 68225; 68232; 68192; 74382; 74379;
 74380; 74381; 74383; 74384; 55796; 74389; 74386; 74387;
 74388; 74390; 74391; 57006; 74396; 74393; 74394; 74395;
 74397; 74398; 57014; 74403; 74400; 74401; 74402; 74404;
 74405; 58225; 74410; 74407; 74408; 74409; 74411; 74412;
 59435; 74371; 74368; 74369; 74370; 74373; 74374; 74372;
 28758; 19685; 20022; 20023; 20021; 20024; 19948; 20020;
 20019; 74378; 74385; 74392; 74399; 74406; 74366; 74459;
 74456; 74457; 74458; 74460; 74461; 55796; 74466; 74463;
 74464; 74465; 74467; 74468; 57006; 74473; 74470; 74471;
 74472; 74474; 74475; 57014; 74480; 74477; 74478; 74479;
 74481; 74482; 58225; 74487; 74484; 74485; 74486; 74488;
 74489; 59435; 74448; 74445; 74446; 74447; 74450; 74451;
 74449; 28758; 19687; 20243; 20244; 20242; 20245; 19948;
 20241; 20240; 74455; 74462; 74469; 74476; 74483; 74443].
Definition statements := type_slice ++ CSRPortConfigSourceCones.pmpcfg3_slice ++ CSRPortConfigSourceCones.pmpcfg2_slice ++ CSRPortConfigSourceCones.stvec_slice ++ CSRPortConfigSourceCones.scounteren_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortConfigSourceCones.pmpcfg3_widths ++ CSRPortConfigSourceCones.pmpcfg2_widths ++ CSRPortConfigSourceCones.stvec_widths ++ CSRPortConfigSourceCones.scounteren_widths.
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
End CSRPortConfigSourceCertificate.

Module CSRPortConfigSourceEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortConfigSourceCertificate.type_slice CSRPortConfigSourceCertificate.leaves CSRPortConfigSourceCertificate.required CSRPortConfigSourceCertificate.positions CSRPortConfigSourceCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortConfigSourceCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortConfigSourceCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortConfigSourceCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigSourceCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigSourceCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortConfigSourceCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortConfigSourceCertificate.leaves te CSRPortConfigSourceCertificate.initial ->
 CSRPortConfigSourceCones.widths te CSRPortConfigSourceCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortConfigSourceCertificate.type_slice CSRPortConfigSourceCertificate.leaves CSRPortConfigSourceCertificate.initial Nodes CSRPortConfigSourceCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortConfigSourceCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigSourceCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigSourceCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortConfigSourceCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortConfigSourceCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortConfigSourceCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortConfigSourceCones.widths te CSRPortConfigSourceCertificate.required /\
 CSRPortConfigSourceCones.equations choices phase te s CSRPortConfigSourceCones.pmpcfg3_slice /\
 CSRPortConfigSourceCones.equations choices phase te s CSRPortConfigSourceCones.pmpcfg2_slice /\
 CSRPortConfigSourceCones.equations choices phase te s CSRPortConfigSourceCones.stvec_slice /\
 CSRPortConfigSourceCones.equations choices phase te s CSRPortConfigSourceCones.scounteren_slice.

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
 have All st : List.In st CSRPortConfigSourceCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigSourceCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortConfigSourceCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortConfigSourceCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortConfigSourceCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortConfigSourceCertificate.initial Frame).
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by left.
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. right. apply List.in_or_app. by left.
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. right. apply List.in_or_app. right. apply List.in_or_app. by left.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. right. apply List.in_or_app. right. apply List.in_or_app. by right.
Qed.
Print Assumptions settled.
End CSRPortConfigSourceEvaluation.

Module CSRPortConfigMasks.
Import CSRPortConfigSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.

Definition pmpcfg3_effects (s : Store.t) :=
 (Store.acc (37112%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (37118%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (37123%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (37129%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (37135%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (37166%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79075%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20150%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931))) /\
 (Store.acc (22482%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931))) /\
 (Store.acc (24644%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931))) /\
 (Store.acc (26849%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931))) /\
 (Store.acc (29019%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931))) /\
 (Store.acc (37104%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931))) /\
 (Store.acc (79076%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 931))).
Lemma pmpcfg3_masks choices phase te s :
 equations choices phase te s pmpcfg3_slice -> widths te pmpcfg3_widths ->
 pmpcfg3_effects s.
Proof.
 move=> E T.
 destruct E as [E79278 E].
 destruct E as [E79267 E].
 destruct E as [E79277 E].
 destruct E as [E79276 E].
 destruct E as [E79266 E].
 destruct E as [E79265 E].
 destruct E as [E79275 E].
 destruct E as [E79280 E].
 destruct E as [E79274 E].
 destruct E as [E79264 E].
 destruct E as [E79263 E].
 destruct E as [E79273 E].
 destruct E as [E79466 E].
 destruct E as [E79272 E].
 destruct E as [E79262 E].
 destruct E as [E79261 E].
 destruct E as [E79271 E].
 destruct E as [E79270 E].
 destruct E as [E79260 E].
 destruct E as [E79259 E].
 destruct E as [E79269 E].
 destruct E as [E79279 E].
 destruct E as [E79268 E].
 destruct E as [E79258 E].
 destruct E as [E79257 E].
 destruct E as [E78909 E].
 destruct E as [E49029 E].
 destruct E as [E49027 E].
 destruct E as [E30765 E].
 destruct E as [E47822 E].
 destruct E as [E30761 E].
 destruct E as [E30757 E].
 destruct E as [E46613 E].
 destruct E as [E46611 E].
 destruct E as [E30753 E].
 destruct E as [E45406 E].
 destruct E as [E30749 E].
 destruct E as [E75634 E].
 destruct E as [E19553 E].
 destruct E as [E75633 E].
 destruct E as [E21887 E].
 destruct E as [E75632 E].
 destruct E as [E24051 E].
 destruct E as [E75631 E].
 destruct E as [E26247 E].
 destruct E as [E75630 E].
 destruct E as [E28418 E].
 destruct E as [E75629 E].
 destruct E as [E30588 E].
 destruct E as [E37161 E].
 destruct E as [E37163 E].
 destruct E as [E37162 E].
 destruct E as [E37160 E].
 destruct E as [E37159 E].
 destruct E as [E37112 E].
 destruct E as [_ E].
 destruct E as [E37156 E].
 destruct E as [E37158 E].
 destruct E as [E37157 E].
 destruct E as [E37155 E].
 destruct E as [E37154 E].
 destruct E as [E37118 E].
 destruct E as [_ E].
 destruct E as [E37151 E].
 destruct E as [E37153 E].
 destruct E as [E37152 E].
 destruct E as [E37150 E].
 destruct E as [E37149 E].
 destruct E as [E37123 E].
 destruct E as [_ E].
 destruct E as [E37146 E].
 destruct E as [E37148 E].
 destruct E as [E37147 E].
 destruct E as [E37145 E].
 destruct E as [E37144 E].
 destruct E as [E37129 E].
 destruct E as [_ E].
 destruct E as [E37141 E].
 destruct E as [E37143 E].
 destruct E as [E37142 E].
 destruct E as [E37140 E].
 destruct E as [E37139 E].
 destruct E as [E37135 E].
 destruct E as [_ E].
 destruct E as [E37169 E].
 destruct E as [E37172 E].
 destruct E as [E37171 E].
 destruct E as [E37168 E].
 destruct E as [E37167 E].
 destruct E as [E37166 E].
 destruct E as [E37170 E].
 destruct E as [E30773 E].
 destruct E as [E79068 E].
 destruct E as [E79067 E].
 destruct E as [E79065 E].
 destruct E as [E79066 E].
 destruct E as [E79063 E].
 destruct E as [_ E].
 destruct E as [E79064 E].
 destruct E as [E79069 E].
 destruct E as [E20150 E].
 destruct E as [E22482 E].
 destruct E as [E24644 E].
 destruct E as [E26849 E].
 destruct E as [E29019 E].
 destruct E as [E37104 E].
 destruct T as [T76027 T].
 destruct T as [T76023 T].
 destruct T as [T76932 T].
 destruct T as [T30773 T].
 destruct T as [T49028 T].
 destruct T as [T47823 T].
 destruct T as [T46612 T].
 destruct T as [T45407 T].
 destruct T as [T76025 T].
 destruct T as [T78886 T].
 destruct T as [T19671 T].
 destruct T as [T26367 T].
 destruct T as [T19145 T].
 destruct T as [T79007 T].
 destruct T as [T76545 T].
 destruct T as [T21304 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T37170 T].
 destruct T as [T78909 T].
 have H37161 := full choices phase te s (37161%num) E37161.
 have H37163 := full choices phase te s (37163%num) E37163.
 have H37162 := inverse choices phase te s (37162%num) (37163%num) _ E37162 H37163.
 have H37160 := retained choices phase te s (37160%num) (21304%num) (37162%num) E37160 T21304 H37162.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H37159 := applied choices phase te s (37159%num) (30765%num) (37161%num) E37159 T30765 W30765 H37161.
 have [_ V37112] := join choices phase te s (37112%num) (37160%num) (37159%num) _ _ E37112 H37160 H37159.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V37112.
 have H37156 := full choices phase te s (37156%num) E37156.
 have H37158 := full choices phase te s (37158%num) E37158.
 have H37157 := inverse choices phase te s (37157%num) (37158%num) _ E37157 H37158.
 have H37155 := retained choices phase te s (37155%num) (21304%num) (37157%num) E37155 T21304 H37157.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H37154 := applied choices phase te s (37154%num) (30761%num) (37156%num) E37154 T30761 W30761 H37156.
 have [_ V37118] := join choices phase te s (37118%num) (37155%num) (37154%num) _ _ E37118 H37155 H37154.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V37118.
 have H37151 := full choices phase te s (37151%num) E37151.
 have H37153 := full choices phase te s (37153%num) E37153.
 have H37152 := inverse choices phase te s (37152%num) (37153%num) _ E37152 H37153.
 have H37150 := retained choices phase te s (37150%num) (21304%num) (37152%num) E37150 T21304 H37152.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H37149 := applied choices phase te s (37149%num) (30757%num) (37151%num) E37149 T30757 W30757 H37151.
 have [_ V37123] := join choices phase te s (37123%num) (37150%num) (37149%num) _ _ E37123 H37150 H37149.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V37123.
 have H37146 := full choices phase te s (37146%num) E37146.
 have H37148 := full choices phase te s (37148%num) E37148.
 have H37147 := inverse choices phase te s (37147%num) (37148%num) _ E37147 H37148.
 have H37145 := retained choices phase te s (37145%num) (21304%num) (37147%num) E37145 T21304 H37147.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H37144 := applied choices phase te s (37144%num) (30753%num) (37146%num) E37144 T30753 W30753 H37146.
 have [_ V37129] := join choices phase te s (37129%num) (37145%num) (37144%num) _ _ E37129 H37145 H37144.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V37129.
 have H37141 := full choices phase te s (37141%num) E37141.
 have H37143 := full choices phase te s (37143%num) E37143.
 have H37142 := inverse choices phase te s (37142%num) (37143%num) _ E37142 H37143.
 have H37140 := retained choices phase te s (37140%num) (21304%num) (37142%num) E37140 T21304 H37142.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H37139 := applied choices phase te s (37139%num) (30749%num) (37141%num) E37139 T30749 W30749 H37141.
 have [_ V37135] := join choices phase te s (37135%num) (37140%num) (37139%num) _ _ E37135 H37140 H37139.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V37135.
 have H37169 := full choices phase te s (37169%num) E37169.
 have H37172 := full choices phase te s (37172%num) E37172.
 have H37171 := inverse choices phase te s (37171%num) (37172%num) _ E37171 H37172.
 have H37168 := retained choices phase te s (37168%num) (21304%num) (37171%num) E37168 T21304 H37171.
 have W37170 := node_size choices phase te s (37170%num) _ E37170 T37170.
 have H37167 := applied choices phase te s (37167%num) (37170%num) (37169%num) E37167 T37170 W37170 H37169.
 have [_ V37166] := join choices phase te s (37166%num) (37168%num) (37167%num) _ _ E37166 H37168 H37167.
 rewrite left_id /norm (dut_fit_at_width _ _ W37170) in V37166.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (37170%num) (@Eref VarOrder.T (30773%num)) E37170 Logic.eq_refl.
 change ((Store.acc (37170%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V37166.
 have H79068 := full choices phase te s (79080%num) E79068.
 have H79067 := inverse choices phase te s (79079%num) (79080%num) _ E79067 H79068.
 have H79065 := retained choices phase te s (79077%num) (76557%num) (79079%num) E79065 T76545 H79067.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79066 := applied choices phase te s (79078%num) (78921%num) (79080%num) E79066 T78909 W78909 H79068.
 have [_ V79063] := join choices phase te s (79075%num) (79078%num) (79077%num) _ _ E79063 H79066 H79065.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79063.
 have A79069 := CSRPortDecode.CSRPortDecode.right choices phase te s (79081%num) (78898%num) 12 10 (from_nat 10 931) (Bcomp Beq) E79069 T78886.
 have A20150 := CSRPortDecode.CSRPortDecode.right choices phase te s (20150%num) (19671%num) 12 12 (from_nat 12 931) (Bcomp Beq) E20150 T19671.
 have A22482 := CSRPortDecode.CSRPortDecode.right choices phase te s (22482%num) (19671%num) 12 12 (from_nat 12 931) (Bcomp Beq) E22482 T19671.
 have A24644 := CSRPortDecode.CSRPortDecode.right choices phase te s (24644%num) (19671%num) 12 12 (from_nat 12 931) (Bcomp Beq) E24644 T19671.
 have A26849 := CSRPortDecode.CSRPortDecode.right choices phase te s (26849%num) (19671%num) 12 12 (from_nat 12 931) (Bcomp Beq) E26849 T19671.
 have A29019 := CSRPortDecode.CSRPortDecode.right choices phase te s (29019%num) (19671%num) 12 12 (from_nat 12 931) (Bcomp Beq) E29019 T19671.
 have A37104 := CSRPortDecode.CSRPortDecode.right choices phase te s (37104%num) (19671%num) 12 12 (from_nat 12 931) (Bcomp Beq) E37104 T19671.
 have T79069 : TE.vtyp (79081%num) te = Fuint 1 := proj1 E79069.
 have Gate := gate choices phase te s (79076%num) (79019%num) (79081%num) E79064 T79007 T79069.
 rewrite A79069 in Gate.
 exact (conj V37112 (conj V37118 (conj V37123 (conj V37129 (conj V37135 (conj V37166 (conj V79063 (conj A20150 (conj A22482 (conj A24644 (conj A26849 (conj A29019 (conj A37104 Gate))))))))))))).
Qed.

Definition pmpcfg2_effects (s : Store.t) :=
 (Store.acc (37183%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (37189%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (37194%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (37200%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (37206%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (37237%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79220%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20155%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930))) /\
 (Store.acc (22487%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930))) /\
 (Store.acc (24649%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930))) /\
 (Store.acc (26854%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930))) /\
 (Store.acc (29024%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930))) /\
 (Store.acc (37175%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930))) /\
 (Store.acc (79221%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 930))).
Lemma pmpcfg2_masks choices phase te s :
 equations choices phase te s pmpcfg2_slice -> widths te pmpcfg2_widths ->
 pmpcfg2_effects s.
Proof.
 move=> E T.
 destruct E as [E37232 E].
 destruct E as [E37234 E].
 destruct E as [E37233 E].
 destruct E as [E37231 E].
 destruct E as [E37230 E].
 destruct E as [E37183 E].
 destruct E as [E30765 E].
 destruct E as [E37227 E].
 destruct E as [E37229 E].
 destruct E as [E37228 E].
 destruct E as [E37226 E].
 destruct E as [E37225 E].
 destruct E as [E37189 E].
 destruct E as [E30761 E].
 destruct E as [E37222 E].
 destruct E as [E37224 E].
 destruct E as [E37223 E].
 destruct E as [E37221 E].
 destruct E as [E37220 E].
 destruct E as [E37194 E].
 destruct E as [E30757 E].
 destruct E as [E37217 E].
 destruct E as [E37219 E].
 destruct E as [E37218 E].
 destruct E as [E37216 E].
 destruct E as [E37215 E].
 destruct E as [E37200 E].
 destruct E as [E30753 E].
 destruct E as [E37212 E].
 destruct E as [E37214 E].
 destruct E as [E37213 E].
 destruct E as [E37211 E].
 destruct E as [E37210 E].
 destruct E as [E37206 E].
 destruct E as [E30749 E].
 destruct E as [E37240 E].
 destruct E as [E37243 E].
 destruct E as [E37242 E].
 destruct E as [E37239 E].
 destruct E as [E37238 E].
 destruct E as [E37237 E].
 destruct E as [E37241 E].
 destruct E as [E30773 E].
 destruct E as [E79213 E].
 destruct E as [E79212 E].
 destruct E as [E79210 E].
 destruct E as [E79211 E].
 destruct E as [E79208 E].
 destruct E as [E78909 E].
 destruct E as [E79209 E].
 destruct E as [E79214 E].
 destruct E as [E20155 E].
 destruct E as [E22487 E].
 destruct E as [E24649 E].
 destruct E as [E26854 E].
 destruct E as [E29024 E].
 destruct E as [E37175 E].
 destruct T as [T76547 T].
 destruct T as [T21307 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T37241 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H37232 := full choices phase te s (37232%num) E37232.
 have H37234 := full choices phase te s (37234%num) E37234.
 have H37233 := inverse choices phase te s (37233%num) (37234%num) _ E37233 H37234.
 have H37231 := retained choices phase te s (37231%num) (21307%num) (37233%num) E37231 T21307 H37233.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H37230 := applied choices phase te s (37230%num) (30765%num) (37232%num) E37230 T30765 W30765 H37232.
 have [_ V37183] := join choices phase te s (37183%num) (37231%num) (37230%num) _ _ E37183 H37231 H37230.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V37183.
 have H37227 := full choices phase te s (37227%num) E37227.
 have H37229 := full choices phase te s (37229%num) E37229.
 have H37228 := inverse choices phase te s (37228%num) (37229%num) _ E37228 H37229.
 have H37226 := retained choices phase te s (37226%num) (21307%num) (37228%num) E37226 T21307 H37228.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H37225 := applied choices phase te s (37225%num) (30761%num) (37227%num) E37225 T30761 W30761 H37227.
 have [_ V37189] := join choices phase te s (37189%num) (37226%num) (37225%num) _ _ E37189 H37226 H37225.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V37189.
 have H37222 := full choices phase te s (37222%num) E37222.
 have H37224 := full choices phase te s (37224%num) E37224.
 have H37223 := inverse choices phase te s (37223%num) (37224%num) _ E37223 H37224.
 have H37221 := retained choices phase te s (37221%num) (21307%num) (37223%num) E37221 T21307 H37223.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H37220 := applied choices phase te s (37220%num) (30757%num) (37222%num) E37220 T30757 W30757 H37222.
 have [_ V37194] := join choices phase te s (37194%num) (37221%num) (37220%num) _ _ E37194 H37221 H37220.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V37194.
 have H37217 := full choices phase te s (37217%num) E37217.
 have H37219 := full choices phase te s (37219%num) E37219.
 have H37218 := inverse choices phase te s (37218%num) (37219%num) _ E37218 H37219.
 have H37216 := retained choices phase te s (37216%num) (21307%num) (37218%num) E37216 T21307 H37218.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H37215 := applied choices phase te s (37215%num) (30753%num) (37217%num) E37215 T30753 W30753 H37217.
 have [_ V37200] := join choices phase te s (37200%num) (37216%num) (37215%num) _ _ E37200 H37216 H37215.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V37200.
 have H37212 := full choices phase te s (37212%num) E37212.
 have H37214 := full choices phase te s (37214%num) E37214.
 have H37213 := inverse choices phase te s (37213%num) (37214%num) _ E37213 H37214.
 have H37211 := retained choices phase te s (37211%num) (21307%num) (37213%num) E37211 T21307 H37213.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H37210 := applied choices phase te s (37210%num) (30749%num) (37212%num) E37210 T30749 W30749 H37212.
 have [_ V37206] := join choices phase te s (37206%num) (37211%num) (37210%num) _ _ E37206 H37211 H37210.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V37206.
 have H37240 := full choices phase te s (37240%num) E37240.
 have H37243 := full choices phase te s (37243%num) E37243.
 have H37242 := inverse choices phase te s (37242%num) (37243%num) _ E37242 H37243.
 have H37239 := retained choices phase te s (37239%num) (21307%num) (37242%num) E37239 T21307 H37242.
 have W37241 := node_size choices phase te s (37241%num) _ E37241 T37241.
 have H37238 := applied choices phase te s (37238%num) (37241%num) (37240%num) E37238 T37241 W37241 H37240.
 have [_ V37237] := join choices phase te s (37237%num) (37239%num) (37238%num) _ _ E37237 H37239 H37238.
 rewrite left_id /norm (dut_fit_at_width _ _ W37241) in V37237.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (37241%num) (@Eref VarOrder.T (30773%num)) E37241 Logic.eq_refl.
 change ((Store.acc (37241%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V37237.
 have H79213 := full choices phase te s (79225%num) E79213.
 have H79212 := inverse choices phase te s (79224%num) (79225%num) _ E79212 H79213.
 have H79210 := retained choices phase te s (79222%num) (76559%num) (79224%num) E79210 T76547 H79212.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79211 := applied choices phase te s (79223%num) (78921%num) (79225%num) E79211 T78909 W78909 H79213.
 have [_ V79208] := join choices phase te s (79220%num) (79223%num) (79222%num) _ _ E79208 H79211 H79210.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79208.
 have A79214 := CSRPortDecode.CSRPortDecode.right choices phase te s (79226%num) (78898%num) 12 10 (from_nat 10 930) (Bcomp Beq) E79214 T78886.
 have A20155 := CSRPortDecode.CSRPortDecode.right choices phase te s (20155%num) (19671%num) 12 12 (from_nat 12 930) (Bcomp Beq) E20155 T19671.
 have A22487 := CSRPortDecode.CSRPortDecode.right choices phase te s (22487%num) (19671%num) 12 12 (from_nat 12 930) (Bcomp Beq) E22487 T19671.
 have A24649 := CSRPortDecode.CSRPortDecode.right choices phase te s (24649%num) (19671%num) 12 12 (from_nat 12 930) (Bcomp Beq) E24649 T19671.
 have A26854 := CSRPortDecode.CSRPortDecode.right choices phase te s (26854%num) (19671%num) 12 12 (from_nat 12 930) (Bcomp Beq) E26854 T19671.
 have A29024 := CSRPortDecode.CSRPortDecode.right choices phase te s (29024%num) (19671%num) 12 12 (from_nat 12 930) (Bcomp Beq) E29024 T19671.
 have A37175 := CSRPortDecode.CSRPortDecode.right choices phase te s (37175%num) (19671%num) 12 12 (from_nat 12 930) (Bcomp Beq) E37175 T19671.
 have T79214 : TE.vtyp (79226%num) te = Fuint 1 := proj1 E79214.
 have Gate := gate choices phase te s (79221%num) (79019%num) (79226%num) E79209 T79007 T79214.
 rewrite A79214 in Gate.
 exact (conj V37183 (conj V37189 (conj V37194 (conj V37200 (conj V37206 (conj V37237 (conj V79208 (conj A20155 (conj A22487 (conj A24649 (conj A26854 (conj A29024 (conj A37175 Gate))))))))))))).
Qed.

Definition stvec_effects (s : Store.t) :=
 (Store.acc (31485%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (31491%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (31496%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (31502%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (31508%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (31539%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79200%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (19737%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261))) /\
 (Store.acc (22069%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261))) /\
 (Store.acc (24231%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261))) /\
 (Store.acc (26436%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261))) /\
 (Store.acc (28606%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261))) /\
 (Store.acc (31477%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261))) /\
 (Store.acc (79201%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 261))).
Lemma stvec_masks choices phase te s :
 equations choices phase te s stvec_slice -> widths te stvec_widths ->
 stvec_effects s.
Proof.
 move=> E T.
 destruct E as [E31534 E].
 destruct E as [E31536 E].
 destruct E as [E31535 E].
 destruct E as [E31533 E].
 destruct E as [E31532 E].
 destruct E as [E31485 E].
 destruct E as [E30765 E].
 destruct E as [E31529 E].
 destruct E as [E31531 E].
 destruct E as [E31530 E].
 destruct E as [E31528 E].
 destruct E as [E31527 E].
 destruct E as [E31491 E].
 destruct E as [E30761 E].
 destruct E as [E31524 E].
 destruct E as [E31526 E].
 destruct E as [E31525 E].
 destruct E as [E31523 E].
 destruct E as [E31522 E].
 destruct E as [E31496 E].
 destruct E as [E30757 E].
 destruct E as [E31519 E].
 destruct E as [E31521 E].
 destruct E as [E31520 E].
 destruct E as [E31518 E].
 destruct E as [E31517 E].
 destruct E as [E31502 E].
 destruct E as [E30753 E].
 destruct E as [E31514 E].
 destruct E as [E31516 E].
 destruct E as [E31515 E].
 destruct E as [E31513 E].
 destruct E as [E31512 E].
 destruct E as [E31508 E].
 destruct E as [E30749 E].
 destruct E as [E31542 E].
 destruct E as [E31545 E].
 destruct E as [E31544 E].
 destruct E as [E31541 E].
 destruct E as [E31540 E].
 destruct E as [E31539 E].
 destruct E as [E31543 E].
 destruct E as [E30773 E].
 destruct E as [E79193 E].
 destruct E as [E79192 E].
 destruct E as [E79190 E].
 destruct E as [E79191 E].
 destruct E as [E79188 E].
 destruct E as [E78909 E].
 destruct E as [E79189 E].
 destruct E as [E79194 E].
 destruct E as [E19737 E].
 destruct E as [E22069 E].
 destruct E as [E24231 E].
 destruct E as [E26436 E].
 destruct E as [E28606 E].
 destruct E as [E31477 E].
 destruct T as [T76561 T].
 destruct T as [T19460 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T31543 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H31534 := full choices phase te s (31534%num) E31534.
 have H31536 := full choices phase te s (31536%num) E31536.
 have H31535 := inverse choices phase te s (31535%num) (31536%num) _ E31535 H31536.
 have H31533 := retained choices phase te s (31533%num) (19460%num) (31535%num) E31533 T19460 H31535.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H31532 := applied choices phase te s (31532%num) (30765%num) (31534%num) E31532 T30765 W30765 H31534.
 have [_ V31485] := join choices phase te s (31485%num) (31533%num) (31532%num) _ _ E31485 H31533 H31532.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V31485.
 have H31529 := full choices phase te s (31529%num) E31529.
 have H31531 := full choices phase te s (31531%num) E31531.
 have H31530 := inverse choices phase te s (31530%num) (31531%num) _ E31530 H31531.
 have H31528 := retained choices phase te s (31528%num) (19460%num) (31530%num) E31528 T19460 H31530.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H31527 := applied choices phase te s (31527%num) (30761%num) (31529%num) E31527 T30761 W30761 H31529.
 have [_ V31491] := join choices phase te s (31491%num) (31528%num) (31527%num) _ _ E31491 H31528 H31527.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V31491.
 have H31524 := full choices phase te s (31524%num) E31524.
 have H31526 := full choices phase te s (31526%num) E31526.
 have H31525 := inverse choices phase te s (31525%num) (31526%num) _ E31525 H31526.
 have H31523 := retained choices phase te s (31523%num) (19460%num) (31525%num) E31523 T19460 H31525.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H31522 := applied choices phase te s (31522%num) (30757%num) (31524%num) E31522 T30757 W30757 H31524.
 have [_ V31496] := join choices phase te s (31496%num) (31523%num) (31522%num) _ _ E31496 H31523 H31522.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V31496.
 have H31519 := full choices phase te s (31519%num) E31519.
 have H31521 := full choices phase te s (31521%num) E31521.
 have H31520 := inverse choices phase te s (31520%num) (31521%num) _ E31520 H31521.
 have H31518 := retained choices phase te s (31518%num) (19460%num) (31520%num) E31518 T19460 H31520.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H31517 := applied choices phase te s (31517%num) (30753%num) (31519%num) E31517 T30753 W30753 H31519.
 have [_ V31502] := join choices phase te s (31502%num) (31518%num) (31517%num) _ _ E31502 H31518 H31517.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V31502.
 have H31514 := full choices phase te s (31514%num) E31514.
 have H31516 := full choices phase te s (31516%num) E31516.
 have H31515 := inverse choices phase te s (31515%num) (31516%num) _ E31515 H31516.
 have H31513 := retained choices phase te s (31513%num) (19460%num) (31515%num) E31513 T19460 H31515.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H31512 := applied choices phase te s (31512%num) (30749%num) (31514%num) E31512 T30749 W30749 H31514.
 have [_ V31508] := join choices phase te s (31508%num) (31513%num) (31512%num) _ _ E31508 H31513 H31512.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V31508.
 have H31542 := full choices phase te s (31542%num) E31542.
 have H31545 := full choices phase te s (31545%num) E31545.
 have H31544 := inverse choices phase te s (31544%num) (31545%num) _ E31544 H31545.
 have H31541 := retained choices phase te s (31541%num) (19460%num) (31544%num) E31541 T19460 H31544.
 have W31543 := node_size choices phase te s (31543%num) _ E31543 T31543.
 have H31540 := applied choices phase te s (31540%num) (31543%num) (31542%num) E31540 T31543 W31543 H31542.
 have [_ V31539] := join choices phase te s (31539%num) (31541%num) (31540%num) _ _ E31539 H31541 H31540.
 rewrite left_id /norm (dut_fit_at_width _ _ W31543) in V31539.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (31543%num) (@Eref VarOrder.T (30773%num)) E31543 Logic.eq_refl.
 change ((Store.acc (31543%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V31539.
 have H79193 := full choices phase te s (79205%num) E79193.
 have H79192 := inverse choices phase te s (79204%num) (79205%num) _ E79192 H79193.
 have H79190 := retained choices phase te s (79202%num) (76573%num) (79204%num) E79190 T76561 H79192.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79191 := applied choices phase te s (79203%num) (78921%num) (79205%num) E79191 T78909 W78909 H79193.
 have [_ V79188] := join choices phase te s (79200%num) (79203%num) (79202%num) _ _ E79188 H79191 H79190.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79188.
 have A79194 := CSRPortDecode.CSRPortDecode.right choices phase te s (79206%num) (78898%num) 12 9 (from_nat 9 261) (Bcomp Beq) E79194 T78886.
 have A19737 := CSRPortDecode.CSRPortDecode.right choices phase te s (19737%num) (19671%num) 12 12 (from_nat 12 261) (Bcomp Beq) E19737 T19671.
 have A22069 := CSRPortDecode.CSRPortDecode.right choices phase te s (22069%num) (19671%num) 12 12 (from_nat 12 261) (Bcomp Beq) E22069 T19671.
 have A24231 := CSRPortDecode.CSRPortDecode.right choices phase te s (24231%num) (19671%num) 12 12 (from_nat 12 261) (Bcomp Beq) E24231 T19671.
 have A26436 := CSRPortDecode.CSRPortDecode.right choices phase te s (26436%num) (19671%num) 12 12 (from_nat 12 261) (Bcomp Beq) E26436 T19671.
 have A28606 := CSRPortDecode.CSRPortDecode.right choices phase te s (28606%num) (19671%num) 12 12 (from_nat 12 261) (Bcomp Beq) E28606 T19671.
 have A31477 := CSRPortDecode.CSRPortDecode.right choices phase te s (31477%num) (19671%num) 12 12 (from_nat 12 261) (Bcomp Beq) E31477 T19671.
 have T79194 : TE.vtyp (79206%num) te = Fuint 1 := proj1 E79194.
 have Gate := gate choices phase te s (79201%num) (79019%num) (79206%num) E79189 T79007 T79194.
 rewrite A79194 in Gate.
 exact (conj V31485 (conj V31491 (conj V31496 (conj V31502 (conj V31508 (conj V31539 (conj V79188 (conj A19737 (conj A22069 (conj A24231 (conj A26436 (conj A28606 (conj A31477 Gate))))))))))))).
Qed.

Definition scounteren_effects (s : Store.t) :=
 (Store.acc (31414%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (31420%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (31425%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (31431%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (31437%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (31468%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79027%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (19732%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262))) /\
 (Store.acc (22064%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262))) /\
 (Store.acc (24226%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262))) /\
 (Store.acc (26431%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262))) /\
 (Store.acc (28601%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262))) /\
 (Store.acc (31406%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262))) /\
 (Store.acc (79028%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 262))).
Lemma scounteren_masks choices phase te s :
 equations choices phase te s scounteren_slice -> widths te scounteren_widths ->
 scounteren_effects s.
Proof.
 move=> E T.
 destruct E as [E31463 E].
 destruct E as [E31465 E].
 destruct E as [E31464 E].
 destruct E as [E31462 E].
 destruct E as [E31461 E].
 destruct E as [E31414 E].
 destruct E as [E30765 E].
 destruct E as [E31458 E].
 destruct E as [E31460 E].
 destruct E as [E31459 E].
 destruct E as [E31457 E].
 destruct E as [E31456 E].
 destruct E as [E31420 E].
 destruct E as [E30761 E].
 destruct E as [E31453 E].
 destruct E as [E31455 E].
 destruct E as [E31454 E].
 destruct E as [E31452 E].
 destruct E as [E31451 E].
 destruct E as [E31425 E].
 destruct E as [E30757 E].
 destruct E as [E31448 E].
 destruct E as [E31450 E].
 destruct E as [E31449 E].
 destruct E as [E31447 E].
 destruct E as [E31446 E].
 destruct E as [E31431 E].
 destruct E as [E30753 E].
 destruct E as [E31443 E].
 destruct E as [E31445 E].
 destruct E as [E31444 E].
 destruct E as [E31442 E].
 destruct E as [E31441 E].
 destruct E as [E31437 E].
 destruct E as [E30749 E].
 destruct E as [E31471 E].
 destruct E as [E31474 E].
 destruct E as [E31473 E].
 destruct E as [E31470 E].
 destruct E as [E31469 E].
 destruct E as [E31468 E].
 destruct E as [E31472 E].
 destruct E as [E30773 E].
 destruct E as [E79020 E].
 destruct E as [E79019 E].
 destruct E as [E79017 E].
 destruct E as [E79018 E].
 destruct E as [E79015 E].
 destruct E as [E78909 E].
 destruct E as [E79016 E].
 destruct E as [E79021 E].
 destruct E as [E19732 E].
 destruct E as [E22064 E].
 destruct E as [E24226 E].
 destruct E as [E26431 E].
 destruct E as [E28601 E].
 destruct E as [E31406 E].
 destruct T as [T76565 T].
 destruct T as [T21053 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T31472 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H31463 := full choices phase te s (31463%num) E31463.
 have H31465 := full choices phase te s (31465%num) E31465.
 have H31464 := inverse choices phase te s (31464%num) (31465%num) _ E31464 H31465.
 have H31462 := retained choices phase te s (31462%num) (21053%num) (31464%num) E31462 T21053 H31464.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H31461 := applied choices phase te s (31461%num) (30765%num) (31463%num) E31461 T30765 W30765 H31463.
 have [_ V31414] := join choices phase te s (31414%num) (31462%num) (31461%num) _ _ E31414 H31462 H31461.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V31414.
 have H31458 := full choices phase te s (31458%num) E31458.
 have H31460 := full choices phase te s (31460%num) E31460.
 have H31459 := inverse choices phase te s (31459%num) (31460%num) _ E31459 H31460.
 have H31457 := retained choices phase te s (31457%num) (21053%num) (31459%num) E31457 T21053 H31459.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H31456 := applied choices phase te s (31456%num) (30761%num) (31458%num) E31456 T30761 W30761 H31458.
 have [_ V31420] := join choices phase te s (31420%num) (31457%num) (31456%num) _ _ E31420 H31457 H31456.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V31420.
 have H31453 := full choices phase te s (31453%num) E31453.
 have H31455 := full choices phase te s (31455%num) E31455.
 have H31454 := inverse choices phase te s (31454%num) (31455%num) _ E31454 H31455.
 have H31452 := retained choices phase te s (31452%num) (21053%num) (31454%num) E31452 T21053 H31454.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H31451 := applied choices phase te s (31451%num) (30757%num) (31453%num) E31451 T30757 W30757 H31453.
 have [_ V31425] := join choices phase te s (31425%num) (31452%num) (31451%num) _ _ E31425 H31452 H31451.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V31425.
 have H31448 := full choices phase te s (31448%num) E31448.
 have H31450 := full choices phase te s (31450%num) E31450.
 have H31449 := inverse choices phase te s (31449%num) (31450%num) _ E31449 H31450.
 have H31447 := retained choices phase te s (31447%num) (21053%num) (31449%num) E31447 T21053 H31449.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H31446 := applied choices phase te s (31446%num) (30753%num) (31448%num) E31446 T30753 W30753 H31448.
 have [_ V31431] := join choices phase te s (31431%num) (31447%num) (31446%num) _ _ E31431 H31447 H31446.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V31431.
 have H31443 := full choices phase te s (31443%num) E31443.
 have H31445 := full choices phase te s (31445%num) E31445.
 have H31444 := inverse choices phase te s (31444%num) (31445%num) _ E31444 H31445.
 have H31442 := retained choices phase te s (31442%num) (21053%num) (31444%num) E31442 T21053 H31444.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H31441 := applied choices phase te s (31441%num) (30749%num) (31443%num) E31441 T30749 W30749 H31443.
 have [_ V31437] := join choices phase te s (31437%num) (31442%num) (31441%num) _ _ E31437 H31442 H31441.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V31437.
 have H31471 := full choices phase te s (31471%num) E31471.
 have H31474 := full choices phase te s (31474%num) E31474.
 have H31473 := inverse choices phase te s (31473%num) (31474%num) _ E31473 H31474.
 have H31470 := retained choices phase te s (31470%num) (21053%num) (31473%num) E31470 T21053 H31473.
 have W31472 := node_size choices phase te s (31472%num) _ E31472 T31472.
 have H31469 := applied choices phase te s (31469%num) (31472%num) (31471%num) E31469 T31472 W31472 H31471.
 have [_ V31468] := join choices phase te s (31468%num) (31470%num) (31469%num) _ _ E31468 H31470 H31469.
 rewrite left_id /norm (dut_fit_at_width _ _ W31472) in V31468.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (31472%num) (@Eref VarOrder.T (30773%num)) E31472 Logic.eq_refl.
 change ((Store.acc (31472%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V31468.
 have H79020 := full choices phase te s (79032%num) E79020.
 have H79019 := inverse choices phase te s (79031%num) (79032%num) _ E79019 H79020.
 have H79017 := retained choices phase te s (79029%num) (76577%num) (79031%num) E79017 T76565 H79019.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79018 := applied choices phase te s (79030%num) (78921%num) (79032%num) E79018 T78909 W78909 H79020.
 have [_ V79015] := join choices phase te s (79027%num) (79030%num) (79029%num) _ _ E79015 H79018 H79017.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79015.
 have A79021 := CSRPortDecode.CSRPortDecode.right choices phase te s (79033%num) (78898%num) 12 9 (from_nat 9 262) (Bcomp Beq) E79021 T78886.
 have A19732 := CSRPortDecode.CSRPortDecode.right choices phase te s (19732%num) (19671%num) 12 12 (from_nat 12 262) (Bcomp Beq) E19732 T19671.
 have A22064 := CSRPortDecode.CSRPortDecode.right choices phase te s (22064%num) (19671%num) 12 12 (from_nat 12 262) (Bcomp Beq) E22064 T19671.
 have A24226 := CSRPortDecode.CSRPortDecode.right choices phase te s (24226%num) (19671%num) 12 12 (from_nat 12 262) (Bcomp Beq) E24226 T19671.
 have A26431 := CSRPortDecode.CSRPortDecode.right choices phase te s (26431%num) (19671%num) 12 12 (from_nat 12 262) (Bcomp Beq) E26431 T19671.
 have A28601 := CSRPortDecode.CSRPortDecode.right choices phase te s (28601%num) (19671%num) 12 12 (from_nat 12 262) (Bcomp Beq) E28601 T19671.
 have A31406 := CSRPortDecode.CSRPortDecode.right choices phase te s (31406%num) (19671%num) 12 12 (from_nat 12 262) (Bcomp Beq) E31406 T19671.
 have T79021 : TE.vtyp (79033%num) te = Fuint 1 := proj1 E79021.
 have Gate := gate choices phase te s (79028%num) (79019%num) (79033%num) E79016 T79007 T79021.
 rewrite A79021 in Gate.
 exact (conj V31414 (conj V31420 (conj V31425 (conj V31431 (conj V31437 (conj V31468 (conj V79015 (conj A19732 (conj A22064 (conj A24226 (conj A26431 (conj A28601 (conj A31406 Gate))))))))))))).
Qed.

End CSRPortConfigMasks.

Module CSRPortConfigIntent.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortConfigMasks CSRPortWrites.CSRPortWrites GroupWrites.
(* Match control flow and source operands before the write-data ALU.
   The reference decode tests the instruction's opcode and funct3.
   Valid, legality, CSR presence and write suppression are control inputs. *)
Definition branch (condition:bool) (l r:option request) := if condition then l else r.
Lemma route s c condition l r x y :
 condition = active s c -> option_map data l = x -> option_map data r = y ->
 option_map data (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.


Definition pmpcfg3_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 931))))
 then Some (ex_request s) else None.
Definition pmpcfg3_reference (s:Store.t) : option request :=
 let e37138 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op0 s)) None in
 let e37137 := branch (active s (30706%num)) e37138 None in
 let e37136 := branch (active s (30666%num)) e37137 None in
 let e37130 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37136 None in
 let e37134 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op1 s)) e37130 in
 let e37133 := branch (active s (28545%num)) e37134 e37130 in
 let e37132 := branch (active s (28538%num)) e37133 e37130 in
 let e37131 := branch (active s (28500%num)) e37132 e37130 in
 let e37124 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37131 e37130 in
 let e37128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op2 s)) e37124 in
 let e37127 := branch (active s (26375%num)) e37128 e37124 in
 let e37126 := branch (active s (26368%num)) e37127 e37124 in
 let e37125 := branch (active s (26329%num)) e37126 e37124 in
 let e37119 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37125 e37124 in
 let e37122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op3 s)) e37119 in
 let e37121 := branch (active s (24168%num)) e37122 e37119 in
 let e37120 := branch (active s (24129%num)) e37121 e37119 in
 let e37113 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37120 e37119 in
 let e37117 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op4 s)) e37113 in
 let e37116 := branch (active s (22008%num)) e37117 e37113 in
 let e37115 := branch (active s (22003%num)) e37116 e37113 in
 let e37114 := branch (active s (21965%num)) e37115 e37113 in
 let e37107 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37114 e37113 in
 let e37111 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op5 s)) e37107 in
 let e37110 := branch (active s (19676%num)) e37111 e37107 in
 let e37109 := branch (active s (19670%num)) e37110 e37107 in
 let e37108 := branch (active s (19631%num)) e37109 e37107 in
 let e37106 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37108 e37107 in
 let e37105 := branch (active s (11610%num)) e37106 None in
 e37105.
Lemma pmpcfg3_projection s : operands s -> pmpcfg3_effects s ->
 option_map data (pmpcfg3_issue s) = issue s (79076%num) (79075%num) /\
 option_map data (pmpcfg3_reference s) = pmpcfg3_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M37112 [M37118 [M37123 [M37129 [M37135 [M37166 [M79063 [C20150 [C22482 [C24644 [C26849 [C29019 [C37104 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpcfg3_issue,choose,active. rewrite Gate M79063 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 931))))).
 - have H21304 : option_map data None = None by reflexivity.
   have H37112 : option_map data (Some (op5 s)) = Some (Store.acc (37112%num) s) by rewrite M37112 R5.
   have H37118 : option_map data (Some (op4 s)) = Some (Store.acc (37118%num) s) by rewrite M37118 R4.
   have H37123 : option_map data (Some (op3 s)) = Some (Store.acc (37123%num) s) by rewrite M37123 R3.
   have H37129 : option_map data (Some (op2 s)) = Some (Store.acc (37129%num) s) by rewrite M37129 R2.
   have H37135 : option_map data (Some (op1 s)) = Some (Store.acc (37135%num) s) by rewrite M37135 R1.
   have H37166 : option_map data (Some (op0 s)) = Some (Store.acc (37166%num) s) by rewrite M37166 R0.
   have G37104 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) = active s (37104%num) by rewrite /active C37104.
   pose e37138 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op0 s)) None.
   pose a37138 := choose s (37104%num) (Some (Store.acc (37166%num) s)) None.
   have H37138 : option_map data e37138 = a37138 := route s (37104%num) _ (Some (op0 s)) None (Some (Store.acc (37166%num) s)) None G37104 H37166 H21304.
   pose e37137 := branch (active s (30706%num)) e37138 None.
   pose a37137 := choose s (30706%num) a37138 None.
   have H37137 : option_map data e37137 = a37137 := route s (30706%num) (active s (30706%num)) e37138 None a37138 None Logic.eq_refl H37138 H21304.
   pose e37136 := branch (active s (30666%num)) e37137 None.
   pose a37136 := choose s (30666%num) a37137 None.
   have H37136 : option_map data e37136 = a37136 := route s (30666%num) (active s (30666%num)) e37137 None a37137 None Logic.eq_refl H37137 H21304.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e37130 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37136 None.
   pose a37130 := choose s (30588%num) a37136 None.
   have H37130 : option_map data e37130 = a37130 := route s (30588%num) _ e37136 None a37136 None G30588 H37136 H21304.
   have G29019 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) = active s (29019%num) by rewrite /active C29019.
   pose e37134 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op1 s)) e37130.
   pose a37134 := choose s (29019%num) (Some (Store.acc (37135%num) s)) a37130.
   have H37134 : option_map data e37134 = a37134 := route s (29019%num) _ (Some (op1 s)) e37130 (Some (Store.acc (37135%num) s)) a37130 G29019 H37135 H37130.
   pose e37133 := branch (active s (28545%num)) e37134 e37130.
   pose a37133 := choose s (28545%num) a37134 a37130.
   have H37133 : option_map data e37133 = a37133 := route s (28545%num) (active s (28545%num)) e37134 e37130 a37134 a37130 Logic.eq_refl H37134 H37130.
   pose e37132 := branch (active s (28538%num)) e37133 e37130.
   pose a37132 := choose s (28538%num) a37133 a37130.
   have H37132 : option_map data e37132 = a37132 := route s (28538%num) (active s (28538%num)) e37133 e37130 a37133 a37130 Logic.eq_refl H37133 H37130.
   pose e37131 := branch (active s (28500%num)) e37132 e37130.
   pose a37131 := choose s (28500%num) a37132 a37130.
   have H37131 : option_map data e37131 = a37131 := route s (28500%num) (active s (28500%num)) e37132 e37130 a37132 a37130 Logic.eq_refl H37132 H37130.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e37124 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37131 e37130.
   pose a37124 := choose s (28418%num) a37131 a37130.
   have H37124 : option_map data e37124 = a37124 := route s (28418%num) _ e37131 e37130 a37131 a37130 G28418 H37131 H37130.
   have G26849 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) = active s (26849%num) by rewrite /active C26849.
   pose e37128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op2 s)) e37124.
   pose a37128 := choose s (26849%num) (Some (Store.acc (37129%num) s)) a37124.
   have H37128 : option_map data e37128 = a37128 := route s (26849%num) _ (Some (op2 s)) e37124 (Some (Store.acc (37129%num) s)) a37124 G26849 H37129 H37124.
   pose e37127 := branch (active s (26375%num)) e37128 e37124.
   pose a37127 := choose s (26375%num) a37128 a37124.
   have H37127 : option_map data e37127 = a37127 := route s (26375%num) (active s (26375%num)) e37128 e37124 a37128 a37124 Logic.eq_refl H37128 H37124.
   pose e37126 := branch (active s (26368%num)) e37127 e37124.
   pose a37126 := choose s (26368%num) a37127 a37124.
   have H37126 : option_map data e37126 = a37126 := route s (26368%num) (active s (26368%num)) e37127 e37124 a37127 a37124 Logic.eq_refl H37127 H37124.
   pose e37125 := branch (active s (26329%num)) e37126 e37124.
   pose a37125 := choose s (26329%num) a37126 a37124.
   have H37125 : option_map data e37125 = a37125 := route s (26329%num) (active s (26329%num)) e37126 e37124 a37126 a37124 Logic.eq_refl H37126 H37124.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e37119 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37125 e37124.
   pose a37119 := choose s (26247%num) a37125 a37124.
   have H37119 : option_map data e37119 = a37119 := route s (26247%num) _ e37125 e37124 a37125 a37124 G26247 H37125 H37124.
   have G24644 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) = active s (24644%num) by rewrite /active C24644.
   pose e37122 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op3 s)) e37119.
   pose a37122 := choose s (24644%num) (Some (Store.acc (37123%num) s)) a37119.
   have H37122 : option_map data e37122 = a37122 := route s (24644%num) _ (Some (op3 s)) e37119 (Some (Store.acc (37123%num) s)) a37119 G24644 H37123 H37119.
   pose e37121 := branch (active s (24168%num)) e37122 e37119.
   pose a37121 := choose s (24168%num) a37122 a37119.
   have H37121 : option_map data e37121 = a37121 := route s (24168%num) (active s (24168%num)) e37122 e37119 a37122 a37119 Logic.eq_refl H37122 H37119.
   pose e37120 := branch (active s (24129%num)) e37121 e37119.
   pose a37120 := choose s (24129%num) a37121 a37119.
   have H37120 : option_map data e37120 = a37120 := route s (24129%num) (active s (24129%num)) e37121 e37119 a37121 a37119 Logic.eq_refl H37121 H37119.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e37113 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37120 e37119.
   pose a37113 := choose s (24051%num) a37120 a37119.
   have H37113 : option_map data e37113 = a37113 := route s (24051%num) _ e37120 e37119 a37120 a37119 G24051 H37120 H37119.
   have G22482 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) = active s (22482%num) by rewrite /active C22482.
   pose e37117 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op4 s)) e37113.
   pose a37117 := choose s (22482%num) (Some (Store.acc (37118%num) s)) a37113.
   have H37117 : option_map data e37117 = a37117 := route s (22482%num) _ (Some (op4 s)) e37113 (Some (Store.acc (37118%num) s)) a37113 G22482 H37118 H37113.
   pose e37116 := branch (active s (22008%num)) e37117 e37113.
   pose a37116 := choose s (22008%num) a37117 a37113.
   have H37116 : option_map data e37116 = a37116 := route s (22008%num) (active s (22008%num)) e37117 e37113 a37117 a37113 Logic.eq_refl H37117 H37113.
   pose e37115 := branch (active s (22003%num)) e37116 e37113.
   pose a37115 := choose s (22003%num) a37116 a37113.
   have H37115 : option_map data e37115 = a37115 := route s (22003%num) (active s (22003%num)) e37116 e37113 a37116 a37113 Logic.eq_refl H37116 H37113.
   pose e37114 := branch (active s (21965%num)) e37115 e37113.
   pose a37114 := choose s (21965%num) a37115 a37113.
   have H37114 : option_map data e37114 = a37114 := route s (21965%num) (active s (21965%num)) e37115 e37113 a37115 a37113 Logic.eq_refl H37115 H37113.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e37107 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37114 e37113.
   pose a37107 := choose s (21887%num) a37114 a37113.
   have H37107 : option_map data e37107 = a37107 := route s (21887%num) _ e37114 e37113 a37114 a37113 G21887 H37114 H37113.
   have G20150 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) = active s (20150%num) by rewrite /active C20150.
   pose e37111 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 931)))) (Some (op5 s)) e37107.
   pose a37111 := choose s (20150%num) (Some (Store.acc (37112%num) s)) a37107.
   have H37111 : option_map data e37111 = a37111 := route s (20150%num) _ (Some (op5 s)) e37107 (Some (Store.acc (37112%num) s)) a37107 G20150 H37112 H37107.
   pose e37110 := branch (active s (19676%num)) e37111 e37107.
   pose a37110 := choose s (19676%num) a37111 a37107.
   have H37110 : option_map data e37110 = a37110 := route s (19676%num) (active s (19676%num)) e37111 e37107 a37111 a37107 Logic.eq_refl H37111 H37107.
   pose e37109 := branch (active s (19670%num)) e37110 e37107.
   pose a37109 := choose s (19670%num) a37110 a37107.
   have H37109 : option_map data e37109 = a37109 := route s (19670%num) (active s (19670%num)) e37110 e37107 a37110 a37107 Logic.eq_refl H37110 H37107.
   pose e37108 := branch (active s (19631%num)) e37109 e37107.
   pose a37108 := choose s (19631%num) a37109 a37107.
   have H37108 : option_map data e37108 = a37108 := route s (19631%num) (active s (19631%num)) e37109 e37107 a37109 a37107 Logic.eq_refl H37109 H37107.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e37106 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37108 e37107.
   pose a37106 := choose s (19553%num) a37108 a37107.
   have H37106 : option_map data e37106 = a37106 := route s (19553%num) _ e37108 e37107 a37108 a37107 G19553 H37108 H37107.
   pose e37105 := branch (active s (11610%num)) e37106 None.
   pose a37105 := choose s (11610%num) a37106 None.
   have H37105 : option_map data e37105 = a37105 := route s (11610%num) (active s (11610%num)) e37106 None a37106 None Logic.eq_refl H37106 H21304.
   exact H37105.
Qed.
Definition pmpcfg2_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 930))))
 then Some (ex_request s) else None.
Definition pmpcfg2_reference (s:Store.t) : option request :=
 let e37209 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op0 s)) None in
 let e37208 := branch (active s (30706%num)) e37209 None in
 let e37207 := branch (active s (30666%num)) e37208 None in
 let e37201 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37207 None in
 let e37205 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op1 s)) e37201 in
 let e37204 := branch (active s (28545%num)) e37205 e37201 in
 let e37203 := branch (active s (28538%num)) e37204 e37201 in
 let e37202 := branch (active s (28500%num)) e37203 e37201 in
 let e37195 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37202 e37201 in
 let e37199 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op2 s)) e37195 in
 let e37198 := branch (active s (26375%num)) e37199 e37195 in
 let e37197 := branch (active s (26368%num)) e37198 e37195 in
 let e37196 := branch (active s (26329%num)) e37197 e37195 in
 let e37190 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37196 e37195 in
 let e37193 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op3 s)) e37190 in
 let e37192 := branch (active s (24168%num)) e37193 e37190 in
 let e37191 := branch (active s (24129%num)) e37192 e37190 in
 let e37184 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37191 e37190 in
 let e37188 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op4 s)) e37184 in
 let e37187 := branch (active s (22008%num)) e37188 e37184 in
 let e37186 := branch (active s (22003%num)) e37187 e37184 in
 let e37185 := branch (active s (21965%num)) e37186 e37184 in
 let e37178 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37185 e37184 in
 let e37182 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op5 s)) e37178 in
 let e37181 := branch (active s (19676%num)) e37182 e37178 in
 let e37180 := branch (active s (19670%num)) e37181 e37178 in
 let e37179 := branch (active s (19631%num)) e37180 e37178 in
 let e37177 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37179 e37178 in
 let e37176 := branch (active s (11610%num)) e37177 None in
 e37176.
Lemma pmpcfg2_projection s : operands s -> pmpcfg2_effects s ->
 option_map data (pmpcfg2_issue s) = issue s (79221%num) (79220%num) /\
 option_map data (pmpcfg2_reference s) = pmpcfg2_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M37183 [M37189 [M37194 [M37200 [M37206 [M37237 [M79208 [C20155 [C22487 [C24649 [C26854 [C29024 [C37175 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpcfg2_issue,choose,active. rewrite Gate M79208 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 930))))).
 - have H21307 : option_map data None = None by reflexivity.
   have H37183 : option_map data (Some (op5 s)) = Some (Store.acc (37183%num) s) by rewrite M37183 R5.
   have H37189 : option_map data (Some (op4 s)) = Some (Store.acc (37189%num) s) by rewrite M37189 R4.
   have H37194 : option_map data (Some (op3 s)) = Some (Store.acc (37194%num) s) by rewrite M37194 R3.
   have H37200 : option_map data (Some (op2 s)) = Some (Store.acc (37200%num) s) by rewrite M37200 R2.
   have H37206 : option_map data (Some (op1 s)) = Some (Store.acc (37206%num) s) by rewrite M37206 R1.
   have H37237 : option_map data (Some (op0 s)) = Some (Store.acc (37237%num) s) by rewrite M37237 R0.
   have G37175 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) = active s (37175%num) by rewrite /active C37175.
   pose e37209 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op0 s)) None.
   pose a37209 := choose s (37175%num) (Some (Store.acc (37237%num) s)) None.
   have H37209 : option_map data e37209 = a37209 := route s (37175%num) _ (Some (op0 s)) None (Some (Store.acc (37237%num) s)) None G37175 H37237 H21307.
   pose e37208 := branch (active s (30706%num)) e37209 None.
   pose a37208 := choose s (30706%num) a37209 None.
   have H37208 : option_map data e37208 = a37208 := route s (30706%num) (active s (30706%num)) e37209 None a37209 None Logic.eq_refl H37209 H21307.
   pose e37207 := branch (active s (30666%num)) e37208 None.
   pose a37207 := choose s (30666%num) a37208 None.
   have H37207 : option_map data e37207 = a37207 := route s (30666%num) (active s (30666%num)) e37208 None a37208 None Logic.eq_refl H37208 H21307.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e37201 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e37207 None.
   pose a37201 := choose s (30588%num) a37207 None.
   have H37201 : option_map data e37201 = a37201 := route s (30588%num) _ e37207 None a37207 None G30588 H37207 H21307.
   have G29024 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) = active s (29024%num) by rewrite /active C29024.
   pose e37205 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op1 s)) e37201.
   pose a37205 := choose s (29024%num) (Some (Store.acc (37206%num) s)) a37201.
   have H37205 : option_map data e37205 = a37205 := route s (29024%num) _ (Some (op1 s)) e37201 (Some (Store.acc (37206%num) s)) a37201 G29024 H37206 H37201.
   pose e37204 := branch (active s (28545%num)) e37205 e37201.
   pose a37204 := choose s (28545%num) a37205 a37201.
   have H37204 : option_map data e37204 = a37204 := route s (28545%num) (active s (28545%num)) e37205 e37201 a37205 a37201 Logic.eq_refl H37205 H37201.
   pose e37203 := branch (active s (28538%num)) e37204 e37201.
   pose a37203 := choose s (28538%num) a37204 a37201.
   have H37203 : option_map data e37203 = a37203 := route s (28538%num) (active s (28538%num)) e37204 e37201 a37204 a37201 Logic.eq_refl H37204 H37201.
   pose e37202 := branch (active s (28500%num)) e37203 e37201.
   pose a37202 := choose s (28500%num) a37203 a37201.
   have H37202 : option_map data e37202 = a37202 := route s (28500%num) (active s (28500%num)) e37203 e37201 a37203 a37201 Logic.eq_refl H37203 H37201.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e37195 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e37202 e37201.
   pose a37195 := choose s (28418%num) a37202 a37201.
   have H37195 : option_map data e37195 = a37195 := route s (28418%num) _ e37202 e37201 a37202 a37201 G28418 H37202 H37201.
   have G26854 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) = active s (26854%num) by rewrite /active C26854.
   pose e37199 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op2 s)) e37195.
   pose a37199 := choose s (26854%num) (Some (Store.acc (37200%num) s)) a37195.
   have H37199 : option_map data e37199 = a37199 := route s (26854%num) _ (Some (op2 s)) e37195 (Some (Store.acc (37200%num) s)) a37195 G26854 H37200 H37195.
   pose e37198 := branch (active s (26375%num)) e37199 e37195.
   pose a37198 := choose s (26375%num) a37199 a37195.
   have H37198 : option_map data e37198 = a37198 := route s (26375%num) (active s (26375%num)) e37199 e37195 a37199 a37195 Logic.eq_refl H37199 H37195.
   pose e37197 := branch (active s (26368%num)) e37198 e37195.
   pose a37197 := choose s (26368%num) a37198 a37195.
   have H37197 : option_map data e37197 = a37197 := route s (26368%num) (active s (26368%num)) e37198 e37195 a37198 a37195 Logic.eq_refl H37198 H37195.
   pose e37196 := branch (active s (26329%num)) e37197 e37195.
   pose a37196 := choose s (26329%num) a37197 a37195.
   have H37196 : option_map data e37196 = a37196 := route s (26329%num) (active s (26329%num)) e37197 e37195 a37197 a37195 Logic.eq_refl H37197 H37195.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e37190 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e37196 e37195.
   pose a37190 := choose s (26247%num) a37196 a37195.
   have H37190 : option_map data e37190 = a37190 := route s (26247%num) _ e37196 e37195 a37196 a37195 G26247 H37196 H37195.
   have G24649 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) = active s (24649%num) by rewrite /active C24649.
   pose e37193 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op3 s)) e37190.
   pose a37193 := choose s (24649%num) (Some (Store.acc (37194%num) s)) a37190.
   have H37193 : option_map data e37193 = a37193 := route s (24649%num) _ (Some (op3 s)) e37190 (Some (Store.acc (37194%num) s)) a37190 G24649 H37194 H37190.
   pose e37192 := branch (active s (24168%num)) e37193 e37190.
   pose a37192 := choose s (24168%num) a37193 a37190.
   have H37192 : option_map data e37192 = a37192 := route s (24168%num) (active s (24168%num)) e37193 e37190 a37193 a37190 Logic.eq_refl H37193 H37190.
   pose e37191 := branch (active s (24129%num)) e37192 e37190.
   pose a37191 := choose s (24129%num) a37192 a37190.
   have H37191 : option_map data e37191 = a37191 := route s (24129%num) (active s (24129%num)) e37192 e37190 a37192 a37190 Logic.eq_refl H37192 H37190.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e37184 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e37191 e37190.
   pose a37184 := choose s (24051%num) a37191 a37190.
   have H37184 : option_map data e37184 = a37184 := route s (24051%num) _ e37191 e37190 a37191 a37190 G24051 H37191 H37190.
   have G22487 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) = active s (22487%num) by rewrite /active C22487.
   pose e37188 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op4 s)) e37184.
   pose a37188 := choose s (22487%num) (Some (Store.acc (37189%num) s)) a37184.
   have H37188 : option_map data e37188 = a37188 := route s (22487%num) _ (Some (op4 s)) e37184 (Some (Store.acc (37189%num) s)) a37184 G22487 H37189 H37184.
   pose e37187 := branch (active s (22008%num)) e37188 e37184.
   pose a37187 := choose s (22008%num) a37188 a37184.
   have H37187 : option_map data e37187 = a37187 := route s (22008%num) (active s (22008%num)) e37188 e37184 a37188 a37184 Logic.eq_refl H37188 H37184.
   pose e37186 := branch (active s (22003%num)) e37187 e37184.
   pose a37186 := choose s (22003%num) a37187 a37184.
   have H37186 : option_map data e37186 = a37186 := route s (22003%num) (active s (22003%num)) e37187 e37184 a37187 a37184 Logic.eq_refl H37187 H37184.
   pose e37185 := branch (active s (21965%num)) e37186 e37184.
   pose a37185 := choose s (21965%num) a37186 a37184.
   have H37185 : option_map data e37185 = a37185 := route s (21965%num) (active s (21965%num)) e37186 e37184 a37186 a37184 Logic.eq_refl H37186 H37184.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e37178 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e37185 e37184.
   pose a37178 := choose s (21887%num) a37185 a37184.
   have H37178 : option_map data e37178 = a37178 := route s (21887%num) _ e37185 e37184 a37185 a37184 G21887 H37185 H37184.
   have G20155 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) = active s (20155%num) by rewrite /active C20155.
   pose e37182 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 930)))) (Some (op5 s)) e37178.
   pose a37182 := choose s (20155%num) (Some (Store.acc (37183%num) s)) a37178.
   have H37182 : option_map data e37182 = a37182 := route s (20155%num) _ (Some (op5 s)) e37178 (Some (Store.acc (37183%num) s)) a37178 G20155 H37183 H37178.
   pose e37181 := branch (active s (19676%num)) e37182 e37178.
   pose a37181 := choose s (19676%num) a37182 a37178.
   have H37181 : option_map data e37181 = a37181 := route s (19676%num) (active s (19676%num)) e37182 e37178 a37182 a37178 Logic.eq_refl H37182 H37178.
   pose e37180 := branch (active s (19670%num)) e37181 e37178.
   pose a37180 := choose s (19670%num) a37181 a37178.
   have H37180 : option_map data e37180 = a37180 := route s (19670%num) (active s (19670%num)) e37181 e37178 a37181 a37178 Logic.eq_refl H37181 H37178.
   pose e37179 := branch (active s (19631%num)) e37180 e37178.
   pose a37179 := choose s (19631%num) a37180 a37178.
   have H37179 : option_map data e37179 = a37179 := route s (19631%num) (active s (19631%num)) e37180 e37178 a37180 a37178 Logic.eq_refl H37180 H37178.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e37177 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e37179 e37178.
   pose a37177 := choose s (19553%num) a37179 a37178.
   have H37177 : option_map data e37177 = a37177 := route s (19553%num) _ e37179 e37178 a37179 a37178 G19553 H37179 H37178.
   pose e37176 := branch (active s (11610%num)) e37177 None.
   pose a37176 := choose s (11610%num) a37177 None.
   have H37176 : option_map data e37176 = a37176 := route s (11610%num) (active s (11610%num)) e37177 None a37177 None Logic.eq_refl H37177 H21307.
   exact H37176.
Qed.
Definition stvec_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 261))))
 then Some (ex_request s) else None.
Definition stvec_reference (s:Store.t) : option request :=
 let e31511 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op0 s)) None in
 let e31510 := branch (active s (30706%num)) e31511 None in
 let e31509 := branch (active s (30666%num)) e31510 None in
 let e31503 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31509 None in
 let e31507 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op1 s)) e31503 in
 let e31506 := branch (active s (28545%num)) e31507 e31503 in
 let e31505 := branch (active s (28538%num)) e31506 e31503 in
 let e31504 := branch (active s (28500%num)) e31505 e31503 in
 let e31497 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31504 e31503 in
 let e31501 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op2 s)) e31497 in
 let e31500 := branch (active s (26375%num)) e31501 e31497 in
 let e31499 := branch (active s (26368%num)) e31500 e31497 in
 let e31498 := branch (active s (26329%num)) e31499 e31497 in
 let e31492 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31498 e31497 in
 let e31495 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op3 s)) e31492 in
 let e31494 := branch (active s (24168%num)) e31495 e31492 in
 let e31493 := branch (active s (24129%num)) e31494 e31492 in
 let e31486 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31493 e31492 in
 let e31490 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op4 s)) e31486 in
 let e31489 := branch (active s (22008%num)) e31490 e31486 in
 let e31488 := branch (active s (22003%num)) e31489 e31486 in
 let e31487 := branch (active s (21965%num)) e31488 e31486 in
 let e31480 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31487 e31486 in
 let e31484 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op5 s)) e31480 in
 let e31483 := branch (active s (19676%num)) e31484 e31480 in
 let e31482 := branch (active s (19670%num)) e31483 e31480 in
 let e31481 := branch (active s (19631%num)) e31482 e31480 in
 let e31479 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31481 e31480 in
 let e31478 := branch (active s (11610%num)) e31479 None in
 e31478.
Lemma stvec_projection s : operands s -> stvec_effects s ->
 option_map data (stvec_issue s) = issue s (79201%num) (79200%num) /\
 option_map data (stvec_reference s) = stvec_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M31485 [M31491 [M31496 [M31502 [M31508 [M31539 [M79188 [C19737 [C22069 [C24231 [C26436 [C28606 [C31477 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,stvec_issue,choose,active. rewrite Gate M79188 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 261))))).
 - have H19460 : option_map data None = None by reflexivity.
   have H31485 : option_map data (Some (op5 s)) = Some (Store.acc (31485%num) s) by rewrite M31485 R5.
   have H31491 : option_map data (Some (op4 s)) = Some (Store.acc (31491%num) s) by rewrite M31491 R4.
   have H31496 : option_map data (Some (op3 s)) = Some (Store.acc (31496%num) s) by rewrite M31496 R3.
   have H31502 : option_map data (Some (op2 s)) = Some (Store.acc (31502%num) s) by rewrite M31502 R2.
   have H31508 : option_map data (Some (op1 s)) = Some (Store.acc (31508%num) s) by rewrite M31508 R1.
   have H31539 : option_map data (Some (op0 s)) = Some (Store.acc (31539%num) s) by rewrite M31539 R0.
   have G31477 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) = active s (31477%num) by rewrite /active C31477.
   pose e31511 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op0 s)) None.
   pose a31511 := choose s (31477%num) (Some (Store.acc (31539%num) s)) None.
   have H31511 : option_map data e31511 = a31511 := route s (31477%num) _ (Some (op0 s)) None (Some (Store.acc (31539%num) s)) None G31477 H31539 H19460.
   pose e31510 := branch (active s (30706%num)) e31511 None.
   pose a31510 := choose s (30706%num) a31511 None.
   have H31510 : option_map data e31510 = a31510 := route s (30706%num) (active s (30706%num)) e31511 None a31511 None Logic.eq_refl H31511 H19460.
   pose e31509 := branch (active s (30666%num)) e31510 None.
   pose a31509 := choose s (30666%num) a31510 None.
   have H31509 : option_map data e31509 = a31509 := route s (30666%num) (active s (30666%num)) e31510 None a31510 None Logic.eq_refl H31510 H19460.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e31503 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31509 None.
   pose a31503 := choose s (30588%num) a31509 None.
   have H31503 : option_map data e31503 = a31503 := route s (30588%num) _ e31509 None a31509 None G30588 H31509 H19460.
   have G28606 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) = active s (28606%num) by rewrite /active C28606.
   pose e31507 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op1 s)) e31503.
   pose a31507 := choose s (28606%num) (Some (Store.acc (31508%num) s)) a31503.
   have H31507 : option_map data e31507 = a31507 := route s (28606%num) _ (Some (op1 s)) e31503 (Some (Store.acc (31508%num) s)) a31503 G28606 H31508 H31503.
   pose e31506 := branch (active s (28545%num)) e31507 e31503.
   pose a31506 := choose s (28545%num) a31507 a31503.
   have H31506 : option_map data e31506 = a31506 := route s (28545%num) (active s (28545%num)) e31507 e31503 a31507 a31503 Logic.eq_refl H31507 H31503.
   pose e31505 := branch (active s (28538%num)) e31506 e31503.
   pose a31505 := choose s (28538%num) a31506 a31503.
   have H31505 : option_map data e31505 = a31505 := route s (28538%num) (active s (28538%num)) e31506 e31503 a31506 a31503 Logic.eq_refl H31506 H31503.
   pose e31504 := branch (active s (28500%num)) e31505 e31503.
   pose a31504 := choose s (28500%num) a31505 a31503.
   have H31504 : option_map data e31504 = a31504 := route s (28500%num) (active s (28500%num)) e31505 e31503 a31505 a31503 Logic.eq_refl H31505 H31503.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e31497 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31504 e31503.
   pose a31497 := choose s (28418%num) a31504 a31503.
   have H31497 : option_map data e31497 = a31497 := route s (28418%num) _ e31504 e31503 a31504 a31503 G28418 H31504 H31503.
   have G26436 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) = active s (26436%num) by rewrite /active C26436.
   pose e31501 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op2 s)) e31497.
   pose a31501 := choose s (26436%num) (Some (Store.acc (31502%num) s)) a31497.
   have H31501 : option_map data e31501 = a31501 := route s (26436%num) _ (Some (op2 s)) e31497 (Some (Store.acc (31502%num) s)) a31497 G26436 H31502 H31497.
   pose e31500 := branch (active s (26375%num)) e31501 e31497.
   pose a31500 := choose s (26375%num) a31501 a31497.
   have H31500 : option_map data e31500 = a31500 := route s (26375%num) (active s (26375%num)) e31501 e31497 a31501 a31497 Logic.eq_refl H31501 H31497.
   pose e31499 := branch (active s (26368%num)) e31500 e31497.
   pose a31499 := choose s (26368%num) a31500 a31497.
   have H31499 : option_map data e31499 = a31499 := route s (26368%num) (active s (26368%num)) e31500 e31497 a31500 a31497 Logic.eq_refl H31500 H31497.
   pose e31498 := branch (active s (26329%num)) e31499 e31497.
   pose a31498 := choose s (26329%num) a31499 a31497.
   have H31498 : option_map data e31498 = a31498 := route s (26329%num) (active s (26329%num)) e31499 e31497 a31499 a31497 Logic.eq_refl H31499 H31497.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e31492 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31498 e31497.
   pose a31492 := choose s (26247%num) a31498 a31497.
   have H31492 : option_map data e31492 = a31492 := route s (26247%num) _ e31498 e31497 a31498 a31497 G26247 H31498 H31497.
   have G24231 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) = active s (24231%num) by rewrite /active C24231.
   pose e31495 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op3 s)) e31492.
   pose a31495 := choose s (24231%num) (Some (Store.acc (31496%num) s)) a31492.
   have H31495 : option_map data e31495 = a31495 := route s (24231%num) _ (Some (op3 s)) e31492 (Some (Store.acc (31496%num) s)) a31492 G24231 H31496 H31492.
   pose e31494 := branch (active s (24168%num)) e31495 e31492.
   pose a31494 := choose s (24168%num) a31495 a31492.
   have H31494 : option_map data e31494 = a31494 := route s (24168%num) (active s (24168%num)) e31495 e31492 a31495 a31492 Logic.eq_refl H31495 H31492.
   pose e31493 := branch (active s (24129%num)) e31494 e31492.
   pose a31493 := choose s (24129%num) a31494 a31492.
   have H31493 : option_map data e31493 = a31493 := route s (24129%num) (active s (24129%num)) e31494 e31492 a31494 a31492 Logic.eq_refl H31494 H31492.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e31486 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31493 e31492.
   pose a31486 := choose s (24051%num) a31493 a31492.
   have H31486 : option_map data e31486 = a31486 := route s (24051%num) _ e31493 e31492 a31493 a31492 G24051 H31493 H31492.
   have G22069 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) = active s (22069%num) by rewrite /active C22069.
   pose e31490 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op4 s)) e31486.
   pose a31490 := choose s (22069%num) (Some (Store.acc (31491%num) s)) a31486.
   have H31490 : option_map data e31490 = a31490 := route s (22069%num) _ (Some (op4 s)) e31486 (Some (Store.acc (31491%num) s)) a31486 G22069 H31491 H31486.
   pose e31489 := branch (active s (22008%num)) e31490 e31486.
   pose a31489 := choose s (22008%num) a31490 a31486.
   have H31489 : option_map data e31489 = a31489 := route s (22008%num) (active s (22008%num)) e31490 e31486 a31490 a31486 Logic.eq_refl H31490 H31486.
   pose e31488 := branch (active s (22003%num)) e31489 e31486.
   pose a31488 := choose s (22003%num) a31489 a31486.
   have H31488 : option_map data e31488 = a31488 := route s (22003%num) (active s (22003%num)) e31489 e31486 a31489 a31486 Logic.eq_refl H31489 H31486.
   pose e31487 := branch (active s (21965%num)) e31488 e31486.
   pose a31487 := choose s (21965%num) a31488 a31486.
   have H31487 : option_map data e31487 = a31487 := route s (21965%num) (active s (21965%num)) e31488 e31486 a31488 a31486 Logic.eq_refl H31488 H31486.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e31480 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31487 e31486.
   pose a31480 := choose s (21887%num) a31487 a31486.
   have H31480 : option_map data e31480 = a31480 := route s (21887%num) _ e31487 e31486 a31487 a31486 G21887 H31487 H31486.
   have G19737 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) = active s (19737%num) by rewrite /active C19737.
   pose e31484 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 261)))) (Some (op5 s)) e31480.
   pose a31484 := choose s (19737%num) (Some (Store.acc (31485%num) s)) a31480.
   have H31484 : option_map data e31484 = a31484 := route s (19737%num) _ (Some (op5 s)) e31480 (Some (Store.acc (31485%num) s)) a31480 G19737 H31485 H31480.
   pose e31483 := branch (active s (19676%num)) e31484 e31480.
   pose a31483 := choose s (19676%num) a31484 a31480.
   have H31483 : option_map data e31483 = a31483 := route s (19676%num) (active s (19676%num)) e31484 e31480 a31484 a31480 Logic.eq_refl H31484 H31480.
   pose e31482 := branch (active s (19670%num)) e31483 e31480.
   pose a31482 := choose s (19670%num) a31483 a31480.
   have H31482 : option_map data e31482 = a31482 := route s (19670%num) (active s (19670%num)) e31483 e31480 a31483 a31480 Logic.eq_refl H31483 H31480.
   pose e31481 := branch (active s (19631%num)) e31482 e31480.
   pose a31481 := choose s (19631%num) a31482 a31480.
   have H31481 : option_map data e31481 = a31481 := route s (19631%num) (active s (19631%num)) e31482 e31480 a31482 a31480 Logic.eq_refl H31482 H31480.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e31479 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31481 e31480.
   pose a31479 := choose s (19553%num) a31481 a31480.
   have H31479 : option_map data e31479 = a31479 := route s (19553%num) _ e31481 e31480 a31481 a31480 G19553 H31481 H31480.
   pose e31478 := branch (active s (11610%num)) e31479 None.
   pose a31478 := choose s (11610%num) a31479 None.
   have H31478 : option_map data e31478 = a31478 := route s (11610%num) (active s (11610%num)) e31479 None a31479 None Logic.eq_refl H31479 H19460.
   exact H31478.
Qed.
Definition scounteren_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 262))))
 then Some (ex_request s) else None.
Definition scounteren_reference (s:Store.t) : option request :=
 let e31440 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op0 s)) None in
 let e31439 := branch (active s (30706%num)) e31440 None in
 let e31438 := branch (active s (30666%num)) e31439 None in
 let e31432 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31438 None in
 let e31436 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op1 s)) e31432 in
 let e31435 := branch (active s (28545%num)) e31436 e31432 in
 let e31434 := branch (active s (28538%num)) e31435 e31432 in
 let e31433 := branch (active s (28500%num)) e31434 e31432 in
 let e31426 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31433 e31432 in
 let e31430 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op2 s)) e31426 in
 let e31429 := branch (active s (26375%num)) e31430 e31426 in
 let e31428 := branch (active s (26368%num)) e31429 e31426 in
 let e31427 := branch (active s (26329%num)) e31428 e31426 in
 let e31421 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31427 e31426 in
 let e31424 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op3 s)) e31421 in
 let e31423 := branch (active s (24168%num)) e31424 e31421 in
 let e31422 := branch (active s (24129%num)) e31423 e31421 in
 let e31415 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31422 e31421 in
 let e31419 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op4 s)) e31415 in
 let e31418 := branch (active s (22008%num)) e31419 e31415 in
 let e31417 := branch (active s (22003%num)) e31418 e31415 in
 let e31416 := branch (active s (21965%num)) e31417 e31415 in
 let e31409 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31416 e31415 in
 let e31413 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op5 s)) e31409 in
 let e31412 := branch (active s (19676%num)) e31413 e31409 in
 let e31411 := branch (active s (19670%num)) e31412 e31409 in
 let e31410 := branch (active s (19631%num)) e31411 e31409 in
 let e31408 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31410 e31409 in
 let e31407 := branch (active s (11610%num)) e31408 None in
 e31407.
Lemma scounteren_projection s : operands s -> scounteren_effects s ->
 option_map data (scounteren_issue s) = issue s (79028%num) (79027%num) /\
 option_map data (scounteren_reference s) = scounteren_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M31414 [M31420 [M31425 [M31431 [M31437 [M31468 [M79015 [C19732 [C22064 [C24226 [C26431 [C28601 [C31406 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,scounteren_issue,choose,active. rewrite Gate M79015 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 262))))).
 - have H21053 : option_map data None = None by reflexivity.
   have H31414 : option_map data (Some (op5 s)) = Some (Store.acc (31414%num) s) by rewrite M31414 R5.
   have H31420 : option_map data (Some (op4 s)) = Some (Store.acc (31420%num) s) by rewrite M31420 R4.
   have H31425 : option_map data (Some (op3 s)) = Some (Store.acc (31425%num) s) by rewrite M31425 R3.
   have H31431 : option_map data (Some (op2 s)) = Some (Store.acc (31431%num) s) by rewrite M31431 R2.
   have H31437 : option_map data (Some (op1 s)) = Some (Store.acc (31437%num) s) by rewrite M31437 R1.
   have H31468 : option_map data (Some (op0 s)) = Some (Store.acc (31468%num) s) by rewrite M31468 R0.
   have G31406 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) = active s (31406%num) by rewrite /active C31406.
   pose e31440 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op0 s)) None.
   pose a31440 := choose s (31406%num) (Some (Store.acc (31468%num) s)) None.
   have H31440 : option_map data e31440 = a31440 := route s (31406%num) _ (Some (op0 s)) None (Some (Store.acc (31468%num) s)) None G31406 H31468 H21053.
   pose e31439 := branch (active s (30706%num)) e31440 None.
   pose a31439 := choose s (30706%num) a31440 None.
   have H31439 : option_map data e31439 = a31439 := route s (30706%num) (active s (30706%num)) e31440 None a31440 None Logic.eq_refl H31440 H21053.
   pose e31438 := branch (active s (30666%num)) e31439 None.
   pose a31438 := choose s (30666%num) a31439 None.
   have H31438 : option_map data e31438 = a31438 := route s (30666%num) (active s (30666%num)) e31439 None a31439 None Logic.eq_refl H31439 H21053.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e31432 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e31438 None.
   pose a31432 := choose s (30588%num) a31438 None.
   have H31432 : option_map data e31432 = a31432 := route s (30588%num) _ e31438 None a31438 None G30588 H31438 H21053.
   have G28601 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) = active s (28601%num) by rewrite /active C28601.
   pose e31436 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op1 s)) e31432.
   pose a31436 := choose s (28601%num) (Some (Store.acc (31437%num) s)) a31432.
   have H31436 : option_map data e31436 = a31436 := route s (28601%num) _ (Some (op1 s)) e31432 (Some (Store.acc (31437%num) s)) a31432 G28601 H31437 H31432.
   pose e31435 := branch (active s (28545%num)) e31436 e31432.
   pose a31435 := choose s (28545%num) a31436 a31432.
   have H31435 : option_map data e31435 = a31435 := route s (28545%num) (active s (28545%num)) e31436 e31432 a31436 a31432 Logic.eq_refl H31436 H31432.
   pose e31434 := branch (active s (28538%num)) e31435 e31432.
   pose a31434 := choose s (28538%num) a31435 a31432.
   have H31434 : option_map data e31434 = a31434 := route s (28538%num) (active s (28538%num)) e31435 e31432 a31435 a31432 Logic.eq_refl H31435 H31432.
   pose e31433 := branch (active s (28500%num)) e31434 e31432.
   pose a31433 := choose s (28500%num) a31434 a31432.
   have H31433 : option_map data e31433 = a31433 := route s (28500%num) (active s (28500%num)) e31434 e31432 a31434 a31432 Logic.eq_refl H31434 H31432.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e31426 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e31433 e31432.
   pose a31426 := choose s (28418%num) a31433 a31432.
   have H31426 : option_map data e31426 = a31426 := route s (28418%num) _ e31433 e31432 a31433 a31432 G28418 H31433 H31432.
   have G26431 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) = active s (26431%num) by rewrite /active C26431.
   pose e31430 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op2 s)) e31426.
   pose a31430 := choose s (26431%num) (Some (Store.acc (31431%num) s)) a31426.
   have H31430 : option_map data e31430 = a31430 := route s (26431%num) _ (Some (op2 s)) e31426 (Some (Store.acc (31431%num) s)) a31426 G26431 H31431 H31426.
   pose e31429 := branch (active s (26375%num)) e31430 e31426.
   pose a31429 := choose s (26375%num) a31430 a31426.
   have H31429 : option_map data e31429 = a31429 := route s (26375%num) (active s (26375%num)) e31430 e31426 a31430 a31426 Logic.eq_refl H31430 H31426.
   pose e31428 := branch (active s (26368%num)) e31429 e31426.
   pose a31428 := choose s (26368%num) a31429 a31426.
   have H31428 : option_map data e31428 = a31428 := route s (26368%num) (active s (26368%num)) e31429 e31426 a31429 a31426 Logic.eq_refl H31429 H31426.
   pose e31427 := branch (active s (26329%num)) e31428 e31426.
   pose a31427 := choose s (26329%num) a31428 a31426.
   have H31427 : option_map data e31427 = a31427 := route s (26329%num) (active s (26329%num)) e31428 e31426 a31428 a31426 Logic.eq_refl H31428 H31426.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e31421 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e31427 e31426.
   pose a31421 := choose s (26247%num) a31427 a31426.
   have H31421 : option_map data e31421 = a31421 := route s (26247%num) _ e31427 e31426 a31427 a31426 G26247 H31427 H31426.
   have G24226 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) = active s (24226%num) by rewrite /active C24226.
   pose e31424 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op3 s)) e31421.
   pose a31424 := choose s (24226%num) (Some (Store.acc (31425%num) s)) a31421.
   have H31424 : option_map data e31424 = a31424 := route s (24226%num) _ (Some (op3 s)) e31421 (Some (Store.acc (31425%num) s)) a31421 G24226 H31425 H31421.
   pose e31423 := branch (active s (24168%num)) e31424 e31421.
   pose a31423 := choose s (24168%num) a31424 a31421.
   have H31423 : option_map data e31423 = a31423 := route s (24168%num) (active s (24168%num)) e31424 e31421 a31424 a31421 Logic.eq_refl H31424 H31421.
   pose e31422 := branch (active s (24129%num)) e31423 e31421.
   pose a31422 := choose s (24129%num) a31423 a31421.
   have H31422 : option_map data e31422 = a31422 := route s (24129%num) (active s (24129%num)) e31423 e31421 a31423 a31421 Logic.eq_refl H31423 H31421.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e31415 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e31422 e31421.
   pose a31415 := choose s (24051%num) a31422 a31421.
   have H31415 : option_map data e31415 = a31415 := route s (24051%num) _ e31422 e31421 a31422 a31421 G24051 H31422 H31421.
   have G22064 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) = active s (22064%num) by rewrite /active C22064.
   pose e31419 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op4 s)) e31415.
   pose a31419 := choose s (22064%num) (Some (Store.acc (31420%num) s)) a31415.
   have H31419 : option_map data e31419 = a31419 := route s (22064%num) _ (Some (op4 s)) e31415 (Some (Store.acc (31420%num) s)) a31415 G22064 H31420 H31415.
   pose e31418 := branch (active s (22008%num)) e31419 e31415.
   pose a31418 := choose s (22008%num) a31419 a31415.
   have H31418 : option_map data e31418 = a31418 := route s (22008%num) (active s (22008%num)) e31419 e31415 a31419 a31415 Logic.eq_refl H31419 H31415.
   pose e31417 := branch (active s (22003%num)) e31418 e31415.
   pose a31417 := choose s (22003%num) a31418 a31415.
   have H31417 : option_map data e31417 = a31417 := route s (22003%num) (active s (22003%num)) e31418 e31415 a31418 a31415 Logic.eq_refl H31418 H31415.
   pose e31416 := branch (active s (21965%num)) e31417 e31415.
   pose a31416 := choose s (21965%num) a31417 a31415.
   have H31416 : option_map data e31416 = a31416 := route s (21965%num) (active s (21965%num)) e31417 e31415 a31417 a31415 Logic.eq_refl H31417 H31415.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e31409 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e31416 e31415.
   pose a31409 := choose s (21887%num) a31416 a31415.
   have H31409 : option_map data e31409 = a31409 := route s (21887%num) _ e31416 e31415 a31416 a31415 G21887 H31416 H31415.
   have G19732 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) = active s (19732%num) by rewrite /active C19732.
   pose e31413 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 262)))) (Some (op5 s)) e31409.
   pose a31413 := choose s (19732%num) (Some (Store.acc (31414%num) s)) a31409.
   have H31413 : option_map data e31413 = a31413 := route s (19732%num) _ (Some (op5 s)) e31409 (Some (Store.acc (31414%num) s)) a31409 G19732 H31414 H31409.
   pose e31412 := branch (active s (19676%num)) e31413 e31409.
   pose a31412 := choose s (19676%num) a31413 a31409.
   have H31412 : option_map data e31412 = a31412 := route s (19676%num) (active s (19676%num)) e31413 e31409 a31413 a31409 Logic.eq_refl H31413 H31409.
   pose e31411 := branch (active s (19670%num)) e31412 e31409.
   pose a31411 := choose s (19670%num) a31412 a31409.
   have H31411 : option_map data e31411 = a31411 := route s (19670%num) (active s (19670%num)) e31412 e31409 a31412 a31409 Logic.eq_refl H31412 H31409.
   pose e31410 := branch (active s (19631%num)) e31411 e31409.
   pose a31410 := choose s (19631%num) a31411 a31409.
   have H31410 : option_map data e31410 = a31410 := route s (19631%num) (active s (19631%num)) e31411 e31409 a31411 a31409 Logic.eq_refl H31411 H31409.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e31408 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e31410 e31409.
   pose a31408 := choose s (19553%num) a31410 a31409.
   have H31408 : option_map data e31408 = a31408 := route s (19553%num) _ e31410 e31409 a31410 a31409 G19553 H31410 H31409.
   pose e31407 := branch (active s (11610%num)) e31408 None.
   pose a31407 := choose s (11610%num) a31408 None.
   have H31407 : option_map data e31407 = a31407 := route s (11610%num) (active s (11610%num)) e31408 None a31408 None Logic.eq_refl H31408 H21053.
   exact H31407.
Qed.
End CSRPortConfigIntent.

Module CSRPortConfigLocal.
Import CSRPortALU.CSRPortALU CSRPortConfigMasks.
Definition facts (s : Store.t) :=
 operands s /\ pmpcfg3_effects s /\ pmpcfg2_effects s /\ stvec_effects s /\ scounteren_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortConfigSourceCones.widths te (xs ++ ys) -> CSRPortConfigSourceCones.widths te xs /\ CSRPortConfigSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortConfigSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 [E1 [E2 E3]]]]] Common.
 have [Types Ws] := widths_cat te CSRPortConfigSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortConfigSourceCones.pmpcfg3_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortConfigSourceCones.pmpcfg2_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortConfigSourceCones.stvec_widths _ Last.

 exact (conj Common
  (conj (pmpcfg3_masks choices phase te s E0 W0)
  (conj (pmpcfg2_masks choices phase te s E1 W1)
  (conj (stvec_masks choices phase te s E2 W2)
        (scounteren_masks choices phase te s E3 W3))))).
Qed.
Definition good states :=
 match LoCircuit.LoCircuit.state_at [::] states with
 | Some state => facts (LoCircuit.LoCircuit.current_values state)
 | None => False
 end.
Lemma evaluation choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 good states.
Proof.
 move=> Eval. have Shared := CSRPortLocal.CSRPortLocal.evaluation choices phase previous sample resetting states Eval. move: Eval.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) in Run.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have View := CSRPortConfigSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - move: Run Shared => [<-] Shared. exact (settled choices phase te start s View (proj1 Shared)).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run Shared => [<-] Shared. exact (settled choices phase te start s View (proj1 Shared)).
Qed.
Print Assumptions evaluation.
End CSRPortConfigLocal.

Module CSRPortConfigRelaxed.
Import CSRPortALU.CSRPortALU CSRPortConfigIntent CSRPortConfigLocal CSRPortWrites.CSRPortWrites CSRPortSilent.CSRPortSilent CSRPortData.CSRPortData.
Import CSRIdPredicates.CSRIdPredicates.
Lemma port_type_9966 : abstract_node_types (9966%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9968 : abstract_node_types (9968%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9988 : abstract_node_types (9988%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9992 : abstract_node_types (9992%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.


Definition previous (q:option Store.t) (f:Store.t -> option request) :=
 match q with None => None | Some s => f s end.
(* The two stores here are distinct evaluation results, two edges apart.
   The request slots are instruction forms and pre-ALU source operands. *)
(* A suppressed reference write is accepted for an idempotent DUT set/clear.
   The extra case checks a zero register/immediate operand and the CSR read
   at the issuing cycle. It places no condition on the resulting write bus. *)
Definition corresponds q v f wr :=
 previous q f = wr \/
 exists (prior:Store.t) req, q = Some prior /\ f prior = Some req /\
    silent (read prior v) req /\ wr = None.
Definition corresponding q p s :=
 control q p s /\
 corresponds q (76557%num) pmpcfg3_issue (pmpcfg3_reference s) /\
 corresponds q (76559%num) pmpcfg2_issue (pmpcfg2_reference s) /\
 corresponds q (76573%num) stvec_issue (stvec_reference s) /\
 corresponds q (76577%num) scounteren_issue (scounteren_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortConfigSilentHistory.values older) (CSRPortConfigSilentHistory.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Definition valid q := match q with None => True | Some s => facts s end.
Lemma effect q v f wr en bus out :
 valid q -> corresponds q v f wr ->
 (forall x, facts x -> option_map data (f x) = issue x en bus) ->
 option_map data wr = out ->
 compatible q v en bus out.
Proof.
 move=> Good [Same|[prior [req [Eq [Port [Silent NoneSelected]]]]]] Issue <-.
 - left. rewrite -Same. destruct q as [x|]; last reflexivity.
   exact (Logic.eq_sym (Issue x Good)).
 - subst q wr. right. exists prior. split; first reflexivity.
   split; last reflexivity.
   change (issue prior en bus = Some (read prior v)).
   rewrite -(Issue prior Good) Port. cbn [option_map].
   by rewrite (silent_data (Store.acc v prior) req Silent).
Qed.
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortConfigSilentHistory.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := pmpcfg3_projection s Operands M.
 have [_ R1] := pmpcfg2_projection s Operands S.
 have [_ R2] := stvec_projection s Operands P0.
 have [_ R3] := scounteren_projection s Operands P1.
 split; first exact (effect _ _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (pmpcfg3_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 split; first exact (effect _ _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (pmpcfg2_projection x (proj1 hx) (proj1 (proj2 (proj2 hx))))) R1).
 split; first exact (effect _ _ _ _ _ _ _ Old L2
   (fun x hx => proj1 (stvec_projection x (proj1 hx) (proj1 (proj2 (proj2 (proj2 hx)))))) R2).
 exact (effect _ _ _ _ _ _ _ Old L3
   (fun x hx => proj1 (scounteren_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.

Lemma bridge older prev current :
 valid (CSRPortConfigSilentHistory.values older) -> good current -> source_gates older prev current ->
 CSRPortConfigSilentHistory.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortConfigSilentHistory.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortConfigSilentHistory.values (Some current)).
Proof.
 unfold good,CSRPortConfigSilentHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortConfigSilentHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortConfigSilentHistory.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortConfigSilentHistory.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortConfigSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_72_15.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_15_enable lo_assert_15_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9966%num)
    port_type_9966).
 - change (Some (Store.acc (9966%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortConfigSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_71_16.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_16_enable lo_assert_16_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9968%num)
    port_type_9968).
 - change (Some (Store.acc (9968%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortConfigSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_61_26.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_26_enable lo_assert_26_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9988%num)
    port_type_9988).
 - change (Some (Store.acc (9988%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortConfigSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_59_28.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_28_enable lo_assert_28_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9992%num)
    port_type_9992).
 - change (Some (Store.acc (9992%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_operands.

End CSRPortConfigRelaxed.
