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
From NutFixed Require Import CSRPortAddrEdges CSRPortLocal.
Module CSRPortAddrSourceCones.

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

Definition pmpaddr3_slice : seq LoCircuit.LoCircuit.stmt := [::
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
 lo_module_0_stmt_69517;
 lo_module_0_stmt_69514;
 lo_module_0_stmt_69515;
 lo_module_0_stmt_69516;
 lo_module_0_stmt_69518;
 lo_module_0_stmt_69519;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_69524;
 lo_module_0_stmt_69521;
 lo_module_0_stmt_69522;
 lo_module_0_stmt_69523;
 lo_module_0_stmt_69525;
 lo_module_0_stmt_69526;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_69531;
 lo_module_0_stmt_69528;
 lo_module_0_stmt_69529;
 lo_module_0_stmt_69530;
 lo_module_0_stmt_69532;
 lo_module_0_stmt_69533;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_69538;
 lo_module_0_stmt_69535;
 lo_module_0_stmt_69536;
 lo_module_0_stmt_69537;
 lo_module_0_stmt_69539;
 lo_module_0_stmt_69540;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_69545;
 lo_module_0_stmt_69542;
 lo_module_0_stmt_69543;
 lo_module_0_stmt_69544;
 lo_module_0_stmt_69546;
 lo_module_0_stmt_69547;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_69506;
 lo_module_0_stmt_69503;
 lo_module_0_stmt_69504;
 lo_module_0_stmt_69505;
 lo_module_0_stmt_69508;
 lo_module_0_stmt_69509;
 lo_module_0_stmt_69507;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19771;
 lo_module_0_stmt_20115;
 lo_module_0_stmt_20116;
 lo_module_0_stmt_20114;
 lo_module_0_stmt_20117;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20113;
 lo_module_0_stmt_20112;
 lo_module_0_stmt_69513;
 lo_module_0_stmt_69520;
 lo_module_0_stmt_69527;
 lo_module_0_stmt_69534;
 lo_module_0_stmt_69541;
 lo_module_0_stmt_69501].
Definition pmpaddr3_widths : seq (VarOrder.T * nat) := [::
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
 ((76549%num), 64);
 ((21256%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((36034%num), 64);
 ((78921%num), 64)].
Definition pmpaddr2_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_69440;
 lo_module_0_stmt_69437;
 lo_module_0_stmt_69438;
 lo_module_0_stmt_69439;
 lo_module_0_stmt_69441;
 lo_module_0_stmt_69442;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_69447;
 lo_module_0_stmt_69444;
 lo_module_0_stmt_69445;
 lo_module_0_stmt_69446;
 lo_module_0_stmt_69448;
 lo_module_0_stmt_69449;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_69454;
 lo_module_0_stmt_69451;
 lo_module_0_stmt_69452;
 lo_module_0_stmt_69453;
 lo_module_0_stmt_69455;
 lo_module_0_stmt_69456;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_69461;
 lo_module_0_stmt_69458;
 lo_module_0_stmt_69459;
 lo_module_0_stmt_69460;
 lo_module_0_stmt_69462;
 lo_module_0_stmt_69463;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_69468;
 lo_module_0_stmt_69465;
 lo_module_0_stmt_69466;
 lo_module_0_stmt_69467;
 lo_module_0_stmt_69469;
 lo_module_0_stmt_69470;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_69429;
 lo_module_0_stmt_69426;
 lo_module_0_stmt_69427;
 lo_module_0_stmt_69428;
 lo_module_0_stmt_69431;
 lo_module_0_stmt_69432;
 lo_module_0_stmt_69430;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19769;
 lo_module_0_stmt_20208;
 lo_module_0_stmt_20209;
 lo_module_0_stmt_20207;
 lo_module_0_stmt_20210;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20206;
 lo_module_0_stmt_20205;
 lo_module_0_stmt_69436;
 lo_module_0_stmt_69443;
 lo_module_0_stmt_69450;
 lo_module_0_stmt_69457;
 lo_module_0_stmt_69464;
 lo_module_0_stmt_69424].
Definition pmpaddr2_widths : seq (VarOrder.T * nat) := [::
 ((76551%num), 64);
 ((21259%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((36105%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition pmpaddr1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_69363;
 lo_module_0_stmt_69360;
 lo_module_0_stmt_69361;
 lo_module_0_stmt_69362;
 lo_module_0_stmt_69364;
 lo_module_0_stmt_69365;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_69370;
 lo_module_0_stmt_69367;
 lo_module_0_stmt_69368;
 lo_module_0_stmt_69369;
 lo_module_0_stmt_69371;
 lo_module_0_stmt_69372;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_69377;
 lo_module_0_stmt_69374;
 lo_module_0_stmt_69375;
 lo_module_0_stmt_69376;
 lo_module_0_stmt_69378;
 lo_module_0_stmt_69379;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_69384;
 lo_module_0_stmt_69381;
 lo_module_0_stmt_69382;
 lo_module_0_stmt_69383;
 lo_module_0_stmt_69385;
 lo_module_0_stmt_69386;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_69391;
 lo_module_0_stmt_69388;
 lo_module_0_stmt_69389;
 lo_module_0_stmt_69390;
 lo_module_0_stmt_69392;
 lo_module_0_stmt_69393;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_69352;
 lo_module_0_stmt_69349;
 lo_module_0_stmt_69350;
 lo_module_0_stmt_69351;
 lo_module_0_stmt_69354;
 lo_module_0_stmt_69355;
 lo_module_0_stmt_69353;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19767;
 lo_module_0_stmt_19994;
 lo_module_0_stmt_19995;
 lo_module_0_stmt_19993;
 lo_module_0_stmt_19996;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_19992;
 lo_module_0_stmt_19991;
 lo_module_0_stmt_69359;
 lo_module_0_stmt_69366;
 lo_module_0_stmt_69373;
 lo_module_0_stmt_69380;
 lo_module_0_stmt_69387;
 lo_module_0_stmt_69347].
Definition pmpaddr1_widths : seq (VarOrder.T * nat) := [::
 ((76553%num), 64);
 ((21262%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((36176%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition pmpaddr0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_69286;
 lo_module_0_stmt_69283;
 lo_module_0_stmt_69284;
 lo_module_0_stmt_69285;
 lo_module_0_stmt_69287;
 lo_module_0_stmt_69288;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_69293;
 lo_module_0_stmt_69290;
 lo_module_0_stmt_69291;
 lo_module_0_stmt_69292;
 lo_module_0_stmt_69294;
 lo_module_0_stmt_69295;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_69300;
 lo_module_0_stmt_69297;
 lo_module_0_stmt_69298;
 lo_module_0_stmt_69299;
 lo_module_0_stmt_69301;
 lo_module_0_stmt_69302;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_69307;
 lo_module_0_stmt_69304;
 lo_module_0_stmt_69305;
 lo_module_0_stmt_69306;
 lo_module_0_stmt_69308;
 lo_module_0_stmt_69309;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_69314;
 lo_module_0_stmt_69311;
 lo_module_0_stmt_69312;
 lo_module_0_stmt_69313;
 lo_module_0_stmt_69315;
 lo_module_0_stmt_69316;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_69275;
 lo_module_0_stmt_69272;
 lo_module_0_stmt_69273;
 lo_module_0_stmt_69274;
 lo_module_0_stmt_69277;
 lo_module_0_stmt_69278;
 lo_module_0_stmt_69276;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19765;
 lo_module_0_stmt_20180;
 lo_module_0_stmt_20181;
 lo_module_0_stmt_20179;
 lo_module_0_stmt_20182;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20178;
 lo_module_0_stmt_20177;
 lo_module_0_stmt_69282;
 lo_module_0_stmt_69289;
 lo_module_0_stmt_69296;
 lo_module_0_stmt_69303;
 lo_module_0_stmt_69310;
 lo_module_0_stmt_69270].
Definition pmpaddr0_widths : seq (VarOrder.T * nat) := [::
 ((76555%num), 64);
 ((21265%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((36247%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
End CSRPortAddrSourceCones.

Module CSRPortAddrSourceCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11449%num); (11450%num); (11451%num); (11452%num); (11453%num); (11454%num); (11455%num); (11456%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11611%num); (75992%num); (76035%num); (76037%num); (76039%num); (76041%num); (76549%num); (76550%num);
 (76551%num); (76552%num); (76553%num); (76554%num); (76555%num); (76556%num); (76557%num); (76559%num);
 (76561%num); (76563%num); (76565%num); (76567%num); (76569%num); (76571%num); (76573%num); (76575%num);
 (76577%num); (76579%num); (76581%num); (76583%num); (76585%num); (76589%num); (76591%num); (76593%num);
 (76595%num); (76597%num); (76599%num); (76601%num); (76603%num); (76605%num); (76607%num); (76609%num);
 (76652%num); (76654%num); (76656%num); (76658%num)].
Definition regs : seq VarOrder.T := [::
 (76549%num); (76550%num); (76551%num); (76552%num); (76553%num); (76554%num); (76555%num); (76556%num);
 (11449%num); (11451%num); (11453%num); (11455%num)].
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
 lo_module_0_stmt_19980; lo_module_0_stmt_19981; lo_module_0_stmt_19982; lo_module_0_stmt_19983; lo_module_0_stmt_54951; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796;
 lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_57014; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_59434; lo_module_0_stmt_59435;
 lo_module_0_stmt_69507; lo_module_0_stmt_19937; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939;
 lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946;
 lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_54953; lo_module_0_stmt_69430; lo_module_0_stmt_54955;
 lo_module_0_stmt_69353; lo_module_0_stmt_54957; lo_module_0_stmt_69276].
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
 19980; 19981; 19982; 19983; 54951; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 69507; 19937; 19925; 19938; 19943; 19926; 19927; 19939;
 19944; 19774; 19775; 19940; 19945; 19928; 19941; 19946;
 19929; 19930; 19942; 19947; 19948; 54953; 69430; 54955;
 69353; 54957; 69276; 19931; 19937; 19932; 19925; 19938;
 19943; 19933; 19926; 19927; 19939; 19944; 19934; 19774;
 19775; 19940; 19945; 19935; 19928; 19941; 19946; 19936;
 19929; 19930; 19942; 19947; 19948; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 26483; 26484; 26486; 26487; 26489; 26490; 26492; 26493;
 26495; 26496; 26498; 26499; 69517; 69514; 69515; 69516;
 69518; 69519; 55796; 69524; 69521; 69522; 69523; 69525;
 69526; 57006; 69531; 69528; 69529; 69530; 69532; 69533;
 57014; 69538; 69535; 69536; 69537; 69539; 69540; 58225;
 69545; 69542; 69543; 69544; 69546; 69547; 59435; 69506;
 69503; 69504; 69505; 69508; 69509; 69507; 28758; 19771;
 20115; 20116; 20114; 20117; 19948; 20113; 20112; 69513;
 69520; 69527; 69534; 69541; 69501; 69440; 69437; 69438;
 69439; 69441; 69442; 55796; 69447; 69444; 69445; 69446;
 69448; 69449; 57006; 69454; 69451; 69452; 69453; 69455;
 69456; 57014; 69461; 69458; 69459; 69460; 69462; 69463;
 58225; 69468; 69465; 69466; 69467; 69469; 69470; 59435;
 69429; 69426; 69427; 69428; 69431; 69432; 69430; 28758;
 19769; 20208; 20209; 20207; 20210; 19948; 20206; 20205;
 69436; 69443; 69450; 69457; 69464; 69424; 69363; 69360;
 69361; 69362; 69364; 69365; 55796; 69370; 69367; 69368;
 69369; 69371; 69372; 57006; 69377; 69374; 69375; 69376;
 69378; 69379; 57014; 69384; 69381; 69382; 69383; 69385;
 69386; 58225; 69391; 69388; 69389; 69390; 69392; 69393;
 59435; 69352; 69349; 69350; 69351; 69354; 69355; 69353;
 28758; 19767; 19994; 19995; 19993; 19996; 19948; 19992;
 19991; 69359; 69366; 69373; 69380; 69387; 69347; 69286;
 69283; 69284; 69285; 69287; 69288; 55796; 69293; 69290;
 69291; 69292; 69294; 69295; 57006; 69300; 69297; 69298;
 69299; 69301; 69302; 57014; 69307; 69304; 69305; 69306;
 69308; 69309; 58225; 69314; 69311; 69312; 69313; 69315;
 69316; 59435; 69275; 69272; 69273; 69274; 69277; 69278;
 69276; 28758; 19765; 20180; 20181; 20179; 20182; 19948;
 20178; 20177; 69282; 69289; 69296; 69303; 69310; 69270].
Definition statements := type_slice ++ CSRPortAddrSourceCones.pmpaddr3_slice ++ CSRPortAddrSourceCones.pmpaddr2_slice ++ CSRPortAddrSourceCones.pmpaddr1_slice ++ CSRPortAddrSourceCones.pmpaddr0_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortAddrSourceCones.pmpaddr3_widths ++ CSRPortAddrSourceCones.pmpaddr2_widths ++ CSRPortAddrSourceCones.pmpaddr1_widths ++ CSRPortAddrSourceCones.pmpaddr0_widths.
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
End CSRPortAddrSourceCertificate.

Module CSRPortAddrSourceEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortAddrSourceCertificate.type_slice CSRPortAddrSourceCertificate.leaves CSRPortAddrSourceCertificate.required CSRPortAddrSourceCertificate.positions CSRPortAddrSourceCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortAddrSourceCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortAddrSourceCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortAddrSourceCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrSourceCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrSourceCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortAddrSourceCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortAddrSourceCertificate.leaves te CSRPortAddrSourceCertificate.initial ->
 CSRPortAddrSourceCones.widths te CSRPortAddrSourceCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortAddrSourceCertificate.type_slice CSRPortAddrSourceCertificate.leaves CSRPortAddrSourceCertificate.initial Nodes CSRPortAddrSourceCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortAddrSourceCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrSourceCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrSourceCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortAddrSourceCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortAddrSourceCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortAddrSourceCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortAddrSourceCones.widths te CSRPortAddrSourceCertificate.required /\
 CSRPortAddrSourceCones.equations choices phase te s CSRPortAddrSourceCones.pmpaddr3_slice /\
 CSRPortAddrSourceCones.equations choices phase te s CSRPortAddrSourceCones.pmpaddr2_slice /\
 CSRPortAddrSourceCones.equations choices phase te s CSRPortAddrSourceCones.pmpaddr1_slice /\
 CSRPortAddrSourceCones.equations choices phase te s CSRPortAddrSourceCones.pmpaddr0_slice.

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
 have All st : List.In st CSRPortAddrSourceCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrSourceCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortAddrSourceCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortAddrSourceCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortAddrSourceCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortAddrSourceCertificate.initial Frame).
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
End CSRPortAddrSourceEvaluation.

Module CSRPortAddrMasks.
Import CSRPortAddrSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.

Definition pmpaddr3_effects (s : Store.t) :=
 (Store.acc (35976%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (35982%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (35987%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (35993%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (35999%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (36030%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79131%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20070%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947))) /\
 (Store.acc (22402%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947))) /\
 (Store.acc (24564%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947))) /\
 (Store.acc (26769%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947))) /\
 (Store.acc (28939%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947))) /\
 (Store.acc (35968%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947))) /\
 (Store.acc (79132%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 947))).
Lemma pmpaddr3_masks choices phase te s :
 equations choices phase te s pmpaddr3_slice -> widths te pmpaddr3_widths ->
 pmpaddr3_effects s.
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
 destruct E as [E36025 E].
 destruct E as [E36027 E].
 destruct E as [E36026 E].
 destruct E as [E36024 E].
 destruct E as [E36023 E].
 destruct E as [E35976 E].
 destruct E as [_ E].
 destruct E as [E36020 E].
 destruct E as [E36022 E].
 destruct E as [E36021 E].
 destruct E as [E36019 E].
 destruct E as [E36018 E].
 destruct E as [E35982 E].
 destruct E as [_ E].
 destruct E as [E36015 E].
 destruct E as [E36017 E].
 destruct E as [E36016 E].
 destruct E as [E36014 E].
 destruct E as [E36013 E].
 destruct E as [E35987 E].
 destruct E as [_ E].
 destruct E as [E36010 E].
 destruct E as [E36012 E].
 destruct E as [E36011 E].
 destruct E as [E36009 E].
 destruct E as [E36008 E].
 destruct E as [E35993 E].
 destruct E as [_ E].
 destruct E as [E36005 E].
 destruct E as [E36007 E].
 destruct E as [E36006 E].
 destruct E as [E36004 E].
 destruct E as [E36003 E].
 destruct E as [E35999 E].
 destruct E as [_ E].
 destruct E as [E36033 E].
 destruct E as [E36036 E].
 destruct E as [E36035 E].
 destruct E as [E36032 E].
 destruct E as [E36031 E].
 destruct E as [E36030 E].
 destruct E as [E36034 E].
 destruct E as [E30773 E].
 destruct E as [E79124 E].
 destruct E as [E79123 E].
 destruct E as [E79121 E].
 destruct E as [E79122 E].
 destruct E as [E79119 E].
 destruct E as [_ E].
 destruct E as [E79120 E].
 destruct E as [E79125 E].
 destruct E as [E20070 E].
 destruct E as [E22402 E].
 destruct E as [E24564 E].
 destruct E as [E26769 E].
 destruct E as [E28939 E].
 destruct E as [E35968 E].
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
 destruct T as [T76537 T].
 destruct T as [T21256 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T36034 T].
 destruct T as [T78909 T].
 have H36025 := full choices phase te s (36025%num) E36025.
 have H36027 := full choices phase te s (36027%num) E36027.
 have H36026 := inverse choices phase te s (36026%num) (36027%num) _ E36026 H36027.
 have H36024 := retained choices phase te s (36024%num) (21256%num) (36026%num) E36024 T21256 H36026.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H36023 := applied choices phase te s (36023%num) (30765%num) (36025%num) E36023 T30765 W30765 H36025.
 have [_ V35976] := join choices phase te s (35976%num) (36024%num) (36023%num) _ _ E35976 H36024 H36023.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V35976.
 have H36020 := full choices phase te s (36020%num) E36020.
 have H36022 := full choices phase te s (36022%num) E36022.
 have H36021 := inverse choices phase te s (36021%num) (36022%num) _ E36021 H36022.
 have H36019 := retained choices phase te s (36019%num) (21256%num) (36021%num) E36019 T21256 H36021.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H36018 := applied choices phase te s (36018%num) (30761%num) (36020%num) E36018 T30761 W30761 H36020.
 have [_ V35982] := join choices phase te s (35982%num) (36019%num) (36018%num) _ _ E35982 H36019 H36018.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V35982.
 have H36015 := full choices phase te s (36015%num) E36015.
 have H36017 := full choices phase te s (36017%num) E36017.
 have H36016 := inverse choices phase te s (36016%num) (36017%num) _ E36016 H36017.
 have H36014 := retained choices phase te s (36014%num) (21256%num) (36016%num) E36014 T21256 H36016.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H36013 := applied choices phase te s (36013%num) (30757%num) (36015%num) E36013 T30757 W30757 H36015.
 have [_ V35987] := join choices phase te s (35987%num) (36014%num) (36013%num) _ _ E35987 H36014 H36013.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V35987.
 have H36010 := full choices phase te s (36010%num) E36010.
 have H36012 := full choices phase te s (36012%num) E36012.
 have H36011 := inverse choices phase te s (36011%num) (36012%num) _ E36011 H36012.
 have H36009 := retained choices phase te s (36009%num) (21256%num) (36011%num) E36009 T21256 H36011.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H36008 := applied choices phase te s (36008%num) (30753%num) (36010%num) E36008 T30753 W30753 H36010.
 have [_ V35993] := join choices phase te s (35993%num) (36009%num) (36008%num) _ _ E35993 H36009 H36008.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V35993.
 have H36005 := full choices phase te s (36005%num) E36005.
 have H36007 := full choices phase te s (36007%num) E36007.
 have H36006 := inverse choices phase te s (36006%num) (36007%num) _ E36006 H36007.
 have H36004 := retained choices phase te s (36004%num) (21256%num) (36006%num) E36004 T21256 H36006.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H36003 := applied choices phase te s (36003%num) (30749%num) (36005%num) E36003 T30749 W30749 H36005.
 have [_ V35999] := join choices phase te s (35999%num) (36004%num) (36003%num) _ _ E35999 H36004 H36003.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V35999.
 have H36033 := full choices phase te s (36033%num) E36033.
 have H36036 := full choices phase te s (36036%num) E36036.
 have H36035 := inverse choices phase te s (36035%num) (36036%num) _ E36035 H36036.
 have H36032 := retained choices phase te s (36032%num) (21256%num) (36035%num) E36032 T21256 H36035.
 have W36034 := node_size choices phase te s (36034%num) _ E36034 T36034.
 have H36031 := applied choices phase te s (36031%num) (36034%num) (36033%num) E36031 T36034 W36034 H36033.
 have [_ V36030] := join choices phase te s (36030%num) (36032%num) (36031%num) _ _ E36030 H36032 H36031.
 rewrite left_id /norm (dut_fit_at_width _ _ W36034) in V36030.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (36034%num) (@Eref VarOrder.T (30773%num)) E36034 Logic.eq_refl.
 change ((Store.acc (36034%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V36030.
 have H79124 := full choices phase te s (79136%num) E79124.
 have H79123 := inverse choices phase te s (79135%num) (79136%num) _ E79123 H79124.
 have H79121 := retained choices phase te s (79133%num) (76549%num) (79135%num) E79121 T76537 H79123.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79122 := applied choices phase te s (79134%num) (78921%num) (79136%num) E79122 T78909 W78909 H79124.
 have [_ V79119] := join choices phase te s (79131%num) (79134%num) (79133%num) _ _ E79119 H79122 H79121.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79119.
 have A79125 := CSRPortDecode.CSRPortDecode.right choices phase te s (79137%num) (78898%num) 12 10 (from_nat 10 947) (Bcomp Beq) E79125 T78886.
 have A20070 := CSRPortDecode.CSRPortDecode.right choices phase te s (20070%num) (19671%num) 12 12 (from_nat 12 947) (Bcomp Beq) E20070 T19671.
 have A22402 := CSRPortDecode.CSRPortDecode.right choices phase te s (22402%num) (19671%num) 12 12 (from_nat 12 947) (Bcomp Beq) E22402 T19671.
 have A24564 := CSRPortDecode.CSRPortDecode.right choices phase te s (24564%num) (19671%num) 12 12 (from_nat 12 947) (Bcomp Beq) E24564 T19671.
 have A26769 := CSRPortDecode.CSRPortDecode.right choices phase te s (26769%num) (19671%num) 12 12 (from_nat 12 947) (Bcomp Beq) E26769 T19671.
 have A28939 := CSRPortDecode.CSRPortDecode.right choices phase te s (28939%num) (19671%num) 12 12 (from_nat 12 947) (Bcomp Beq) E28939 T19671.
 have A35968 := CSRPortDecode.CSRPortDecode.right choices phase te s (35968%num) (19671%num) 12 12 (from_nat 12 947) (Bcomp Beq) E35968 T19671.
 have T79125 : TE.vtyp (79137%num) te = Fuint 1 := proj1 E79125.
 have Gate := gate choices phase te s (79132%num) (79019%num) (79137%num) E79120 T79007 T79125.
 rewrite A79125 in Gate.
 exact (conj V35976 (conj V35982 (conj V35987 (conj V35993 (conj V35999 (conj V36030 (conj V79119 (conj A20070 (conj A22402 (conj A24564 (conj A26769 (conj A28939 (conj A35968 Gate))))))))))))).
Qed.

Definition pmpaddr2_effects (s : Store.t) :=
 (Store.acc (36047%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (36053%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (36058%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (36064%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (36070%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (36101%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79062%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20075%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946))) /\
 (Store.acc (22407%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946))) /\
 (Store.acc (24569%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946))) /\
 (Store.acc (26774%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946))) /\
 (Store.acc (28944%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946))) /\
 (Store.acc (36039%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946))) /\
 (Store.acc (79063%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 946))).
Lemma pmpaddr2_masks choices phase te s :
 equations choices phase te s pmpaddr2_slice -> widths te pmpaddr2_widths ->
 pmpaddr2_effects s.
Proof.
 move=> E T.
 destruct E as [E36096 E].
 destruct E as [E36098 E].
 destruct E as [E36097 E].
 destruct E as [E36095 E].
 destruct E as [E36094 E].
 destruct E as [E36047 E].
 destruct E as [E30765 E].
 destruct E as [E36091 E].
 destruct E as [E36093 E].
 destruct E as [E36092 E].
 destruct E as [E36090 E].
 destruct E as [E36089 E].
 destruct E as [E36053 E].
 destruct E as [E30761 E].
 destruct E as [E36086 E].
 destruct E as [E36088 E].
 destruct E as [E36087 E].
 destruct E as [E36085 E].
 destruct E as [E36084 E].
 destruct E as [E36058 E].
 destruct E as [E30757 E].
 destruct E as [E36081 E].
 destruct E as [E36083 E].
 destruct E as [E36082 E].
 destruct E as [E36080 E].
 destruct E as [E36079 E].
 destruct E as [E36064 E].
 destruct E as [E30753 E].
 destruct E as [E36076 E].
 destruct E as [E36078 E].
 destruct E as [E36077 E].
 destruct E as [E36075 E].
 destruct E as [E36074 E].
 destruct E as [E36070 E].
 destruct E as [E30749 E].
 destruct E as [E36104 E].
 destruct E as [E36107 E].
 destruct E as [E36106 E].
 destruct E as [E36103 E].
 destruct E as [E36102 E].
 destruct E as [E36101 E].
 destruct E as [E36105 E].
 destruct E as [E30773 E].
 destruct E as [E79055 E].
 destruct E as [E79054 E].
 destruct E as [E79052 E].
 destruct E as [E79053 E].
 destruct E as [E79050 E].
 destruct E as [E78909 E].
 destruct E as [E79051 E].
 destruct E as [E79056 E].
 destruct E as [E20075 E].
 destruct E as [E22407 E].
 destruct E as [E24569 E].
 destruct E as [E26774 E].
 destruct E as [E28944 E].
 destruct E as [E36039 E].
 destruct T as [T76539 T].
 destruct T as [T21259 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T36105 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H36096 := full choices phase te s (36096%num) E36096.
 have H36098 := full choices phase te s (36098%num) E36098.
 have H36097 := inverse choices phase te s (36097%num) (36098%num) _ E36097 H36098.
 have H36095 := retained choices phase te s (36095%num) (21259%num) (36097%num) E36095 T21259 H36097.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H36094 := applied choices phase te s (36094%num) (30765%num) (36096%num) E36094 T30765 W30765 H36096.
 have [_ V36047] := join choices phase te s (36047%num) (36095%num) (36094%num) _ _ E36047 H36095 H36094.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V36047.
 have H36091 := full choices phase te s (36091%num) E36091.
 have H36093 := full choices phase te s (36093%num) E36093.
 have H36092 := inverse choices phase te s (36092%num) (36093%num) _ E36092 H36093.
 have H36090 := retained choices phase te s (36090%num) (21259%num) (36092%num) E36090 T21259 H36092.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H36089 := applied choices phase te s (36089%num) (30761%num) (36091%num) E36089 T30761 W30761 H36091.
 have [_ V36053] := join choices phase te s (36053%num) (36090%num) (36089%num) _ _ E36053 H36090 H36089.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V36053.
 have H36086 := full choices phase te s (36086%num) E36086.
 have H36088 := full choices phase te s (36088%num) E36088.
 have H36087 := inverse choices phase te s (36087%num) (36088%num) _ E36087 H36088.
 have H36085 := retained choices phase te s (36085%num) (21259%num) (36087%num) E36085 T21259 H36087.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H36084 := applied choices phase te s (36084%num) (30757%num) (36086%num) E36084 T30757 W30757 H36086.
 have [_ V36058] := join choices phase te s (36058%num) (36085%num) (36084%num) _ _ E36058 H36085 H36084.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V36058.
 have H36081 := full choices phase te s (36081%num) E36081.
 have H36083 := full choices phase te s (36083%num) E36083.
 have H36082 := inverse choices phase te s (36082%num) (36083%num) _ E36082 H36083.
 have H36080 := retained choices phase te s (36080%num) (21259%num) (36082%num) E36080 T21259 H36082.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H36079 := applied choices phase te s (36079%num) (30753%num) (36081%num) E36079 T30753 W30753 H36081.
 have [_ V36064] := join choices phase te s (36064%num) (36080%num) (36079%num) _ _ E36064 H36080 H36079.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V36064.
 have H36076 := full choices phase te s (36076%num) E36076.
 have H36078 := full choices phase te s (36078%num) E36078.
 have H36077 := inverse choices phase te s (36077%num) (36078%num) _ E36077 H36078.
 have H36075 := retained choices phase te s (36075%num) (21259%num) (36077%num) E36075 T21259 H36077.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H36074 := applied choices phase te s (36074%num) (30749%num) (36076%num) E36074 T30749 W30749 H36076.
 have [_ V36070] := join choices phase te s (36070%num) (36075%num) (36074%num) _ _ E36070 H36075 H36074.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V36070.
 have H36104 := full choices phase te s (36104%num) E36104.
 have H36107 := full choices phase te s (36107%num) E36107.
 have H36106 := inverse choices phase te s (36106%num) (36107%num) _ E36106 H36107.
 have H36103 := retained choices phase te s (36103%num) (21259%num) (36106%num) E36103 T21259 H36106.
 have W36105 := node_size choices phase te s (36105%num) _ E36105 T36105.
 have H36102 := applied choices phase te s (36102%num) (36105%num) (36104%num) E36102 T36105 W36105 H36104.
 have [_ V36101] := join choices phase te s (36101%num) (36103%num) (36102%num) _ _ E36101 H36103 H36102.
 rewrite left_id /norm (dut_fit_at_width _ _ W36105) in V36101.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (36105%num) (@Eref VarOrder.T (30773%num)) E36105 Logic.eq_refl.
 change ((Store.acc (36105%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V36101.
 have H79055 := full choices phase te s (79067%num) E79055.
 have H79054 := inverse choices phase te s (79066%num) (79067%num) _ E79054 H79055.
 have H79052 := retained choices phase te s (79064%num) (76551%num) (79066%num) E79052 T76539 H79054.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79053 := applied choices phase te s (79065%num) (78921%num) (79067%num) E79053 T78909 W78909 H79055.
 have [_ V79050] := join choices phase te s (79062%num) (79065%num) (79064%num) _ _ E79050 H79053 H79052.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79050.
 have A79056 := CSRPortDecode.CSRPortDecode.right choices phase te s (79068%num) (78898%num) 12 10 (from_nat 10 946) (Bcomp Beq) E79056 T78886.
 have A20075 := CSRPortDecode.CSRPortDecode.right choices phase te s (20075%num) (19671%num) 12 12 (from_nat 12 946) (Bcomp Beq) E20075 T19671.
 have A22407 := CSRPortDecode.CSRPortDecode.right choices phase te s (22407%num) (19671%num) 12 12 (from_nat 12 946) (Bcomp Beq) E22407 T19671.
 have A24569 := CSRPortDecode.CSRPortDecode.right choices phase te s (24569%num) (19671%num) 12 12 (from_nat 12 946) (Bcomp Beq) E24569 T19671.
 have A26774 := CSRPortDecode.CSRPortDecode.right choices phase te s (26774%num) (19671%num) 12 12 (from_nat 12 946) (Bcomp Beq) E26774 T19671.
 have A28944 := CSRPortDecode.CSRPortDecode.right choices phase te s (28944%num) (19671%num) 12 12 (from_nat 12 946) (Bcomp Beq) E28944 T19671.
 have A36039 := CSRPortDecode.CSRPortDecode.right choices phase te s (36039%num) (19671%num) 12 12 (from_nat 12 946) (Bcomp Beq) E36039 T19671.
 have T79056 : TE.vtyp (79068%num) te = Fuint 1 := proj1 E79056.
 have Gate := gate choices phase te s (79063%num) (79019%num) (79068%num) E79051 T79007 T79056.
 rewrite A79056 in Gate.
 exact (conj V36047 (conj V36053 (conj V36058 (conj V36064 (conj V36070 (conj V36101 (conj V79050 (conj A20075 (conj A22407 (conj A24569 (conj A26774 (conj A28944 (conj A36039 Gate))))))))))))).
Qed.

Definition pmpaddr1_effects (s : Store.t) :=
 (Store.acc (36118%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (36124%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (36129%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (36135%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (36141%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (36172%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79227%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20080%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945))) /\
 (Store.acc (22412%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945))) /\
 (Store.acc (24574%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945))) /\
 (Store.acc (26779%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945))) /\
 (Store.acc (28949%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945))) /\
 (Store.acc (36110%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945))) /\
 (Store.acc (79228%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 945))).
Lemma pmpaddr1_masks choices phase te s :
 equations choices phase te s pmpaddr1_slice -> widths te pmpaddr1_widths ->
 pmpaddr1_effects s.
Proof.
 move=> E T.
 destruct E as [E36167 E].
 destruct E as [E36169 E].
 destruct E as [E36168 E].
 destruct E as [E36166 E].
 destruct E as [E36165 E].
 destruct E as [E36118 E].
 destruct E as [E30765 E].
 destruct E as [E36162 E].
 destruct E as [E36164 E].
 destruct E as [E36163 E].
 destruct E as [E36161 E].
 destruct E as [E36160 E].
 destruct E as [E36124 E].
 destruct E as [E30761 E].
 destruct E as [E36157 E].
 destruct E as [E36159 E].
 destruct E as [E36158 E].
 destruct E as [E36156 E].
 destruct E as [E36155 E].
 destruct E as [E36129 E].
 destruct E as [E30757 E].
 destruct E as [E36152 E].
 destruct E as [E36154 E].
 destruct E as [E36153 E].
 destruct E as [E36151 E].
 destruct E as [E36150 E].
 destruct E as [E36135 E].
 destruct E as [E30753 E].
 destruct E as [E36147 E].
 destruct E as [E36149 E].
 destruct E as [E36148 E].
 destruct E as [E36146 E].
 destruct E as [E36145 E].
 destruct E as [E36141 E].
 destruct E as [E30749 E].
 destruct E as [E36175 E].
 destruct E as [E36178 E].
 destruct E as [E36177 E].
 destruct E as [E36174 E].
 destruct E as [E36173 E].
 destruct E as [E36172 E].
 destruct E as [E36176 E].
 destruct E as [E30773 E].
 destruct E as [E79220 E].
 destruct E as [E79219 E].
 destruct E as [E79217 E].
 destruct E as [E79218 E].
 destruct E as [E79215 E].
 destruct E as [E78909 E].
 destruct E as [E79216 E].
 destruct E as [E79221 E].
 destruct E as [E20080 E].
 destruct E as [E22412 E].
 destruct E as [E24574 E].
 destruct E as [E26779 E].
 destruct E as [E28949 E].
 destruct E as [E36110 E].
 destruct T as [T76541 T].
 destruct T as [T21262 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T36176 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H36167 := full choices phase te s (36167%num) E36167.
 have H36169 := full choices phase te s (36169%num) E36169.
 have H36168 := inverse choices phase te s (36168%num) (36169%num) _ E36168 H36169.
 have H36166 := retained choices phase te s (36166%num) (21262%num) (36168%num) E36166 T21262 H36168.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H36165 := applied choices phase te s (36165%num) (30765%num) (36167%num) E36165 T30765 W30765 H36167.
 have [_ V36118] := join choices phase te s (36118%num) (36166%num) (36165%num) _ _ E36118 H36166 H36165.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V36118.
 have H36162 := full choices phase te s (36162%num) E36162.
 have H36164 := full choices phase te s (36164%num) E36164.
 have H36163 := inverse choices phase te s (36163%num) (36164%num) _ E36163 H36164.
 have H36161 := retained choices phase te s (36161%num) (21262%num) (36163%num) E36161 T21262 H36163.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H36160 := applied choices phase te s (36160%num) (30761%num) (36162%num) E36160 T30761 W30761 H36162.
 have [_ V36124] := join choices phase te s (36124%num) (36161%num) (36160%num) _ _ E36124 H36161 H36160.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V36124.
 have H36157 := full choices phase te s (36157%num) E36157.
 have H36159 := full choices phase te s (36159%num) E36159.
 have H36158 := inverse choices phase te s (36158%num) (36159%num) _ E36158 H36159.
 have H36156 := retained choices phase te s (36156%num) (21262%num) (36158%num) E36156 T21262 H36158.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H36155 := applied choices phase te s (36155%num) (30757%num) (36157%num) E36155 T30757 W30757 H36157.
 have [_ V36129] := join choices phase te s (36129%num) (36156%num) (36155%num) _ _ E36129 H36156 H36155.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V36129.
 have H36152 := full choices phase te s (36152%num) E36152.
 have H36154 := full choices phase te s (36154%num) E36154.
 have H36153 := inverse choices phase te s (36153%num) (36154%num) _ E36153 H36154.
 have H36151 := retained choices phase te s (36151%num) (21262%num) (36153%num) E36151 T21262 H36153.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H36150 := applied choices phase te s (36150%num) (30753%num) (36152%num) E36150 T30753 W30753 H36152.
 have [_ V36135] := join choices phase te s (36135%num) (36151%num) (36150%num) _ _ E36135 H36151 H36150.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V36135.
 have H36147 := full choices phase te s (36147%num) E36147.
 have H36149 := full choices phase te s (36149%num) E36149.
 have H36148 := inverse choices phase te s (36148%num) (36149%num) _ E36148 H36149.
 have H36146 := retained choices phase te s (36146%num) (21262%num) (36148%num) E36146 T21262 H36148.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H36145 := applied choices phase te s (36145%num) (30749%num) (36147%num) E36145 T30749 W30749 H36147.
 have [_ V36141] := join choices phase te s (36141%num) (36146%num) (36145%num) _ _ E36141 H36146 H36145.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V36141.
 have H36175 := full choices phase te s (36175%num) E36175.
 have H36178 := full choices phase te s (36178%num) E36178.
 have H36177 := inverse choices phase te s (36177%num) (36178%num) _ E36177 H36178.
 have H36174 := retained choices phase te s (36174%num) (21262%num) (36177%num) E36174 T21262 H36177.
 have W36176 := node_size choices phase te s (36176%num) _ E36176 T36176.
 have H36173 := applied choices phase te s (36173%num) (36176%num) (36175%num) E36173 T36176 W36176 H36175.
 have [_ V36172] := join choices phase te s (36172%num) (36174%num) (36173%num) _ _ E36172 H36174 H36173.
 rewrite left_id /norm (dut_fit_at_width _ _ W36176) in V36172.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (36176%num) (@Eref VarOrder.T (30773%num)) E36176 Logic.eq_refl.
 change ((Store.acc (36176%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V36172.
 have H79220 := full choices phase te s (79232%num) E79220.
 have H79219 := inverse choices phase te s (79231%num) (79232%num) _ E79219 H79220.
 have H79217 := retained choices phase te s (79229%num) (76553%num) (79231%num) E79217 T76541 H79219.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79218 := applied choices phase te s (79230%num) (78921%num) (79232%num) E79218 T78909 W78909 H79220.
 have [_ V79215] := join choices phase te s (79227%num) (79230%num) (79229%num) _ _ E79215 H79218 H79217.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79215.
 have A79221 := CSRPortDecode.CSRPortDecode.right choices phase te s (79233%num) (78898%num) 12 10 (from_nat 10 945) (Bcomp Beq) E79221 T78886.
 have A20080 := CSRPortDecode.CSRPortDecode.right choices phase te s (20080%num) (19671%num) 12 12 (from_nat 12 945) (Bcomp Beq) E20080 T19671.
 have A22412 := CSRPortDecode.CSRPortDecode.right choices phase te s (22412%num) (19671%num) 12 12 (from_nat 12 945) (Bcomp Beq) E22412 T19671.
 have A24574 := CSRPortDecode.CSRPortDecode.right choices phase te s (24574%num) (19671%num) 12 12 (from_nat 12 945) (Bcomp Beq) E24574 T19671.
 have A26779 := CSRPortDecode.CSRPortDecode.right choices phase te s (26779%num) (19671%num) 12 12 (from_nat 12 945) (Bcomp Beq) E26779 T19671.
 have A28949 := CSRPortDecode.CSRPortDecode.right choices phase te s (28949%num) (19671%num) 12 12 (from_nat 12 945) (Bcomp Beq) E28949 T19671.
 have A36110 := CSRPortDecode.CSRPortDecode.right choices phase te s (36110%num) (19671%num) 12 12 (from_nat 12 945) (Bcomp Beq) E36110 T19671.
 have T79221 : TE.vtyp (79233%num) te = Fuint 1 := proj1 E79221.
 have Gate := gate choices phase te s (79228%num) (79019%num) (79233%num) E79216 T79007 T79221.
 rewrite A79221 in Gate.
 exact (conj V36118 (conj V36124 (conj V36129 (conj V36135 (conj V36141 (conj V36172 (conj V79215 (conj A20080 (conj A22412 (conj A24574 (conj A26779 (conj A28949 (conj A36110 Gate))))))))))))).
Qed.

Definition pmpaddr0_effects (s : Store.t) :=
 (Store.acc (36189%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (36195%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (36200%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (36206%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (36212%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (36243%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79089%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20085%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944))) /\
 (Store.acc (22417%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944))) /\
 (Store.acc (24579%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944))) /\
 (Store.acc (26784%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944))) /\
 (Store.acc (28954%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944))) /\
 (Store.acc (36181%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944))) /\
 (Store.acc (79090%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 944))).
Lemma pmpaddr0_masks choices phase te s :
 equations choices phase te s pmpaddr0_slice -> widths te pmpaddr0_widths ->
 pmpaddr0_effects s.
Proof.
 move=> E T.
 destruct E as [E36238 E].
 destruct E as [E36240 E].
 destruct E as [E36239 E].
 destruct E as [E36237 E].
 destruct E as [E36236 E].
 destruct E as [E36189 E].
 destruct E as [E30765 E].
 destruct E as [E36233 E].
 destruct E as [E36235 E].
 destruct E as [E36234 E].
 destruct E as [E36232 E].
 destruct E as [E36231 E].
 destruct E as [E36195 E].
 destruct E as [E30761 E].
 destruct E as [E36228 E].
 destruct E as [E36230 E].
 destruct E as [E36229 E].
 destruct E as [E36227 E].
 destruct E as [E36226 E].
 destruct E as [E36200 E].
 destruct E as [E30757 E].
 destruct E as [E36223 E].
 destruct E as [E36225 E].
 destruct E as [E36224 E].
 destruct E as [E36222 E].
 destruct E as [E36221 E].
 destruct E as [E36206 E].
 destruct E as [E30753 E].
 destruct E as [E36218 E].
 destruct E as [E36220 E].
 destruct E as [E36219 E].
 destruct E as [E36217 E].
 destruct E as [E36216 E].
 destruct E as [E36212 E].
 destruct E as [E30749 E].
 destruct E as [E36246 E].
 destruct E as [E36249 E].
 destruct E as [E36248 E].
 destruct E as [E36245 E].
 destruct E as [E36244 E].
 destruct E as [E36243 E].
 destruct E as [E36247 E].
 destruct E as [E30773 E].
 destruct E as [E79082 E].
 destruct E as [E79081 E].
 destruct E as [E79079 E].
 destruct E as [E79080 E].
 destruct E as [E79077 E].
 destruct E as [E78909 E].
 destruct E as [E79078 E].
 destruct E as [E79083 E].
 destruct E as [E20085 E].
 destruct E as [E22417 E].
 destruct E as [E24579 E].
 destruct E as [E26784 E].
 destruct E as [E28954 E].
 destruct E as [E36181 E].
 destruct T as [T76543 T].
 destruct T as [T21265 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T36247 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H36238 := full choices phase te s (36238%num) E36238.
 have H36240 := full choices phase te s (36240%num) E36240.
 have H36239 := inverse choices phase te s (36239%num) (36240%num) _ E36239 H36240.
 have H36237 := retained choices phase te s (36237%num) (21265%num) (36239%num) E36237 T21265 H36239.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H36236 := applied choices phase te s (36236%num) (30765%num) (36238%num) E36236 T30765 W30765 H36238.
 have [_ V36189] := join choices phase te s (36189%num) (36237%num) (36236%num) _ _ E36189 H36237 H36236.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V36189.
 have H36233 := full choices phase te s (36233%num) E36233.
 have H36235 := full choices phase te s (36235%num) E36235.
 have H36234 := inverse choices phase te s (36234%num) (36235%num) _ E36234 H36235.
 have H36232 := retained choices phase te s (36232%num) (21265%num) (36234%num) E36232 T21265 H36234.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H36231 := applied choices phase te s (36231%num) (30761%num) (36233%num) E36231 T30761 W30761 H36233.
 have [_ V36195] := join choices phase te s (36195%num) (36232%num) (36231%num) _ _ E36195 H36232 H36231.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V36195.
 have H36228 := full choices phase te s (36228%num) E36228.
 have H36230 := full choices phase te s (36230%num) E36230.
 have H36229 := inverse choices phase te s (36229%num) (36230%num) _ E36229 H36230.
 have H36227 := retained choices phase te s (36227%num) (21265%num) (36229%num) E36227 T21265 H36229.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H36226 := applied choices phase te s (36226%num) (30757%num) (36228%num) E36226 T30757 W30757 H36228.
 have [_ V36200] := join choices phase te s (36200%num) (36227%num) (36226%num) _ _ E36200 H36227 H36226.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V36200.
 have H36223 := full choices phase te s (36223%num) E36223.
 have H36225 := full choices phase te s (36225%num) E36225.
 have H36224 := inverse choices phase te s (36224%num) (36225%num) _ E36224 H36225.
 have H36222 := retained choices phase te s (36222%num) (21265%num) (36224%num) E36222 T21265 H36224.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H36221 := applied choices phase te s (36221%num) (30753%num) (36223%num) E36221 T30753 W30753 H36223.
 have [_ V36206] := join choices phase te s (36206%num) (36222%num) (36221%num) _ _ E36206 H36222 H36221.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V36206.
 have H36218 := full choices phase te s (36218%num) E36218.
 have H36220 := full choices phase te s (36220%num) E36220.
 have H36219 := inverse choices phase te s (36219%num) (36220%num) _ E36219 H36220.
 have H36217 := retained choices phase te s (36217%num) (21265%num) (36219%num) E36217 T21265 H36219.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H36216 := applied choices phase te s (36216%num) (30749%num) (36218%num) E36216 T30749 W30749 H36218.
 have [_ V36212] := join choices phase te s (36212%num) (36217%num) (36216%num) _ _ E36212 H36217 H36216.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V36212.
 have H36246 := full choices phase te s (36246%num) E36246.
 have H36249 := full choices phase te s (36249%num) E36249.
 have H36248 := inverse choices phase te s (36248%num) (36249%num) _ E36248 H36249.
 have H36245 := retained choices phase te s (36245%num) (21265%num) (36248%num) E36245 T21265 H36248.
 have W36247 := node_size choices phase te s (36247%num) _ E36247 T36247.
 have H36244 := applied choices phase te s (36244%num) (36247%num) (36246%num) E36244 T36247 W36247 H36246.
 have [_ V36243] := join choices phase te s (36243%num) (36245%num) (36244%num) _ _ E36243 H36245 H36244.
 rewrite left_id /norm (dut_fit_at_width _ _ W36247) in V36243.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (36247%num) (@Eref VarOrder.T (30773%num)) E36247 Logic.eq_refl.
 change ((Store.acc (36247%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V36243.
 have H79082 := full choices phase te s (79094%num) E79082.
 have H79081 := inverse choices phase te s (79093%num) (79094%num) _ E79081 H79082.
 have H79079 := retained choices phase te s (79091%num) (76555%num) (79093%num) E79079 T76543 H79081.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79080 := applied choices phase te s (79092%num) (78921%num) (79094%num) E79080 T78909 W78909 H79082.
 have [_ V79077] := join choices phase te s (79089%num) (79092%num) (79091%num) _ _ E79077 H79080 H79079.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79077.
 have A79083 := CSRPortDecode.CSRPortDecode.right choices phase te s (79095%num) (78898%num) 12 10 (from_nat 10 944) (Bcomp Beq) E79083 T78886.
 have A20085 := CSRPortDecode.CSRPortDecode.right choices phase te s (20085%num) (19671%num) 12 12 (from_nat 12 944) (Bcomp Beq) E20085 T19671.
 have A22417 := CSRPortDecode.CSRPortDecode.right choices phase te s (22417%num) (19671%num) 12 12 (from_nat 12 944) (Bcomp Beq) E22417 T19671.
 have A24579 := CSRPortDecode.CSRPortDecode.right choices phase te s (24579%num) (19671%num) 12 12 (from_nat 12 944) (Bcomp Beq) E24579 T19671.
 have A26784 := CSRPortDecode.CSRPortDecode.right choices phase te s (26784%num) (19671%num) 12 12 (from_nat 12 944) (Bcomp Beq) E26784 T19671.
 have A28954 := CSRPortDecode.CSRPortDecode.right choices phase te s (28954%num) (19671%num) 12 12 (from_nat 12 944) (Bcomp Beq) E28954 T19671.
 have A36181 := CSRPortDecode.CSRPortDecode.right choices phase te s (36181%num) (19671%num) 12 12 (from_nat 12 944) (Bcomp Beq) E36181 T19671.
 have T79083 : TE.vtyp (79095%num) te = Fuint 1 := proj1 E79083.
 have Gate := gate choices phase te s (79090%num) (79019%num) (79095%num) E79078 T79007 T79083.
 rewrite A79083 in Gate.
 exact (conj V36189 (conj V36195 (conj V36200 (conj V36206 (conj V36212 (conj V36243 (conj V79077 (conj A20085 (conj A22417 (conj A24579 (conj A26784 (conj A28954 (conj A36181 Gate))))))))))))).
Qed.

End CSRPortAddrMasks.

Module CSRPortAddrIntent.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortAddrMasks CSRPortWrites.CSRPortWrites GroupWrites.
(* Match control flow and source operands before the write-data ALU.
   The reference decode tests the instruction's opcode and funct3.
   Valid, legality, CSR presence and write suppression are control inputs. *)
Definition branch (condition:bool) (l r:option request) := if condition then l else r.
Lemma route s c condition l r x y :
 condition = active s c -> option_map data l = x -> option_map data r = y ->
 option_map data (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.


Definition pmpaddr3_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 947))))
 then Some (ex_request s) else None.
Definition pmpaddr3_reference (s:Store.t) : option request :=
 let e36002 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op0 s)) None in
 let e36001 := branch (active s (30706%num)) e36002 None in
 let e36000 := branch (active s (30666%num)) e36001 None in
 let e35994 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36000 None in
 let e35998 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op1 s)) e35994 in
 let e35997 := branch (active s (28545%num)) e35998 e35994 in
 let e35996 := branch (active s (28538%num)) e35997 e35994 in
 let e35995 := branch (active s (28500%num)) e35996 e35994 in
 let e35988 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e35995 e35994 in
 let e35992 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op2 s)) e35988 in
 let e35991 := branch (active s (26375%num)) e35992 e35988 in
 let e35990 := branch (active s (26368%num)) e35991 e35988 in
 let e35989 := branch (active s (26329%num)) e35990 e35988 in
 let e35983 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e35989 e35988 in
 let e35986 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op3 s)) e35983 in
 let e35985 := branch (active s (24168%num)) e35986 e35983 in
 let e35984 := branch (active s (24129%num)) e35985 e35983 in
 let e35977 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e35984 e35983 in
 let e35981 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op4 s)) e35977 in
 let e35980 := branch (active s (22008%num)) e35981 e35977 in
 let e35979 := branch (active s (22003%num)) e35980 e35977 in
 let e35978 := branch (active s (21965%num)) e35979 e35977 in
 let e35971 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e35978 e35977 in
 let e35975 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op5 s)) e35971 in
 let e35974 := branch (active s (19676%num)) e35975 e35971 in
 let e35973 := branch (active s (19670%num)) e35974 e35971 in
 let e35972 := branch (active s (19631%num)) e35973 e35971 in
 let e35970 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e35972 e35971 in
 let e35969 := branch (active s (11610%num)) e35970 None in
 e35969.
Lemma pmpaddr3_projection s : operands s -> pmpaddr3_effects s ->
 option_map data (pmpaddr3_issue s) = issue s (79132%num) (79131%num) /\
 option_map data (pmpaddr3_reference s) = pmpaddr3_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M35976 [M35982 [M35987 [M35993 [M35999 [M36030 [M79119 [C20070 [C22402 [C24564 [C26769 [C28939 [C35968 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpaddr3_issue,choose,active. rewrite Gate M79119 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 947))))).
 - have H21256 : option_map data None = None by reflexivity.
   have H35976 : option_map data (Some (op5 s)) = Some (Store.acc (35976%num) s) by rewrite M35976 R5.
   have H35982 : option_map data (Some (op4 s)) = Some (Store.acc (35982%num) s) by rewrite M35982 R4.
   have H35987 : option_map data (Some (op3 s)) = Some (Store.acc (35987%num) s) by rewrite M35987 R3.
   have H35993 : option_map data (Some (op2 s)) = Some (Store.acc (35993%num) s) by rewrite M35993 R2.
   have H35999 : option_map data (Some (op1 s)) = Some (Store.acc (35999%num) s) by rewrite M35999 R1.
   have H36030 : option_map data (Some (op0 s)) = Some (Store.acc (36030%num) s) by rewrite M36030 R0.
   have G35968 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) = active s (35968%num) by rewrite /active C35968.
   pose e36002 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op0 s)) None.
   pose a36002 := choose s (35968%num) (Some (Store.acc (36030%num) s)) None.
   have H36002 : option_map data e36002 = a36002 := route s (35968%num) _ (Some (op0 s)) None (Some (Store.acc (36030%num) s)) None G35968 H36030 H21256.
   pose e36001 := branch (active s (30706%num)) e36002 None.
   pose a36001 := choose s (30706%num) a36002 None.
   have H36001 : option_map data e36001 = a36001 := route s (30706%num) (active s (30706%num)) e36002 None a36002 None Logic.eq_refl H36002 H21256.
   pose e36000 := branch (active s (30666%num)) e36001 None.
   pose a36000 := choose s (30666%num) a36001 None.
   have H36000 : option_map data e36000 = a36000 := route s (30666%num) (active s (30666%num)) e36001 None a36001 None Logic.eq_refl H36001 H21256.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e35994 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36000 None.
   pose a35994 := choose s (30588%num) a36000 None.
   have H35994 : option_map data e35994 = a35994 := route s (30588%num) _ e36000 None a36000 None G30588 H36000 H21256.
   have G28939 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) = active s (28939%num) by rewrite /active C28939.
   pose e35998 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op1 s)) e35994.
   pose a35998 := choose s (28939%num) (Some (Store.acc (35999%num) s)) a35994.
   have H35998 : option_map data e35998 = a35998 := route s (28939%num) _ (Some (op1 s)) e35994 (Some (Store.acc (35999%num) s)) a35994 G28939 H35999 H35994.
   pose e35997 := branch (active s (28545%num)) e35998 e35994.
   pose a35997 := choose s (28545%num) a35998 a35994.
   have H35997 : option_map data e35997 = a35997 := route s (28545%num) (active s (28545%num)) e35998 e35994 a35998 a35994 Logic.eq_refl H35998 H35994.
   pose e35996 := branch (active s (28538%num)) e35997 e35994.
   pose a35996 := choose s (28538%num) a35997 a35994.
   have H35996 : option_map data e35996 = a35996 := route s (28538%num) (active s (28538%num)) e35997 e35994 a35997 a35994 Logic.eq_refl H35997 H35994.
   pose e35995 := branch (active s (28500%num)) e35996 e35994.
   pose a35995 := choose s (28500%num) a35996 a35994.
   have H35995 : option_map data e35995 = a35995 := route s (28500%num) (active s (28500%num)) e35996 e35994 a35996 a35994 Logic.eq_refl H35996 H35994.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e35988 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e35995 e35994.
   pose a35988 := choose s (28418%num) a35995 a35994.
   have H35988 : option_map data e35988 = a35988 := route s (28418%num) _ e35995 e35994 a35995 a35994 G28418 H35995 H35994.
   have G26769 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) = active s (26769%num) by rewrite /active C26769.
   pose e35992 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op2 s)) e35988.
   pose a35992 := choose s (26769%num) (Some (Store.acc (35993%num) s)) a35988.
   have H35992 : option_map data e35992 = a35992 := route s (26769%num) _ (Some (op2 s)) e35988 (Some (Store.acc (35993%num) s)) a35988 G26769 H35993 H35988.
   pose e35991 := branch (active s (26375%num)) e35992 e35988.
   pose a35991 := choose s (26375%num) a35992 a35988.
   have H35991 : option_map data e35991 = a35991 := route s (26375%num) (active s (26375%num)) e35992 e35988 a35992 a35988 Logic.eq_refl H35992 H35988.
   pose e35990 := branch (active s (26368%num)) e35991 e35988.
   pose a35990 := choose s (26368%num) a35991 a35988.
   have H35990 : option_map data e35990 = a35990 := route s (26368%num) (active s (26368%num)) e35991 e35988 a35991 a35988 Logic.eq_refl H35991 H35988.
   pose e35989 := branch (active s (26329%num)) e35990 e35988.
   pose a35989 := choose s (26329%num) a35990 a35988.
   have H35989 : option_map data e35989 = a35989 := route s (26329%num) (active s (26329%num)) e35990 e35988 a35990 a35988 Logic.eq_refl H35990 H35988.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e35983 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e35989 e35988.
   pose a35983 := choose s (26247%num) a35989 a35988.
   have H35983 : option_map data e35983 = a35983 := route s (26247%num) _ e35989 e35988 a35989 a35988 G26247 H35989 H35988.
   have G24564 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) = active s (24564%num) by rewrite /active C24564.
   pose e35986 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op3 s)) e35983.
   pose a35986 := choose s (24564%num) (Some (Store.acc (35987%num) s)) a35983.
   have H35986 : option_map data e35986 = a35986 := route s (24564%num) _ (Some (op3 s)) e35983 (Some (Store.acc (35987%num) s)) a35983 G24564 H35987 H35983.
   pose e35985 := branch (active s (24168%num)) e35986 e35983.
   pose a35985 := choose s (24168%num) a35986 a35983.
   have H35985 : option_map data e35985 = a35985 := route s (24168%num) (active s (24168%num)) e35986 e35983 a35986 a35983 Logic.eq_refl H35986 H35983.
   pose e35984 := branch (active s (24129%num)) e35985 e35983.
   pose a35984 := choose s (24129%num) a35985 a35983.
   have H35984 : option_map data e35984 = a35984 := route s (24129%num) (active s (24129%num)) e35985 e35983 a35985 a35983 Logic.eq_refl H35985 H35983.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e35977 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e35984 e35983.
   pose a35977 := choose s (24051%num) a35984 a35983.
   have H35977 : option_map data e35977 = a35977 := route s (24051%num) _ e35984 e35983 a35984 a35983 G24051 H35984 H35983.
   have G22402 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) = active s (22402%num) by rewrite /active C22402.
   pose e35981 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op4 s)) e35977.
   pose a35981 := choose s (22402%num) (Some (Store.acc (35982%num) s)) a35977.
   have H35981 : option_map data e35981 = a35981 := route s (22402%num) _ (Some (op4 s)) e35977 (Some (Store.acc (35982%num) s)) a35977 G22402 H35982 H35977.
   pose e35980 := branch (active s (22008%num)) e35981 e35977.
   pose a35980 := choose s (22008%num) a35981 a35977.
   have H35980 : option_map data e35980 = a35980 := route s (22008%num) (active s (22008%num)) e35981 e35977 a35981 a35977 Logic.eq_refl H35981 H35977.
   pose e35979 := branch (active s (22003%num)) e35980 e35977.
   pose a35979 := choose s (22003%num) a35980 a35977.
   have H35979 : option_map data e35979 = a35979 := route s (22003%num) (active s (22003%num)) e35980 e35977 a35980 a35977 Logic.eq_refl H35980 H35977.
   pose e35978 := branch (active s (21965%num)) e35979 e35977.
   pose a35978 := choose s (21965%num) a35979 a35977.
   have H35978 : option_map data e35978 = a35978 := route s (21965%num) (active s (21965%num)) e35979 e35977 a35979 a35977 Logic.eq_refl H35979 H35977.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e35971 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e35978 e35977.
   pose a35971 := choose s (21887%num) a35978 a35977.
   have H35971 : option_map data e35971 = a35971 := route s (21887%num) _ e35978 e35977 a35978 a35977 G21887 H35978 H35977.
   have G20070 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) = active s (20070%num) by rewrite /active C20070.
   pose e35975 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 947)))) (Some (op5 s)) e35971.
   pose a35975 := choose s (20070%num) (Some (Store.acc (35976%num) s)) a35971.
   have H35975 : option_map data e35975 = a35975 := route s (20070%num) _ (Some (op5 s)) e35971 (Some (Store.acc (35976%num) s)) a35971 G20070 H35976 H35971.
   pose e35974 := branch (active s (19676%num)) e35975 e35971.
   pose a35974 := choose s (19676%num) a35975 a35971.
   have H35974 : option_map data e35974 = a35974 := route s (19676%num) (active s (19676%num)) e35975 e35971 a35975 a35971 Logic.eq_refl H35975 H35971.
   pose e35973 := branch (active s (19670%num)) e35974 e35971.
   pose a35973 := choose s (19670%num) a35974 a35971.
   have H35973 : option_map data e35973 = a35973 := route s (19670%num) (active s (19670%num)) e35974 e35971 a35974 a35971 Logic.eq_refl H35974 H35971.
   pose e35972 := branch (active s (19631%num)) e35973 e35971.
   pose a35972 := choose s (19631%num) a35973 a35971.
   have H35972 : option_map data e35972 = a35972 := route s (19631%num) (active s (19631%num)) e35973 e35971 a35973 a35971 Logic.eq_refl H35973 H35971.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e35970 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e35972 e35971.
   pose a35970 := choose s (19553%num) a35972 a35971.
   have H35970 : option_map data e35970 = a35970 := route s (19553%num) _ e35972 e35971 a35972 a35971 G19553 H35972 H35971.
   pose e35969 := branch (active s (11610%num)) e35970 None.
   pose a35969 := choose s (11610%num) a35970 None.
   have H35969 : option_map data e35969 = a35969 := route s (11610%num) (active s (11610%num)) e35970 None a35970 None Logic.eq_refl H35970 H21256.
   exact H35969.
Qed.
Definition pmpaddr2_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 946))))
 then Some (ex_request s) else None.
Definition pmpaddr2_reference (s:Store.t) : option request :=
 let e36073 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op0 s)) None in
 let e36072 := branch (active s (30706%num)) e36073 None in
 let e36071 := branch (active s (30666%num)) e36072 None in
 let e36065 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36071 None in
 let e36069 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op1 s)) e36065 in
 let e36068 := branch (active s (28545%num)) e36069 e36065 in
 let e36067 := branch (active s (28538%num)) e36068 e36065 in
 let e36066 := branch (active s (28500%num)) e36067 e36065 in
 let e36059 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36066 e36065 in
 let e36063 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op2 s)) e36059 in
 let e36062 := branch (active s (26375%num)) e36063 e36059 in
 let e36061 := branch (active s (26368%num)) e36062 e36059 in
 let e36060 := branch (active s (26329%num)) e36061 e36059 in
 let e36054 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36060 e36059 in
 let e36057 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op3 s)) e36054 in
 let e36056 := branch (active s (24168%num)) e36057 e36054 in
 let e36055 := branch (active s (24129%num)) e36056 e36054 in
 let e36048 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36055 e36054 in
 let e36052 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op4 s)) e36048 in
 let e36051 := branch (active s (22008%num)) e36052 e36048 in
 let e36050 := branch (active s (22003%num)) e36051 e36048 in
 let e36049 := branch (active s (21965%num)) e36050 e36048 in
 let e36042 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36049 e36048 in
 let e36046 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op5 s)) e36042 in
 let e36045 := branch (active s (19676%num)) e36046 e36042 in
 let e36044 := branch (active s (19670%num)) e36045 e36042 in
 let e36043 := branch (active s (19631%num)) e36044 e36042 in
 let e36041 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36043 e36042 in
 let e36040 := branch (active s (11610%num)) e36041 None in
 e36040.
Lemma pmpaddr2_projection s : operands s -> pmpaddr2_effects s ->
 option_map data (pmpaddr2_issue s) = issue s (79063%num) (79062%num) /\
 option_map data (pmpaddr2_reference s) = pmpaddr2_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M36047 [M36053 [M36058 [M36064 [M36070 [M36101 [M79050 [C20075 [C22407 [C24569 [C26774 [C28944 [C36039 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpaddr2_issue,choose,active. rewrite Gate M79050 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 946))))).
 - have H21259 : option_map data None = None by reflexivity.
   have H36047 : option_map data (Some (op5 s)) = Some (Store.acc (36047%num) s) by rewrite M36047 R5.
   have H36053 : option_map data (Some (op4 s)) = Some (Store.acc (36053%num) s) by rewrite M36053 R4.
   have H36058 : option_map data (Some (op3 s)) = Some (Store.acc (36058%num) s) by rewrite M36058 R3.
   have H36064 : option_map data (Some (op2 s)) = Some (Store.acc (36064%num) s) by rewrite M36064 R2.
   have H36070 : option_map data (Some (op1 s)) = Some (Store.acc (36070%num) s) by rewrite M36070 R1.
   have H36101 : option_map data (Some (op0 s)) = Some (Store.acc (36101%num) s) by rewrite M36101 R0.
   have G36039 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) = active s (36039%num) by rewrite /active C36039.
   pose e36073 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op0 s)) None.
   pose a36073 := choose s (36039%num) (Some (Store.acc (36101%num) s)) None.
   have H36073 : option_map data e36073 = a36073 := route s (36039%num) _ (Some (op0 s)) None (Some (Store.acc (36101%num) s)) None G36039 H36101 H21259.
   pose e36072 := branch (active s (30706%num)) e36073 None.
   pose a36072 := choose s (30706%num) a36073 None.
   have H36072 : option_map data e36072 = a36072 := route s (30706%num) (active s (30706%num)) e36073 None a36073 None Logic.eq_refl H36073 H21259.
   pose e36071 := branch (active s (30666%num)) e36072 None.
   pose a36071 := choose s (30666%num) a36072 None.
   have H36071 : option_map data e36071 = a36071 := route s (30666%num) (active s (30666%num)) e36072 None a36072 None Logic.eq_refl H36072 H21259.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e36065 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36071 None.
   pose a36065 := choose s (30588%num) a36071 None.
   have H36065 : option_map data e36065 = a36065 := route s (30588%num) _ e36071 None a36071 None G30588 H36071 H21259.
   have G28944 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) = active s (28944%num) by rewrite /active C28944.
   pose e36069 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op1 s)) e36065.
   pose a36069 := choose s (28944%num) (Some (Store.acc (36070%num) s)) a36065.
   have H36069 : option_map data e36069 = a36069 := route s (28944%num) _ (Some (op1 s)) e36065 (Some (Store.acc (36070%num) s)) a36065 G28944 H36070 H36065.
   pose e36068 := branch (active s (28545%num)) e36069 e36065.
   pose a36068 := choose s (28545%num) a36069 a36065.
   have H36068 : option_map data e36068 = a36068 := route s (28545%num) (active s (28545%num)) e36069 e36065 a36069 a36065 Logic.eq_refl H36069 H36065.
   pose e36067 := branch (active s (28538%num)) e36068 e36065.
   pose a36067 := choose s (28538%num) a36068 a36065.
   have H36067 : option_map data e36067 = a36067 := route s (28538%num) (active s (28538%num)) e36068 e36065 a36068 a36065 Logic.eq_refl H36068 H36065.
   pose e36066 := branch (active s (28500%num)) e36067 e36065.
   pose a36066 := choose s (28500%num) a36067 a36065.
   have H36066 : option_map data e36066 = a36066 := route s (28500%num) (active s (28500%num)) e36067 e36065 a36067 a36065 Logic.eq_refl H36067 H36065.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e36059 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36066 e36065.
   pose a36059 := choose s (28418%num) a36066 a36065.
   have H36059 : option_map data e36059 = a36059 := route s (28418%num) _ e36066 e36065 a36066 a36065 G28418 H36066 H36065.
   have G26774 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) = active s (26774%num) by rewrite /active C26774.
   pose e36063 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op2 s)) e36059.
   pose a36063 := choose s (26774%num) (Some (Store.acc (36064%num) s)) a36059.
   have H36063 : option_map data e36063 = a36063 := route s (26774%num) _ (Some (op2 s)) e36059 (Some (Store.acc (36064%num) s)) a36059 G26774 H36064 H36059.
   pose e36062 := branch (active s (26375%num)) e36063 e36059.
   pose a36062 := choose s (26375%num) a36063 a36059.
   have H36062 : option_map data e36062 = a36062 := route s (26375%num) (active s (26375%num)) e36063 e36059 a36063 a36059 Logic.eq_refl H36063 H36059.
   pose e36061 := branch (active s (26368%num)) e36062 e36059.
   pose a36061 := choose s (26368%num) a36062 a36059.
   have H36061 : option_map data e36061 = a36061 := route s (26368%num) (active s (26368%num)) e36062 e36059 a36062 a36059 Logic.eq_refl H36062 H36059.
   pose e36060 := branch (active s (26329%num)) e36061 e36059.
   pose a36060 := choose s (26329%num) a36061 a36059.
   have H36060 : option_map data e36060 = a36060 := route s (26329%num) (active s (26329%num)) e36061 e36059 a36061 a36059 Logic.eq_refl H36061 H36059.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e36054 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36060 e36059.
   pose a36054 := choose s (26247%num) a36060 a36059.
   have H36054 : option_map data e36054 = a36054 := route s (26247%num) _ e36060 e36059 a36060 a36059 G26247 H36060 H36059.
   have G24569 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) = active s (24569%num) by rewrite /active C24569.
   pose e36057 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op3 s)) e36054.
   pose a36057 := choose s (24569%num) (Some (Store.acc (36058%num) s)) a36054.
   have H36057 : option_map data e36057 = a36057 := route s (24569%num) _ (Some (op3 s)) e36054 (Some (Store.acc (36058%num) s)) a36054 G24569 H36058 H36054.
   pose e36056 := branch (active s (24168%num)) e36057 e36054.
   pose a36056 := choose s (24168%num) a36057 a36054.
   have H36056 : option_map data e36056 = a36056 := route s (24168%num) (active s (24168%num)) e36057 e36054 a36057 a36054 Logic.eq_refl H36057 H36054.
   pose e36055 := branch (active s (24129%num)) e36056 e36054.
   pose a36055 := choose s (24129%num) a36056 a36054.
   have H36055 : option_map data e36055 = a36055 := route s (24129%num) (active s (24129%num)) e36056 e36054 a36056 a36054 Logic.eq_refl H36056 H36054.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e36048 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36055 e36054.
   pose a36048 := choose s (24051%num) a36055 a36054.
   have H36048 : option_map data e36048 = a36048 := route s (24051%num) _ e36055 e36054 a36055 a36054 G24051 H36055 H36054.
   have G22407 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) = active s (22407%num) by rewrite /active C22407.
   pose e36052 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op4 s)) e36048.
   pose a36052 := choose s (22407%num) (Some (Store.acc (36053%num) s)) a36048.
   have H36052 : option_map data e36052 = a36052 := route s (22407%num) _ (Some (op4 s)) e36048 (Some (Store.acc (36053%num) s)) a36048 G22407 H36053 H36048.
   pose e36051 := branch (active s (22008%num)) e36052 e36048.
   pose a36051 := choose s (22008%num) a36052 a36048.
   have H36051 : option_map data e36051 = a36051 := route s (22008%num) (active s (22008%num)) e36052 e36048 a36052 a36048 Logic.eq_refl H36052 H36048.
   pose e36050 := branch (active s (22003%num)) e36051 e36048.
   pose a36050 := choose s (22003%num) a36051 a36048.
   have H36050 : option_map data e36050 = a36050 := route s (22003%num) (active s (22003%num)) e36051 e36048 a36051 a36048 Logic.eq_refl H36051 H36048.
   pose e36049 := branch (active s (21965%num)) e36050 e36048.
   pose a36049 := choose s (21965%num) a36050 a36048.
   have H36049 : option_map data e36049 = a36049 := route s (21965%num) (active s (21965%num)) e36050 e36048 a36050 a36048 Logic.eq_refl H36050 H36048.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e36042 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36049 e36048.
   pose a36042 := choose s (21887%num) a36049 a36048.
   have H36042 : option_map data e36042 = a36042 := route s (21887%num) _ e36049 e36048 a36049 a36048 G21887 H36049 H36048.
   have G20075 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) = active s (20075%num) by rewrite /active C20075.
   pose e36046 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 946)))) (Some (op5 s)) e36042.
   pose a36046 := choose s (20075%num) (Some (Store.acc (36047%num) s)) a36042.
   have H36046 : option_map data e36046 = a36046 := route s (20075%num) _ (Some (op5 s)) e36042 (Some (Store.acc (36047%num) s)) a36042 G20075 H36047 H36042.
   pose e36045 := branch (active s (19676%num)) e36046 e36042.
   pose a36045 := choose s (19676%num) a36046 a36042.
   have H36045 : option_map data e36045 = a36045 := route s (19676%num) (active s (19676%num)) e36046 e36042 a36046 a36042 Logic.eq_refl H36046 H36042.
   pose e36044 := branch (active s (19670%num)) e36045 e36042.
   pose a36044 := choose s (19670%num) a36045 a36042.
   have H36044 : option_map data e36044 = a36044 := route s (19670%num) (active s (19670%num)) e36045 e36042 a36045 a36042 Logic.eq_refl H36045 H36042.
   pose e36043 := branch (active s (19631%num)) e36044 e36042.
   pose a36043 := choose s (19631%num) a36044 a36042.
   have H36043 : option_map data e36043 = a36043 := route s (19631%num) (active s (19631%num)) e36044 e36042 a36044 a36042 Logic.eq_refl H36044 H36042.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e36041 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36043 e36042.
   pose a36041 := choose s (19553%num) a36043 a36042.
   have H36041 : option_map data e36041 = a36041 := route s (19553%num) _ e36043 e36042 a36043 a36042 G19553 H36043 H36042.
   pose e36040 := branch (active s (11610%num)) e36041 None.
   pose a36040 := choose s (11610%num) a36041 None.
   have H36040 : option_map data e36040 = a36040 := route s (11610%num) (active s (11610%num)) e36041 None a36041 None Logic.eq_refl H36041 H21259.
   exact H36040.
Qed.
Definition pmpaddr1_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 945))))
 then Some (ex_request s) else None.
Definition pmpaddr1_reference (s:Store.t) : option request :=
 let e36144 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op0 s)) None in
 let e36143 := branch (active s (30706%num)) e36144 None in
 let e36142 := branch (active s (30666%num)) e36143 None in
 let e36136 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36142 None in
 let e36140 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op1 s)) e36136 in
 let e36139 := branch (active s (28545%num)) e36140 e36136 in
 let e36138 := branch (active s (28538%num)) e36139 e36136 in
 let e36137 := branch (active s (28500%num)) e36138 e36136 in
 let e36130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36137 e36136 in
 let e36134 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op2 s)) e36130 in
 let e36133 := branch (active s (26375%num)) e36134 e36130 in
 let e36132 := branch (active s (26368%num)) e36133 e36130 in
 let e36131 := branch (active s (26329%num)) e36132 e36130 in
 let e36125 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36131 e36130 in
 let e36128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op3 s)) e36125 in
 let e36127 := branch (active s (24168%num)) e36128 e36125 in
 let e36126 := branch (active s (24129%num)) e36127 e36125 in
 let e36119 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36126 e36125 in
 let e36123 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op4 s)) e36119 in
 let e36122 := branch (active s (22008%num)) e36123 e36119 in
 let e36121 := branch (active s (22003%num)) e36122 e36119 in
 let e36120 := branch (active s (21965%num)) e36121 e36119 in
 let e36113 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36120 e36119 in
 let e36117 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op5 s)) e36113 in
 let e36116 := branch (active s (19676%num)) e36117 e36113 in
 let e36115 := branch (active s (19670%num)) e36116 e36113 in
 let e36114 := branch (active s (19631%num)) e36115 e36113 in
 let e36112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36114 e36113 in
 let e36111 := branch (active s (11610%num)) e36112 None in
 e36111.
Lemma pmpaddr1_projection s : operands s -> pmpaddr1_effects s ->
 option_map data (pmpaddr1_issue s) = issue s (79228%num) (79227%num) /\
 option_map data (pmpaddr1_reference s) = pmpaddr1_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M36118 [M36124 [M36129 [M36135 [M36141 [M36172 [M79215 [C20080 [C22412 [C24574 [C26779 [C28949 [C36110 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpaddr1_issue,choose,active. rewrite Gate M79215 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 945))))).
 - have H21262 : option_map data None = None by reflexivity.
   have H36118 : option_map data (Some (op5 s)) = Some (Store.acc (36118%num) s) by rewrite M36118 R5.
   have H36124 : option_map data (Some (op4 s)) = Some (Store.acc (36124%num) s) by rewrite M36124 R4.
   have H36129 : option_map data (Some (op3 s)) = Some (Store.acc (36129%num) s) by rewrite M36129 R3.
   have H36135 : option_map data (Some (op2 s)) = Some (Store.acc (36135%num) s) by rewrite M36135 R2.
   have H36141 : option_map data (Some (op1 s)) = Some (Store.acc (36141%num) s) by rewrite M36141 R1.
   have H36172 : option_map data (Some (op0 s)) = Some (Store.acc (36172%num) s) by rewrite M36172 R0.
   have G36110 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) = active s (36110%num) by rewrite /active C36110.
   pose e36144 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op0 s)) None.
   pose a36144 := choose s (36110%num) (Some (Store.acc (36172%num) s)) None.
   have H36144 : option_map data e36144 = a36144 := route s (36110%num) _ (Some (op0 s)) None (Some (Store.acc (36172%num) s)) None G36110 H36172 H21262.
   pose e36143 := branch (active s (30706%num)) e36144 None.
   pose a36143 := choose s (30706%num) a36144 None.
   have H36143 : option_map data e36143 = a36143 := route s (30706%num) (active s (30706%num)) e36144 None a36144 None Logic.eq_refl H36144 H21262.
   pose e36142 := branch (active s (30666%num)) e36143 None.
   pose a36142 := choose s (30666%num) a36143 None.
   have H36142 : option_map data e36142 = a36142 := route s (30666%num) (active s (30666%num)) e36143 None a36143 None Logic.eq_refl H36143 H21262.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e36136 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36142 None.
   pose a36136 := choose s (30588%num) a36142 None.
   have H36136 : option_map data e36136 = a36136 := route s (30588%num) _ e36142 None a36142 None G30588 H36142 H21262.
   have G28949 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) = active s (28949%num) by rewrite /active C28949.
   pose e36140 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op1 s)) e36136.
   pose a36140 := choose s (28949%num) (Some (Store.acc (36141%num) s)) a36136.
   have H36140 : option_map data e36140 = a36140 := route s (28949%num) _ (Some (op1 s)) e36136 (Some (Store.acc (36141%num) s)) a36136 G28949 H36141 H36136.
   pose e36139 := branch (active s (28545%num)) e36140 e36136.
   pose a36139 := choose s (28545%num) a36140 a36136.
   have H36139 : option_map data e36139 = a36139 := route s (28545%num) (active s (28545%num)) e36140 e36136 a36140 a36136 Logic.eq_refl H36140 H36136.
   pose e36138 := branch (active s (28538%num)) e36139 e36136.
   pose a36138 := choose s (28538%num) a36139 a36136.
   have H36138 : option_map data e36138 = a36138 := route s (28538%num) (active s (28538%num)) e36139 e36136 a36139 a36136 Logic.eq_refl H36139 H36136.
   pose e36137 := branch (active s (28500%num)) e36138 e36136.
   pose a36137 := choose s (28500%num) a36138 a36136.
   have H36137 : option_map data e36137 = a36137 := route s (28500%num) (active s (28500%num)) e36138 e36136 a36138 a36136 Logic.eq_refl H36138 H36136.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e36130 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36137 e36136.
   pose a36130 := choose s (28418%num) a36137 a36136.
   have H36130 : option_map data e36130 = a36130 := route s (28418%num) _ e36137 e36136 a36137 a36136 G28418 H36137 H36136.
   have G26779 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) = active s (26779%num) by rewrite /active C26779.
   pose e36134 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op2 s)) e36130.
   pose a36134 := choose s (26779%num) (Some (Store.acc (36135%num) s)) a36130.
   have H36134 : option_map data e36134 = a36134 := route s (26779%num) _ (Some (op2 s)) e36130 (Some (Store.acc (36135%num) s)) a36130 G26779 H36135 H36130.
   pose e36133 := branch (active s (26375%num)) e36134 e36130.
   pose a36133 := choose s (26375%num) a36134 a36130.
   have H36133 : option_map data e36133 = a36133 := route s (26375%num) (active s (26375%num)) e36134 e36130 a36134 a36130 Logic.eq_refl H36134 H36130.
   pose e36132 := branch (active s (26368%num)) e36133 e36130.
   pose a36132 := choose s (26368%num) a36133 a36130.
   have H36132 : option_map data e36132 = a36132 := route s (26368%num) (active s (26368%num)) e36133 e36130 a36133 a36130 Logic.eq_refl H36133 H36130.
   pose e36131 := branch (active s (26329%num)) e36132 e36130.
   pose a36131 := choose s (26329%num) a36132 a36130.
   have H36131 : option_map data e36131 = a36131 := route s (26329%num) (active s (26329%num)) e36132 e36130 a36132 a36130 Logic.eq_refl H36132 H36130.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e36125 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36131 e36130.
   pose a36125 := choose s (26247%num) a36131 a36130.
   have H36125 : option_map data e36125 = a36125 := route s (26247%num) _ e36131 e36130 a36131 a36130 G26247 H36131 H36130.
   have G24574 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) = active s (24574%num) by rewrite /active C24574.
   pose e36128 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op3 s)) e36125.
   pose a36128 := choose s (24574%num) (Some (Store.acc (36129%num) s)) a36125.
   have H36128 : option_map data e36128 = a36128 := route s (24574%num) _ (Some (op3 s)) e36125 (Some (Store.acc (36129%num) s)) a36125 G24574 H36129 H36125.
   pose e36127 := branch (active s (24168%num)) e36128 e36125.
   pose a36127 := choose s (24168%num) a36128 a36125.
   have H36127 : option_map data e36127 = a36127 := route s (24168%num) (active s (24168%num)) e36128 e36125 a36128 a36125 Logic.eq_refl H36128 H36125.
   pose e36126 := branch (active s (24129%num)) e36127 e36125.
   pose a36126 := choose s (24129%num) a36127 a36125.
   have H36126 : option_map data e36126 = a36126 := route s (24129%num) (active s (24129%num)) e36127 e36125 a36127 a36125 Logic.eq_refl H36127 H36125.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e36119 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36126 e36125.
   pose a36119 := choose s (24051%num) a36126 a36125.
   have H36119 : option_map data e36119 = a36119 := route s (24051%num) _ e36126 e36125 a36126 a36125 G24051 H36126 H36125.
   have G22412 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) = active s (22412%num) by rewrite /active C22412.
   pose e36123 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op4 s)) e36119.
   pose a36123 := choose s (22412%num) (Some (Store.acc (36124%num) s)) a36119.
   have H36123 : option_map data e36123 = a36123 := route s (22412%num) _ (Some (op4 s)) e36119 (Some (Store.acc (36124%num) s)) a36119 G22412 H36124 H36119.
   pose e36122 := branch (active s (22008%num)) e36123 e36119.
   pose a36122 := choose s (22008%num) a36123 a36119.
   have H36122 : option_map data e36122 = a36122 := route s (22008%num) (active s (22008%num)) e36123 e36119 a36123 a36119 Logic.eq_refl H36123 H36119.
   pose e36121 := branch (active s (22003%num)) e36122 e36119.
   pose a36121 := choose s (22003%num) a36122 a36119.
   have H36121 : option_map data e36121 = a36121 := route s (22003%num) (active s (22003%num)) e36122 e36119 a36122 a36119 Logic.eq_refl H36122 H36119.
   pose e36120 := branch (active s (21965%num)) e36121 e36119.
   pose a36120 := choose s (21965%num) a36121 a36119.
   have H36120 : option_map data e36120 = a36120 := route s (21965%num) (active s (21965%num)) e36121 e36119 a36121 a36119 Logic.eq_refl H36121 H36119.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e36113 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36120 e36119.
   pose a36113 := choose s (21887%num) a36120 a36119.
   have H36113 : option_map data e36113 = a36113 := route s (21887%num) _ e36120 e36119 a36120 a36119 G21887 H36120 H36119.
   have G20080 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) = active s (20080%num) by rewrite /active C20080.
   pose e36117 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 945)))) (Some (op5 s)) e36113.
   pose a36117 := choose s (20080%num) (Some (Store.acc (36118%num) s)) a36113.
   have H36117 : option_map data e36117 = a36117 := route s (20080%num) _ (Some (op5 s)) e36113 (Some (Store.acc (36118%num) s)) a36113 G20080 H36118 H36113.
   pose e36116 := branch (active s (19676%num)) e36117 e36113.
   pose a36116 := choose s (19676%num) a36117 a36113.
   have H36116 : option_map data e36116 = a36116 := route s (19676%num) (active s (19676%num)) e36117 e36113 a36117 a36113 Logic.eq_refl H36117 H36113.
   pose e36115 := branch (active s (19670%num)) e36116 e36113.
   pose a36115 := choose s (19670%num) a36116 a36113.
   have H36115 : option_map data e36115 = a36115 := route s (19670%num) (active s (19670%num)) e36116 e36113 a36116 a36113 Logic.eq_refl H36116 H36113.
   pose e36114 := branch (active s (19631%num)) e36115 e36113.
   pose a36114 := choose s (19631%num) a36115 a36113.
   have H36114 : option_map data e36114 = a36114 := route s (19631%num) (active s (19631%num)) e36115 e36113 a36115 a36113 Logic.eq_refl H36115 H36113.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e36112 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36114 e36113.
   pose a36112 := choose s (19553%num) a36114 a36113.
   have H36112 : option_map data e36112 = a36112 := route s (19553%num) _ e36114 e36113 a36114 a36113 G19553 H36114 H36113.
   pose e36111 := branch (active s (11610%num)) e36112 None.
   pose a36111 := choose s (11610%num) a36112 None.
   have H36111 : option_map data e36111 = a36111 := route s (11610%num) (active s (11610%num)) e36112 None a36112 None Logic.eq_refl H36112 H21262.
   exact H36111.
Qed.
Definition pmpaddr0_issue (s:Store.t) :=
 if reset s then None else
 if ~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 944))))
 then Some (ex_request s) else None.
Definition pmpaddr0_reference (s:Store.t) : option request :=
 let e36215 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op0 s)) None in
 let e36214 := branch (active s (30706%num)) e36215 None in
 let e36213 := branch (active s (30666%num)) e36214 None in
 let e36207 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36213 None in
 let e36211 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op1 s)) e36207 in
 let e36210 := branch (active s (28545%num)) e36211 e36207 in
 let e36209 := branch (active s (28538%num)) e36210 e36207 in
 let e36208 := branch (active s (28500%num)) e36209 e36207 in
 let e36201 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36208 e36207 in
 let e36205 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op2 s)) e36201 in
 let e36204 := branch (active s (26375%num)) e36205 e36201 in
 let e36203 := branch (active s (26368%num)) e36204 e36201 in
 let e36202 := branch (active s (26329%num)) e36203 e36201 in
 let e36196 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36202 e36201 in
 let e36199 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op3 s)) e36196 in
 let e36198 := branch (active s (24168%num)) e36199 e36196 in
 let e36197 := branch (active s (24129%num)) e36198 e36196 in
 let e36190 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36197 e36196 in
 let e36194 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op4 s)) e36190 in
 let e36193 := branch (active s (22008%num)) e36194 e36190 in
 let e36192 := branch (active s (22003%num)) e36193 e36190 in
 let e36191 := branch (active s (21965%num)) e36192 e36190 in
 let e36184 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36191 e36190 in
 let e36188 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op5 s)) e36184 in
 let e36187 := branch (active s (19676%num)) e36188 e36184 in
 let e36186 := branch (active s (19670%num)) e36187 e36184 in
 let e36185 := branch (active s (19631%num)) e36186 e36184 in
 let e36183 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36185 e36184 in
 let e36182 := branch (active s (11610%num)) e36183 None in
 e36182.
Lemma pmpaddr0_projection s : operands s -> pmpaddr0_effects s ->
 option_map data (pmpaddr0_issue s) = issue s (79090%num) (79089%num) /\
 option_map data (pmpaddr0_reference s) = pmpaddr0_write s.
Proof.
 move=> A B.
 destruct A as [DUT [R0 [R1 [R2 [R3 [R4 [R5 [C19553 [C21887 [C24051 [C26247 [C28418 C30588]]]]]]]]]]]].
 destruct B as [M36189 [M36195 [M36200 [M36206 [M36212 [M36243 [M79077 [C20085 [C22417 [C24579 [C26784 [C28954 [C36181 Gate]]]]]]]]]]]]].
 split.
 - unfold issue,pmpaddr0_issue,choose,active. rewrite Gate M79077 DUT.
   case: (reset s); first reflexivity.
   by case: (~~ is_zero (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 944))))).
 - have H21265 : option_map data None = None by reflexivity.
   have H36189 : option_map data (Some (op5 s)) = Some (Store.acc (36189%num) s) by rewrite M36189 R5.
   have H36195 : option_map data (Some (op4 s)) = Some (Store.acc (36195%num) s) by rewrite M36195 R4.
   have H36200 : option_map data (Some (op3 s)) = Some (Store.acc (36200%num) s) by rewrite M36200 R3.
   have H36206 : option_map data (Some (op2 s)) = Some (Store.acc (36206%num) s) by rewrite M36206 R2.
   have H36212 : option_map data (Some (op1 s)) = Some (Store.acc (36212%num) s) by rewrite M36212 R1.
   have H36243 : option_map data (Some (op0 s)) = Some (Store.acc (36243%num) s) by rewrite M36243 R0.
   have G36181 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) = active s (36181%num) by rewrite /active C36181.
   pose e36215 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op0 s)) None.
   pose a36215 := choose s (36181%num) (Some (Store.acc (36243%num) s)) None.
   have H36215 : option_map data e36215 = a36215 := route s (36181%num) _ (Some (op0 s)) None (Some (Store.acc (36243%num) s)) None G36181 H36243 H21265.
   pose e36214 := branch (active s (30706%num)) e36215 None.
   pose a36214 := choose s (30706%num) a36215 None.
   have H36214 : option_map data e36214 = a36214 := route s (30706%num) (active s (30706%num)) e36215 None a36215 None Logic.eq_refl H36215 H21265.
   pose e36213 := branch (active s (30666%num)) e36214 None.
   pose a36213 := choose s (30666%num) a36214 None.
   have H36213 : option_map data e36213 = a36213 := route s (30666%num) (active s (30666%num)) e36214 None a36214 None Logic.eq_refl H36214 H21265.
   have G30588 : (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) = active s (30588%num) by rewrite /active C30588.
   pose e36207 := branch (~~ is_zero (run_binop (Bcomp Beq) 13 32 (literal 13 (from_nat 13 4211)) (opcode (Store.acc (19145%num) s)))) e36213 None.
   pose a36207 := choose s (30588%num) a36213 None.
   have H36207 : option_map data e36207 = a36207 := route s (30588%num) _ e36213 None a36213 None G30588 H36213 H21265.
   have G28954 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) = active s (28954%num) by rewrite /active C28954.
   pose e36211 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op1 s)) e36207.
   pose a36211 := choose s (28954%num) (Some (Store.acc (36212%num) s)) a36207.
   have H36211 : option_map data e36211 = a36211 := route s (28954%num) _ (Some (op1 s)) e36207 (Some (Store.acc (36212%num) s)) a36207 G28954 H36212 H36207.
   pose e36210 := branch (active s (28545%num)) e36211 e36207.
   pose a36210 := choose s (28545%num) a36211 a36207.
   have H36210 : option_map data e36210 = a36210 := route s (28545%num) (active s (28545%num)) e36211 e36207 a36211 a36207 Logic.eq_refl H36211 H36207.
   pose e36209 := branch (active s (28538%num)) e36210 e36207.
   pose a36209 := choose s (28538%num) a36210 a36207.
   have H36209 : option_map data e36209 = a36209 := route s (28538%num) (active s (28538%num)) e36210 e36207 a36210 a36207 Logic.eq_refl H36210 H36207.
   pose e36208 := branch (active s (28500%num)) e36209 e36207.
   pose a36208 := choose s (28500%num) a36209 a36207.
   have H36208 : option_map data e36208 = a36208 := route s (28500%num) (active s (28500%num)) e36209 e36207 a36209 a36207 Logic.eq_refl H36209 H36207.
   have G28418 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) = active s (28418%num) by rewrite /active C28418.
   pose e36201 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 8307)) (opcode (Store.acc (19145%num) s)))) e36208 e36207.
   pose a36201 := choose s (28418%num) a36208 a36207.
   have H36201 : option_map data e36201 = a36201 := route s (28418%num) _ e36208 e36207 a36208 a36207 G28418 H36208 H36207.
   have G26784 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) = active s (26784%num) by rewrite /active C26784.
   pose e36205 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op2 s)) e36201.
   pose a36205 := choose s (26784%num) (Some (Store.acc (36206%num) s)) a36201.
   have H36205 : option_map data e36205 = a36205 := route s (26784%num) _ (Some (op2 s)) e36201 (Some (Store.acc (36206%num) s)) a36201 G26784 H36206 H36201.
   pose e36204 := branch (active s (26375%num)) e36205 e36201.
   pose a36204 := choose s (26375%num) a36205 a36201.
   have H36204 : option_map data e36204 = a36204 := route s (26375%num) (active s (26375%num)) e36205 e36201 a36205 a36201 Logic.eq_refl H36205 H36201.
   pose e36203 := branch (active s (26368%num)) e36204 e36201.
   pose a36203 := choose s (26368%num) a36204 a36201.
   have H36203 : option_map data e36203 = a36203 := route s (26368%num) (active s (26368%num)) e36204 e36201 a36204 a36201 Logic.eq_refl H36204 H36201.
   pose e36202 := branch (active s (26329%num)) e36203 e36201.
   pose a36202 := choose s (26329%num) a36203 a36201.
   have H36202 : option_map data e36202 = a36202 := route s (26329%num) (active s (26329%num)) e36203 e36201 a36203 a36201 Logic.eq_refl H36203 H36201.
   have G26247 : (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) = active s (26247%num) by rewrite /active C26247.
   pose e36196 := branch (~~ is_zero (run_binop (Bcomp Beq) 14 32 (literal 14 (from_nat 14 12403)) (opcode (Store.acc (19145%num) s)))) e36202 e36201.
   pose a36196 := choose s (26247%num) a36202 a36201.
   have H36196 : option_map data e36196 = a36196 := route s (26247%num) _ e36202 e36201 a36202 a36201 G26247 H36202 H36201.
   have G24579 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) = active s (24579%num) by rewrite /active C24579.
   pose e36199 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op3 s)) e36196.
   pose a36199 := choose s (24579%num) (Some (Store.acc (36200%num) s)) a36196.
   have H36199 : option_map data e36199 = a36199 := route s (24579%num) _ (Some (op3 s)) e36196 (Some (Store.acc (36200%num) s)) a36196 G24579 H36200 H36196.
   pose e36198 := branch (active s (24168%num)) e36199 e36196.
   pose a36198 := choose s (24168%num) a36199 a36196.
   have H36198 : option_map data e36198 = a36198 := route s (24168%num) (active s (24168%num)) e36199 e36196 a36199 a36196 Logic.eq_refl H36199 H36196.
   pose e36197 := branch (active s (24129%num)) e36198 e36196.
   pose a36197 := choose s (24129%num) a36198 a36196.
   have H36197 : option_map data e36197 = a36197 := route s (24129%num) (active s (24129%num)) e36198 e36196 a36198 a36196 Logic.eq_refl H36198 H36196.
   have G24051 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) = active s (24051%num) by rewrite /active C24051.
   pose e36190 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 20595)) (opcode (Store.acc (19145%num) s)))) e36197 e36196.
   pose a36190 := choose s (24051%num) a36197 a36196.
   have H36190 : option_map data e36190 = a36190 := route s (24051%num) _ e36197 e36196 a36197 a36196 G24051 H36197 H36196.
   have G22417 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) = active s (22417%num) by rewrite /active C22417.
   pose e36194 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op4 s)) e36190.
   pose a36194 := choose s (22417%num) (Some (Store.acc (36195%num) s)) a36190.
   have H36194 : option_map data e36194 = a36194 := route s (22417%num) _ (Some (op4 s)) e36190 (Some (Store.acc (36195%num) s)) a36190 G22417 H36195 H36190.
   pose e36193 := branch (active s (22008%num)) e36194 e36190.
   pose a36193 := choose s (22008%num) a36194 a36190.
   have H36193 : option_map data e36193 = a36193 := route s (22008%num) (active s (22008%num)) e36194 e36190 a36194 a36190 Logic.eq_refl H36194 H36190.
   pose e36192 := branch (active s (22003%num)) e36193 e36190.
   pose a36192 := choose s (22003%num) a36193 a36190.
   have H36192 : option_map data e36192 = a36192 := route s (22003%num) (active s (22003%num)) e36193 e36190 a36193 a36190 Logic.eq_refl H36193 H36190.
   pose e36191 := branch (active s (21965%num)) e36192 e36190.
   pose a36191 := choose s (21965%num) a36192 a36190.
   have H36191 : option_map data e36191 = a36191 := route s (21965%num) (active s (21965%num)) e36192 e36190 a36192 a36190 Logic.eq_refl H36192 H36190.
   have G21887 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) = active s (21887%num) by rewrite /active C21887.
   pose e36184 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 24691)) (opcode (Store.acc (19145%num) s)))) e36191 e36190.
   pose a36184 := choose s (21887%num) a36191 a36190.
   have H36184 : option_map data e36184 = a36184 := route s (21887%num) _ e36191 e36190 a36191 a36190 G21887 H36191 H36190.
   have G20085 : (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) = active s (20085%num) by rewrite /active C20085.
   pose e36188 := branch (~~ is_zero (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 944)))) (Some (op5 s)) e36184.
   pose a36188 := choose s (20085%num) (Some (Store.acc (36189%num) s)) a36184.
   have H36188 : option_map data e36188 = a36188 := route s (20085%num) _ (Some (op5 s)) e36184 (Some (Store.acc (36189%num) s)) a36184 G20085 H36189 H36184.
   pose e36187 := branch (active s (19676%num)) e36188 e36184.
   pose a36187 := choose s (19676%num) a36188 a36184.
   have H36187 : option_map data e36187 = a36187 := route s (19676%num) (active s (19676%num)) e36188 e36184 a36188 a36184 Logic.eq_refl H36188 H36184.
   pose e36186 := branch (active s (19670%num)) e36187 e36184.
   pose a36186 := choose s (19670%num) a36187 a36184.
   have H36186 : option_map data e36186 = a36186 := route s (19670%num) (active s (19670%num)) e36187 e36184 a36187 a36184 Logic.eq_refl H36187 H36184.
   pose e36185 := branch (active s (19631%num)) e36186 e36184.
   pose a36185 := choose s (19631%num) a36186 a36184.
   have H36185 : option_map data e36185 = a36185 := route s (19631%num) (active s (19631%num)) e36186 e36184 a36186 a36184 Logic.eq_refl H36186 H36184.
   have G19553 : (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) = active s (19553%num) by rewrite /active C19553.
   pose e36183 := branch (~~ is_zero (run_binop (Bcomp Beq) 15 32 (literal 15 (from_nat 15 28787)) (opcode (Store.acc (19145%num) s)))) e36185 e36184.
   pose a36183 := choose s (19553%num) a36185 a36184.
   have H36183 : option_map data e36183 = a36183 := route s (19553%num) _ e36185 e36184 a36185 a36184 G19553 H36185 H36184.
   pose e36182 := branch (active s (11610%num)) e36183 None.
   pose a36182 := choose s (11610%num) a36183 None.
   have H36182 : option_map data e36182 = a36182 := route s (11610%num) (active s (11610%num)) e36183 None a36183 None Logic.eq_refl H36183 H21265.
   exact H36182.
Qed.
End CSRPortAddrIntent.

Module CSRPortAddrLocal.
Import CSRPortALU.CSRPortALU CSRPortAddrMasks.
Definition facts (s : Store.t) :=
 operands s /\ pmpaddr3_effects s /\ pmpaddr2_effects s /\ pmpaddr1_effects s /\ pmpaddr0_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortAddrSourceCones.widths te (xs ++ ys) -> CSRPortAddrSourceCones.widths te xs /\ CSRPortAddrSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortAddrSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 [E1 [E2 E3]]]]] Common.
 have [Types Ws] := widths_cat te CSRPortAddrSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortAddrSourceCones.pmpaddr3_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortAddrSourceCones.pmpaddr2_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortAddrSourceCones.pmpaddr1_widths _ Last.

 exact (conj Common
  (conj (pmpaddr3_masks choices phase te s E0 W0)
  (conj (pmpaddr2_masks choices phase te s E1 W1)
  (conj (pmpaddr1_masks choices phase te s E2 W2)
        (pmpaddr0_masks choices phase te s E3 W3))))).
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
 have View := CSRPortAddrSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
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
End CSRPortAddrLocal.

Module CSRPortAddrRelaxed.
Import CSRPortALU.CSRPortALU CSRPortAddrIntent CSRPortAddrLocal CSRPortWrites.CSRPortWrites CSRPortSilent.CSRPortSilent CSRPortData.CSRPortData.
Import CSRIdPredicates.CSRIdPredicates.
Lemma port_type_9957 : abstract_node_types (9957%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9960 : abstract_node_types (9960%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9962 : abstract_node_types (9962%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9964 : abstract_node_types (9964%num) lo_module_0_stmts None = Some (Fuint 1).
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
 corresponds q (76549%num) pmpaddr3_issue (pmpaddr3_reference s) /\
 corresponds q (76551%num) pmpaddr2_issue (pmpaddr2_reference s) /\
 corresponds q (76553%num) pmpaddr1_issue (pmpaddr1_reference s) /\
 corresponds q (76555%num) pmpaddr0_issue (pmpaddr0_reference s).
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortAddrSilentHistory.values older) (CSRPortAddrSilentHistory.values prev) (LoCircuit.LoCircuit.current_values now)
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
 valid q -> facts s -> corresponding q p s -> CSRPortAddrSilentHistory.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := pmpaddr3_projection s Operands M.
 have [_ R1] := pmpaddr2_projection s Operands S.
 have [_ R2] := pmpaddr1_projection s Operands P0.
 have [_ R3] := pmpaddr0_projection s Operands P1.
 split; first exact (effect _ _ _ _ _ _ _ Old L0
   (fun x hx => proj1 (pmpaddr3_projection x (proj1 hx) (proj1 (proj2 hx)))) R0).
 split; first exact (effect _ _ _ _ _ _ _ Old L1
   (fun x hx => proj1 (pmpaddr2_projection x (proj1 hx) (proj1 (proj2 (proj2 hx))))) R1).
 split; first exact (effect _ _ _ _ _ _ _ Old L2
   (fun x hx => proj1 (pmpaddr1_projection x (proj1 hx) (proj1 (proj2 (proj2 (proj2 hx)))))) R2).
 exact (effect _ _ _ _ _ _ _ Old L3
   (fun x hx => proj1 (pmpaddr0_projection x (proj1 hx) (proj2 (proj2 (proj2 (proj2 hx)))))) R3).
Qed.

Lemma bridge older prev current :
 valid (CSRPortAddrSilentHistory.values older) -> good current -> source_gates older prev current ->
 CSRPortAddrSilentHistory.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortAddrSilentHistory.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortAddrSilentHistory.values (Some current)).
Proof.
 unfold good,CSRPortAddrSilentHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortAddrSilentHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortAddrSilentHistory.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (bridge _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortAddrSilentHistory.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (bridge None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.



Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortAddrSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_76_11.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_11_enable lo_assert_11_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9957%num)
    port_type_9957).
 - change (Some (Store.acc (9957%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortAddrSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_75_12.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_12_enable lo_assert_12_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9960%num)
    port_type_9960).
 - change (Some (Store.acc (9960%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortAddrSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_74_13.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_13_enable lo_assert_13_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9962%num)
    port_type_9962).
 - change (Some (Store.acc (9962%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_operands.

Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_operands : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [prior [state [Root [_ [H0 [H1 [H2 H3]]]]]]] :=
    CSRPortAddrSilentHistory.run choices inputs result Run (source_to_ports choices inputs Protocol).
 unfold lo_assert_backend_wbu_checker_checker_assert_73_14.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_14_enable lo_assert_14_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9964%num)
    port_type_9964).
 - change (Some (Store.acc (9964%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_operands.

End CSRPortAddrRelaxed.
