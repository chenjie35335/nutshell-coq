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
Module CSRPortIRQSourceCones.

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

Definition satp_slice : seq LoCircuit.LoCircuit.stmt := [::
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
 lo_module_0_stmt_74994;
 lo_module_0_stmt_74991;
 lo_module_0_stmt_74992;
 lo_module_0_stmt_74993;
 lo_module_0_stmt_74995;
 lo_module_0_stmt_74996;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_75001;
 lo_module_0_stmt_74998;
 lo_module_0_stmt_74999;
 lo_module_0_stmt_75000;
 lo_module_0_stmt_75002;
 lo_module_0_stmt_75003;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_75008;
 lo_module_0_stmt_75005;
 lo_module_0_stmt_75006;
 lo_module_0_stmt_75007;
 lo_module_0_stmt_75009;
 lo_module_0_stmt_75010;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_75015;
 lo_module_0_stmt_75012;
 lo_module_0_stmt_75013;
 lo_module_0_stmt_75014;
 lo_module_0_stmt_75016;
 lo_module_0_stmt_75017;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_75022;
 lo_module_0_stmt_75019;
 lo_module_0_stmt_75020;
 lo_module_0_stmt_75021;
 lo_module_0_stmt_75023;
 lo_module_0_stmt_75024;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_74983;
 lo_module_0_stmt_74980;
 lo_module_0_stmt_74981;
 lo_module_0_stmt_74982;
 lo_module_0_stmt_74985;
 lo_module_0_stmt_74986;
 lo_module_0_stmt_74984;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19720;
 lo_module_0_stmt_19987;
 lo_module_0_stmt_19988;
 lo_module_0_stmt_19986;
 lo_module_0_stmt_19989;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_26150;
 lo_module_0_stmt_19985;
 lo_module_0_stmt_19984;
 lo_module_0_stmt_74990;
 lo_module_0_stmt_74997;
 lo_module_0_stmt_75004;
 lo_module_0_stmt_75011;
 lo_module_0_stmt_75018;
 lo_module_0_stmt_74978].
Definition satp_widths : seq (VarOrder.T * nat) := [::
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
 ((76565%num), 64);
 ((21029%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((30971%num), 64);
 ((78921%num), 64)].
Definition misa_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63293;
 lo_module_0_stmt_63294;
 lo_module_0_stmt_63295;
 lo_module_0_stmt_63296;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_63298;
 lo_module_0_stmt_63299;
 lo_module_0_stmt_63300;
 lo_module_0_stmt_63301;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_63303;
 lo_module_0_stmt_63304;
 lo_module_0_stmt_63305;
 lo_module_0_stmt_63306;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_63308;
 lo_module_0_stmt_63309;
 lo_module_0_stmt_63310;
 lo_module_0_stmt_63311;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_63313;
 lo_module_0_stmt_63314;
 lo_module_0_stmt_63315;
 lo_module_0_stmt_63316;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_63284;
 lo_module_0_stmt_63285;
 lo_module_0_stmt_63287;
 lo_module_0_stmt_63288;
 lo_module_0_stmt_63286;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19727;
 lo_module_0_stmt_20129;
 lo_module_0_stmt_20130;
 lo_module_0_stmt_20128;
 lo_module_0_stmt_20131;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_32489;
 lo_module_0_stmt_20127;
 lo_module_0_stmt_20126;
 lo_module_0_stmt_63292;
 lo_module_0_stmt_63297;
 lo_module_0_stmt_63302;
 lo_module_0_stmt_63307;
 lo_module_0_stmt_63312;
 lo_module_0_stmt_63283].
Definition misa_widths : seq (VarOrder.T * nat) := [::
 ((76609%num), 64);
 ((20533%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41706%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
Definition sie_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63360;
 lo_module_0_stmt_63361;
 lo_module_0_stmt_63362;
 lo_module_0_stmt_63363;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_63368;
 lo_module_0_stmt_63365;
 lo_module_0_stmt_63366;
 lo_module_0_stmt_63367;
 lo_module_0_stmt_63369;
 lo_module_0_stmt_63370;
 lo_module_0_stmt_63372;
 lo_module_0_stmt_63373;
 lo_module_0_stmt_63374;
 lo_module_0_stmt_63375;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_63380;
 lo_module_0_stmt_63377;
 lo_module_0_stmt_63378;
 lo_module_0_stmt_63379;
 lo_module_0_stmt_63381;
 lo_module_0_stmt_63382;
 lo_module_0_stmt_63384;
 lo_module_0_stmt_63385;
 lo_module_0_stmt_63386;
 lo_module_0_stmt_63387;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_63392;
 lo_module_0_stmt_63389;
 lo_module_0_stmt_63390;
 lo_module_0_stmt_63391;
 lo_module_0_stmt_63393;
 lo_module_0_stmt_63394;
 lo_module_0_stmt_63396;
 lo_module_0_stmt_63397;
 lo_module_0_stmt_63398;
 lo_module_0_stmt_63399;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_63404;
 lo_module_0_stmt_63401;
 lo_module_0_stmt_63402;
 lo_module_0_stmt_63403;
 lo_module_0_stmt_63405;
 lo_module_0_stmt_63406;
 lo_module_0_stmt_63408;
 lo_module_0_stmt_63409;
 lo_module_0_stmt_63410;
 lo_module_0_stmt_63411;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_63416;
 lo_module_0_stmt_63413;
 lo_module_0_stmt_63414;
 lo_module_0_stmt_63415;
 lo_module_0_stmt_63417;
 lo_module_0_stmt_63418;
 lo_module_0_stmt_63420;
 lo_module_0_stmt_63421;
 lo_module_0_stmt_63423;
 lo_module_0_stmt_63424;
 lo_module_0_stmt_63422;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_63352;
 lo_module_0_stmt_63349;
 lo_module_0_stmt_63350;
 lo_module_0_stmt_63351;
 lo_module_0_stmt_63354;
 lo_module_0_stmt_63355;
 lo_module_0_stmt_63353;
 lo_module_0_stmt_19731;
 lo_module_0_stmt_20101;
 lo_module_0_stmt_20102;
 lo_module_0_stmt_20100;
 lo_module_0_stmt_20103;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20050;
 lo_module_0_stmt_20051;
 lo_module_0_stmt_20049;
 lo_module_0_stmt_20052;
 lo_module_0_stmt_54820;
 lo_module_0_stmt_20099;
 lo_module_0_stmt_20098;
 lo_module_0_stmt_20048;
 lo_module_0_stmt_20047;
 lo_module_0_stmt_63359;
 lo_module_0_stmt_63364;
 lo_module_0_stmt_63371;
 lo_module_0_stmt_63376;
 lo_module_0_stmt_63383;
 lo_module_0_stmt_63388;
 lo_module_0_stmt_63395;
 lo_module_0_stmt_63400;
 lo_module_0_stmt_63407;
 lo_module_0_stmt_63412;
 lo_module_0_stmt_63419;
 lo_module_0_stmt_63347].
Definition sie_widths : seq (VarOrder.T * nat) := [::
 ((76585%num), 64);
 ((21058%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41598%num), 64);
 ((30773%num), 64);
 ((41646%num), 64);
 ((78921%num), 64)].
Definition sip_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63704;
 lo_module_0_stmt_63705;
 lo_module_0_stmt_63706;
 lo_module_0_stmt_63707;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_63712;
 lo_module_0_stmt_63709;
 lo_module_0_stmt_63710;
 lo_module_0_stmt_63711;
 lo_module_0_stmt_63713;
 lo_module_0_stmt_63714;
 lo_module_0_stmt_63716;
 lo_module_0_stmt_63717;
 lo_module_0_stmt_63718;
 lo_module_0_stmt_63719;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_63724;
 lo_module_0_stmt_63721;
 lo_module_0_stmt_63722;
 lo_module_0_stmt_63723;
 lo_module_0_stmt_63725;
 lo_module_0_stmt_63726;
 lo_module_0_stmt_63728;
 lo_module_0_stmt_63729;
 lo_module_0_stmt_63730;
 lo_module_0_stmt_63731;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_63736;
 lo_module_0_stmt_63733;
 lo_module_0_stmt_63734;
 lo_module_0_stmt_63735;
 lo_module_0_stmt_63737;
 lo_module_0_stmt_63738;
 lo_module_0_stmt_63740;
 lo_module_0_stmt_63741;
 lo_module_0_stmt_63742;
 lo_module_0_stmt_63743;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_63748;
 lo_module_0_stmt_63745;
 lo_module_0_stmt_63746;
 lo_module_0_stmt_63747;
 lo_module_0_stmt_63749;
 lo_module_0_stmt_63750;
 lo_module_0_stmt_63752;
 lo_module_0_stmt_63753;
 lo_module_0_stmt_63754;
 lo_module_0_stmt_63755;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_63760;
 lo_module_0_stmt_63757;
 lo_module_0_stmt_63758;
 lo_module_0_stmt_63759;
 lo_module_0_stmt_63761;
 lo_module_0_stmt_63762;
 lo_module_0_stmt_63764;
 lo_module_0_stmt_63765;
 lo_module_0_stmt_63767;
 lo_module_0_stmt_63768;
 lo_module_0_stmt_63766;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_63696;
 lo_module_0_stmt_63693;
 lo_module_0_stmt_63694;
 lo_module_0_stmt_63695;
 lo_module_0_stmt_63698;
 lo_module_0_stmt_63699;
 lo_module_0_stmt_63697;
 lo_module_0_stmt_20357;
 lo_module_0_stmt_20358;
 lo_module_0_stmt_20356;
 lo_module_0_stmt_20359;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20350;
 lo_module_0_stmt_20351;
 lo_module_0_stmt_20349;
 lo_module_0_stmt_20352;
 lo_module_0_stmt_54803;
 lo_module_0_stmt_20355;
 lo_module_0_stmt_20354;
 lo_module_0_stmt_20348;
 lo_module_0_stmt_20347;
 lo_module_0_stmt_63703;
 lo_module_0_stmt_63708;
 lo_module_0_stmt_63715;
 lo_module_0_stmt_63720;
 lo_module_0_stmt_63727;
 lo_module_0_stmt_63732;
 lo_module_0_stmt_63739;
 lo_module_0_stmt_63744;
 lo_module_0_stmt_63751;
 lo_module_0_stmt_63756;
 lo_module_0_stmt_63763;
 lo_module_0_stmt_63691].
Definition sip_widths : seq (VarOrder.T * nat) := [::
 ((76587%num), 64);
 ((21032%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41283%num), 64);
 ((30773%num), 64);
 ((41331%num), 64);
 ((78921%num), 64);
 ((78923%num), 1)].
End CSRPortIRQSourceCones.

Module CSRPortIRQSourceCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11069%num); (11070%num); (11499%num); (11500%num); (11515%num); (11516%num); (11521%num); (11522%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11611%num); (75992%num); (76035%num); (76037%num); (76039%num); (76041%num); (76549%num); (76551%num);
 (76553%num); (76555%num); (76557%num); (76559%num); (76561%num); (76563%num); (76565%num); (76566%num);
 (76567%num); (76569%num); (76571%num); (76573%num); (76575%num); (76577%num); (76579%num); (76581%num);
 (76583%num); (76585%num); (76586%num); (76587%num); (76588%num); (76589%num); (76591%num); (76593%num);
 (76595%num); (76597%num); (76599%num); (76601%num); (76603%num); (76605%num); (76607%num); (76609%num);
 (76610%num); (76652%num); (76654%num); (76656%num); (76658%num)].
Definition regs : seq VarOrder.T := [::
 (76565%num); (76566%num); (76609%num); (76610%num); (76585%num); (76586%num); (76587%num); (76588%num);
 (11069%num); (11521%num); (11515%num); (11499%num)].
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
 lo_module_0_stmt_19980; lo_module_0_stmt_19981; lo_module_0_stmt_19982; lo_module_0_stmt_19983; lo_module_0_stmt_26150; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796;
 lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_57014; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_59434; lo_module_0_stmt_59435;
 lo_module_0_stmt_74984; lo_module_0_stmt_19937; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939;
 lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946;
 lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_32489; lo_module_0_stmt_63286; lo_module_0_stmt_54820;
 lo_module_0_stmt_63422; lo_module_0_stmt_63353; lo_module_0_stmt_54803; lo_module_0_stmt_63766; lo_module_0_stmt_63697; lo_module_0_stmt_20338; lo_module_0_stmt_20339].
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
 19980; 19981; 19982; 19983; 26150; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 74984; 19937; 19925; 19938; 19943; 19926; 19927; 19939;
 19944; 19774; 19775; 19940; 19945; 19928; 19941; 19946;
 19929; 19930; 19942; 19947; 19948; 32489; 63286; 54820;
 63422; 63353; 54803; 63766; 63697; 20338; 20339; 19931;
 19937; 19932; 19925; 19938; 19943; 19933; 19926; 19927;
 19939; 19944; 19934; 19774; 19775; 19940; 19945; 19935;
 19928; 19941; 19946; 19936; 19929; 19930; 19942; 19947;
 19948; 55794; 55795; 55796; 57005; 57006; 57014; 58223;
 58224; 58225; 59434; 59435; 26483; 26484; 26486; 26487;
 26489; 26490; 26492; 26493; 26495; 26496; 26498; 26499;
 74994; 74991; 74992; 74993; 74995; 74996; 55796; 75001;
 74998; 74999; 75000; 75002; 75003; 57006; 75008; 75005;
 75006; 75007; 75009; 75010; 57014; 75015; 75012; 75013;
 75014; 75016; 75017; 58225; 75022; 75019; 75020; 75021;
 75023; 75024; 59435; 74983; 74980; 74981; 74982; 74985;
 74986; 74984; 28758; 19720; 19987; 19988; 19986; 19989;
 19948; 26150; 19985; 19984; 74990; 74997; 75004; 75011;
 75018; 74978; 63293; 63294; 63295; 63296; 55796; 63298;
 63299; 63300; 63301; 57006; 63303; 63304; 63305; 63306;
 57014; 63308; 63309; 63310; 63311; 58225; 63313; 63314;
 63315; 63316; 59435; 63284; 63285; 63287; 63288; 63286;
 28758; 19727; 20129; 20130; 20128; 20131; 19948; 32489;
 20127; 20126; 63292; 63297; 63302; 63307; 63312; 63283;
 63360; 63361; 63362; 63363; 55796; 63368; 63365; 63366;
 63367; 63369; 63370; 63372; 63373; 63374; 63375; 57006;
 63380; 63377; 63378; 63379; 63381; 63382; 63384; 63385;
 63386; 63387; 57014; 63392; 63389; 63390; 63391; 63393;
 63394; 63396; 63397; 63398; 63399; 58225; 63404; 63401;
 63402; 63403; 63405; 63406; 63408; 63409; 63410; 63411;
 59435; 63416; 63413; 63414; 63415; 63417; 63418; 63420;
 63421; 63423; 63424; 63422; 28758; 63352; 63349; 63350;
 63351; 63354; 63355; 63353; 19731; 20101; 20102; 20100;
 20103; 19948; 20050; 20051; 20049; 20052; 54820; 20099;
 20098; 20048; 20047; 63359; 63364; 63371; 63376; 63383;
 63388; 63395; 63400; 63407; 63412; 63419; 63347; 63704;
 63705; 63706; 63707; 55796; 63712; 63709; 63710; 63711;
 63713; 63714; 63716; 63717; 63718; 63719; 57006; 63724;
 63721; 63722; 63723; 63725; 63726; 63728; 63729; 63730;
 63731; 57014; 63736; 63733; 63734; 63735; 63737; 63738;
 63740; 63741; 63742; 63743; 58225; 63748; 63745; 63746;
 63747; 63749; 63750; 63752; 63753; 63754; 63755; 59435;
 63760; 63757; 63758; 63759; 63761; 63762; 63764; 63765;
 63767; 63768; 63766; 28758; 63696; 63693; 63694; 63695;
 63698; 63699; 63697; 20357; 20358; 20356; 20359; 19948;
 20350; 20351; 20349; 20352; 54803; 20355; 20354; 20348;
 20347; 63703; 63708; 63715; 63720; 63727; 63732; 63739;
 63744; 63751; 63756; 63763; 63691].
Definition statements := type_slice ++ CSRPortIRQSourceCones.satp_slice ++ CSRPortIRQSourceCones.misa_slice ++ CSRPortIRQSourceCones.sie_slice ++ CSRPortIRQSourceCones.sip_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortIRQSourceCones.satp_widths ++ CSRPortIRQSourceCones.misa_widths ++ CSRPortIRQSourceCones.sie_widths ++ CSRPortIRQSourceCones.sip_widths.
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
End CSRPortIRQSourceCertificate.

Module CSRPortIRQSourceEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortIRQSourceCertificate.type_slice CSRPortIRQSourceCertificate.leaves CSRPortIRQSourceCertificate.required CSRPortIRQSourceCertificate.positions CSRPortIRQSourceCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortIRQSourceCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortIRQSourceCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortIRQSourceCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQSourceCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQSourceCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortIRQSourceCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortIRQSourceCertificate.leaves te CSRPortIRQSourceCertificate.initial ->
 CSRPortIRQSourceCones.widths te CSRPortIRQSourceCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortIRQSourceCertificate.type_slice CSRPortIRQSourceCertificate.leaves CSRPortIRQSourceCertificate.initial Nodes CSRPortIRQSourceCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortIRQSourceCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQSourceCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQSourceCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortIRQSourceCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortIRQSourceCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortIRQSourceCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortIRQSourceCones.widths te CSRPortIRQSourceCertificate.required /\
 CSRPortIRQSourceCones.equations choices phase te s CSRPortIRQSourceCones.satp_slice /\
 CSRPortIRQSourceCones.equations choices phase te s CSRPortIRQSourceCones.misa_slice /\
 CSRPortIRQSourceCones.equations choices phase te s CSRPortIRQSourceCones.sie_slice /\
 CSRPortIRQSourceCones.equations choices phase te s CSRPortIRQSourceCones.sip_slice.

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
 have All st : List.In st CSRPortIRQSourceCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQSourceCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortIRQSourceCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortIRQSourceCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortIRQSourceCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortIRQSourceCertificate.initial Frame).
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
End CSRPortIRQSourceEvaluation.
