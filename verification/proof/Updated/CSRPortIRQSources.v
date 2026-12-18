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
 lo_module_0_stmt_19925;
 lo_module_0_stmt_19931;
 lo_module_0_stmt_19926;
 lo_module_0_stmt_19919;
 lo_module_0_stmt_19932;
 lo_module_0_stmt_19937;
 lo_module_0_stmt_19927;
 lo_module_0_stmt_19920;
 lo_module_0_stmt_19921;
 lo_module_0_stmt_19933;
 lo_module_0_stmt_19938;
 lo_module_0_stmt_19928;
 lo_module_0_stmt_19768;
 lo_module_0_stmt_19769;
 lo_module_0_stmt_19934;
 lo_module_0_stmt_19939;
 lo_module_0_stmt_19929;
 lo_module_0_stmt_19922;
 lo_module_0_stmt_19935;
 lo_module_0_stmt_19940;
 lo_module_0_stmt_19930;
 lo_module_0_stmt_19923;
 lo_module_0_stmt_19924;
 lo_module_0_stmt_19936;
 lo_module_0_stmt_19941;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_55776;
 lo_module_0_stmt_55777;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_56987;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_58205;
 lo_module_0_stmt_58206;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_59416;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_26477;
 lo_module_0_stmt_26478;
 lo_module_0_stmt_26480;
 lo_module_0_stmt_26481;
 lo_module_0_stmt_26483;
 lo_module_0_stmt_26484;
 lo_module_0_stmt_26486;
 lo_module_0_stmt_26487;
 lo_module_0_stmt_26489;
 lo_module_0_stmt_26490;
 lo_module_0_stmt_26492;
 lo_module_0_stmt_26493;
 lo_module_0_stmt_74976;
 lo_module_0_stmt_74973;
 lo_module_0_stmt_74974;
 lo_module_0_stmt_74975;
 lo_module_0_stmt_74977;
 lo_module_0_stmt_74978;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_74983;
 lo_module_0_stmt_74980;
 lo_module_0_stmt_74981;
 lo_module_0_stmt_74982;
 lo_module_0_stmt_74984;
 lo_module_0_stmt_74985;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_74990;
 lo_module_0_stmt_74987;
 lo_module_0_stmt_74988;
 lo_module_0_stmt_74989;
 lo_module_0_stmt_74991;
 lo_module_0_stmt_74992;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_74997;
 lo_module_0_stmt_74994;
 lo_module_0_stmt_74995;
 lo_module_0_stmt_74996;
 lo_module_0_stmt_74998;
 lo_module_0_stmt_74999;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_75004;
 lo_module_0_stmt_75001;
 lo_module_0_stmt_75002;
 lo_module_0_stmt_75003;
 lo_module_0_stmt_75005;
 lo_module_0_stmt_75006;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_74965;
 lo_module_0_stmt_74962;
 lo_module_0_stmt_74963;
 lo_module_0_stmt_74964;
 lo_module_0_stmt_74967;
 lo_module_0_stmt_74968;
 lo_module_0_stmt_74966;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19714;
 lo_module_0_stmt_19981;
 lo_module_0_stmt_19982;
 lo_module_0_stmt_19980;
 lo_module_0_stmt_19983;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_26144;
 lo_module_0_stmt_19979;
 lo_module_0_stmt_19978;
 lo_module_0_stmt_74972;
 lo_module_0_stmt_74979;
 lo_module_0_stmt_74986;
 lo_module_0_stmt_74993;
 lo_module_0_stmt_75000;
 lo_module_0_stmt_74960].
Definition satp_widths : seq (VarOrder.T * nat) := [::
 ((76027%num), 64);
 ((76023%num), 64);
 ((76932%num), 64);
 ((30773%num), 64);
 ((49028%num), 64);
 ((47823%num), 64);
 ((46612%num), 64);
 ((45407%num), 64);
 ((76025%num), 7);
 ((78886%num), 12);
 ((19671%num), 12);
 ((26367%num), 5);
 ((19145%num), 32);
 ((79007%num), 1);
 ((76553%num), 64);
 ((21029%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((30971%num), 64);
 ((78909%num), 64)].
Definition misa_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63275;
 lo_module_0_stmt_63276;
 lo_module_0_stmt_63277;
 lo_module_0_stmt_63278;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_63280;
 lo_module_0_stmt_63281;
 lo_module_0_stmt_63282;
 lo_module_0_stmt_63283;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_63285;
 lo_module_0_stmt_63286;
 lo_module_0_stmt_63287;
 lo_module_0_stmt_63288;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_63290;
 lo_module_0_stmt_63291;
 lo_module_0_stmt_63292;
 lo_module_0_stmt_63293;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_63295;
 lo_module_0_stmt_63296;
 lo_module_0_stmt_63297;
 lo_module_0_stmt_63298;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_63266;
 lo_module_0_stmt_63267;
 lo_module_0_stmt_63269;
 lo_module_0_stmt_63270;
 lo_module_0_stmt_63268;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19721;
 lo_module_0_stmt_20123;
 lo_module_0_stmt_20124;
 lo_module_0_stmt_20122;
 lo_module_0_stmt_20125;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_32483;
 lo_module_0_stmt_20121;
 lo_module_0_stmt_20120;
 lo_module_0_stmt_63274;
 lo_module_0_stmt_63279;
 lo_module_0_stmt_63284;
 lo_module_0_stmt_63289;
 lo_module_0_stmt_63294;
 lo_module_0_stmt_63265].
Definition misa_widths : seq (VarOrder.T * nat) := [::
 ((76597%num), 64);
 ((20533%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41706%num), 64);
 ((30773%num), 64);
 ((78909%num), 64)].
Definition sie_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63342;
 lo_module_0_stmt_63343;
 lo_module_0_stmt_63344;
 lo_module_0_stmt_63345;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_63350;
 lo_module_0_stmt_63347;
 lo_module_0_stmt_63348;
 lo_module_0_stmt_63349;
 lo_module_0_stmt_63351;
 lo_module_0_stmt_63352;
 lo_module_0_stmt_63354;
 lo_module_0_stmt_63355;
 lo_module_0_stmt_63356;
 lo_module_0_stmt_63357;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_63362;
 lo_module_0_stmt_63359;
 lo_module_0_stmt_63360;
 lo_module_0_stmt_63361;
 lo_module_0_stmt_63363;
 lo_module_0_stmt_63364;
 lo_module_0_stmt_63366;
 lo_module_0_stmt_63367;
 lo_module_0_stmt_63368;
 lo_module_0_stmt_63369;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_63374;
 lo_module_0_stmt_63371;
 lo_module_0_stmt_63372;
 lo_module_0_stmt_63373;
 lo_module_0_stmt_63375;
 lo_module_0_stmt_63376;
 lo_module_0_stmt_63378;
 lo_module_0_stmt_63379;
 lo_module_0_stmt_63380;
 lo_module_0_stmt_63381;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_63386;
 lo_module_0_stmt_63383;
 lo_module_0_stmt_63384;
 lo_module_0_stmt_63385;
 lo_module_0_stmt_63387;
 lo_module_0_stmt_63388;
 lo_module_0_stmt_63390;
 lo_module_0_stmt_63391;
 lo_module_0_stmt_63392;
 lo_module_0_stmt_63393;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_63398;
 lo_module_0_stmt_63395;
 lo_module_0_stmt_63396;
 lo_module_0_stmt_63397;
 lo_module_0_stmt_63399;
 lo_module_0_stmt_63400;
 lo_module_0_stmt_63402;
 lo_module_0_stmt_63403;
 lo_module_0_stmt_63405;
 lo_module_0_stmt_63406;
 lo_module_0_stmt_63404;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_63334;
 lo_module_0_stmt_63331;
 lo_module_0_stmt_63332;
 lo_module_0_stmt_63333;
 lo_module_0_stmt_63336;
 lo_module_0_stmt_63337;
 lo_module_0_stmt_63335;
 lo_module_0_stmt_19725;
 lo_module_0_stmt_20095;
 lo_module_0_stmt_20096;
 lo_module_0_stmt_20094;
 lo_module_0_stmt_20097;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20044;
 lo_module_0_stmt_20045;
 lo_module_0_stmt_20043;
 lo_module_0_stmt_20046;
 lo_module_0_stmt_54802;
 lo_module_0_stmt_20093;
 lo_module_0_stmt_20092;
 lo_module_0_stmt_20042;
 lo_module_0_stmt_20041;
 lo_module_0_stmt_63341;
 lo_module_0_stmt_63346;
 lo_module_0_stmt_63353;
 lo_module_0_stmt_63358;
 lo_module_0_stmt_63365;
 lo_module_0_stmt_63370;
 lo_module_0_stmt_63377;
 lo_module_0_stmt_63382;
 lo_module_0_stmt_63389;
 lo_module_0_stmt_63394;
 lo_module_0_stmt_63401;
 lo_module_0_stmt_63329].
Definition sie_widths : seq (VarOrder.T * nat) := [::
 ((76573%num), 64);
 ((21058%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41598%num), 64);
 ((30773%num), 64);
 ((41646%num), 64);
 ((78909%num), 64)].
Definition sip_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63686;
 lo_module_0_stmt_63687;
 lo_module_0_stmt_63688;
 lo_module_0_stmt_63689;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_63694;
 lo_module_0_stmt_63691;
 lo_module_0_stmt_63692;
 lo_module_0_stmt_63693;
 lo_module_0_stmt_63695;
 lo_module_0_stmt_63696;
 lo_module_0_stmt_63698;
 lo_module_0_stmt_63699;
 lo_module_0_stmt_63700;
 lo_module_0_stmt_63701;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_63706;
 lo_module_0_stmt_63703;
 lo_module_0_stmt_63704;
 lo_module_0_stmt_63705;
 lo_module_0_stmt_63707;
 lo_module_0_stmt_63708;
 lo_module_0_stmt_63710;
 lo_module_0_stmt_63711;
 lo_module_0_stmt_63712;
 lo_module_0_stmt_63713;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_63718;
 lo_module_0_stmt_63715;
 lo_module_0_stmt_63716;
 lo_module_0_stmt_63717;
 lo_module_0_stmt_63719;
 lo_module_0_stmt_63720;
 lo_module_0_stmt_63722;
 lo_module_0_stmt_63723;
 lo_module_0_stmt_63724;
 lo_module_0_stmt_63725;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_63730;
 lo_module_0_stmt_63727;
 lo_module_0_stmt_63728;
 lo_module_0_stmt_63729;
 lo_module_0_stmt_63731;
 lo_module_0_stmt_63732;
 lo_module_0_stmt_63734;
 lo_module_0_stmt_63735;
 lo_module_0_stmt_63736;
 lo_module_0_stmt_63737;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_63742;
 lo_module_0_stmt_63739;
 lo_module_0_stmt_63740;
 lo_module_0_stmt_63741;
 lo_module_0_stmt_63743;
 lo_module_0_stmt_63744;
 lo_module_0_stmt_63746;
 lo_module_0_stmt_63747;
 lo_module_0_stmt_63749;
 lo_module_0_stmt_63750;
 lo_module_0_stmt_63748;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_63678;
 lo_module_0_stmt_63675;
 lo_module_0_stmt_63676;
 lo_module_0_stmt_63677;
 lo_module_0_stmt_63680;
 lo_module_0_stmt_63681;
 lo_module_0_stmt_63679;
 lo_module_0_stmt_20351;
 lo_module_0_stmt_20352;
 lo_module_0_stmt_20350;
 lo_module_0_stmt_20353;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20344;
 lo_module_0_stmt_20345;
 lo_module_0_stmt_20343;
 lo_module_0_stmt_20346;
 lo_module_0_stmt_54785;
 lo_module_0_stmt_20349;
 lo_module_0_stmt_20348;
 lo_module_0_stmt_20342;
 lo_module_0_stmt_20341;
 lo_module_0_stmt_63685;
 lo_module_0_stmt_63690;
 lo_module_0_stmt_63697;
 lo_module_0_stmt_63702;
 lo_module_0_stmt_63709;
 lo_module_0_stmt_63714;
 lo_module_0_stmt_63721;
 lo_module_0_stmt_63726;
 lo_module_0_stmt_63733;
 lo_module_0_stmt_63738;
 lo_module_0_stmt_63745;
 lo_module_0_stmt_63673].
Definition sip_widths : seq (VarOrder.T * nat) := [::
 ((76575%num), 64);
 ((21032%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41283%num), 64);
 ((30773%num), 64);
 ((41331%num), 64);
 ((78909%num), 64);
 ((78911%num), 1)].
End CSRPortIRQSourceCones.

Module CSRPortIRQSourceCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11069%num); (11070%num); (11499%num); (11500%num); (11515%num); (11516%num); (11521%num); (11522%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11611%num); (75980%num); (76023%num); (76025%num); (76027%num); (76029%num); (76537%num); (76539%num);
 (76541%num); (76543%num); (76545%num); (76547%num); (76549%num); (76551%num); (76553%num); (76554%num);
 (76555%num); (76557%num); (76559%num); (76561%num); (76563%num); (76565%num); (76567%num); (76569%num);
 (76571%num); (76573%num); (76574%num); (76575%num); (76576%num); (76577%num); (76579%num); (76581%num);
 (76583%num); (76585%num); (76587%num); (76589%num); (76591%num); (76593%num); (76595%num); (76597%num);
 (76598%num); (76640%num); (76642%num); (76644%num); (76646%num)].
Definition regs : seq VarOrder.T := [::
 (76553%num); (76554%num); (76597%num); (76598%num); (76573%num); (76574%num); (76575%num); (76576%num);
 (11069%num); (11521%num); (11515%num); (11499%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_19717; lo_module_0_stmt_19771; lo_module_0_stmt_19772; lo_module_0_stmt_19715; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19776; lo_module_0_stmt_19762;
 lo_module_0_stmt_19778; lo_module_0_stmt_19779; lo_module_0_stmt_19780; lo_module_0_stmt_19756; lo_module_0_stmt_19782; lo_module_0_stmt_19783; lo_module_0_stmt_19784; lo_module_0_stmt_19684;
 lo_module_0_stmt_19786; lo_module_0_stmt_19787; lo_module_0_stmt_19788; lo_module_0_stmt_19723; lo_module_0_stmt_19790; lo_module_0_stmt_19791; lo_module_0_stmt_19792; lo_module_0_stmt_19680;
 lo_module_0_stmt_19794; lo_module_0_stmt_19795; lo_module_0_stmt_19796; lo_module_0_stmt_19686; lo_module_0_stmt_19798; lo_module_0_stmt_19799; lo_module_0_stmt_19800; lo_module_0_stmt_19736;
 lo_module_0_stmt_19802; lo_module_0_stmt_19803; lo_module_0_stmt_19804; lo_module_0_stmt_19730; lo_module_0_stmt_19806; lo_module_0_stmt_19807; lo_module_0_stmt_19808; lo_module_0_stmt_19716;
 lo_module_0_stmt_19810; lo_module_0_stmt_19811; lo_module_0_stmt_19812; lo_module_0_stmt_19814; lo_module_0_stmt_19815; lo_module_0_stmt_19816; lo_module_0_stmt_19587; lo_module_0_stmt_19707;
 lo_module_0_stmt_19586; lo_module_0_stmt_19708; lo_module_0_stmt_19709; lo_module_0_stmt_19585; lo_module_0_stmt_19710; lo_module_0_stmt_19711; lo_module_0_stmt_19584; lo_module_0_stmt_19702;
 lo_module_0_stmt_19583; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19582; lo_module_0_stmt_19705; lo_module_0_stmt_19706; lo_module_0_stmt_19712; lo_module_0_stmt_19581;
 lo_module_0_stmt_19696; lo_module_0_stmt_19580; lo_module_0_stmt_19697; lo_module_0_stmt_19698; lo_module_0_stmt_19579; lo_module_0_stmt_19699; lo_module_0_stmt_19700; lo_module_0_stmt_19578;
 lo_module_0_stmt_19691; lo_module_0_stmt_19577; lo_module_0_stmt_19692; lo_module_0_stmt_19693; lo_module_0_stmt_19576; lo_module_0_stmt_19694; lo_module_0_stmt_19695; lo_module_0_stmt_19701;
 lo_module_0_stmt_19713; lo_module_0_stmt_19818; lo_module_0_stmt_19819; lo_module_0_stmt_19820; lo_module_0_stmt_19644; lo_module_0_stmt_19822; lo_module_0_stmt_19823; lo_module_0_stmt_19824;
 lo_module_0_stmt_19728; lo_module_0_stmt_19826; lo_module_0_stmt_19827; lo_module_0_stmt_19828; lo_module_0_stmt_19726; lo_module_0_stmt_19830; lo_module_0_stmt_19831; lo_module_0_stmt_19832;
 lo_module_0_stmt_19667; lo_module_0_stmt_19834; lo_module_0_stmt_19835; lo_module_0_stmt_19836; lo_module_0_stmt_19766; lo_module_0_stmt_19838; lo_module_0_stmt_19839; lo_module_0_stmt_19840;
 lo_module_0_stmt_19690; lo_module_0_stmt_19842; lo_module_0_stmt_19843; lo_module_0_stmt_19844; lo_module_0_stmt_19722; lo_module_0_stmt_19846; lo_module_0_stmt_19847; lo_module_0_stmt_19848;
 lo_module_0_stmt_19720; lo_module_0_stmt_19850; lo_module_0_stmt_19851; lo_module_0_stmt_19852; lo_module_0_stmt_19665; lo_module_0_stmt_19854; lo_module_0_stmt_19855; lo_module_0_stmt_19856;
 lo_module_0_stmt_19760; lo_module_0_stmt_19858; lo_module_0_stmt_19859; lo_module_0_stmt_19860; lo_module_0_stmt_19746; lo_module_0_stmt_19747; lo_module_0_stmt_19744; lo_module_0_stmt_19745;
 lo_module_0_stmt_19748; lo_module_0_stmt_19741; lo_module_0_stmt_19742; lo_module_0_stmt_19739; lo_module_0_stmt_19740; lo_module_0_stmt_19743; lo_module_0_stmt_19749; lo_module_0_stmt_19750;
 lo_module_0_stmt_19862; lo_module_0_stmt_19863; lo_module_0_stmt_19864; lo_module_0_stmt_19669; lo_module_0_stmt_19866; lo_module_0_stmt_19867; lo_module_0_stmt_19868; lo_module_0_stmt_19758;
 lo_module_0_stmt_19870; lo_module_0_stmt_19871; lo_module_0_stmt_19872; lo_module_0_stmt_19724; lo_module_0_stmt_19874; lo_module_0_stmt_19875; lo_module_0_stmt_19876; lo_module_0_stmt_19764;
 lo_module_0_stmt_19878; lo_module_0_stmt_19879; lo_module_0_stmt_19880; lo_module_0_stmt_19718; lo_module_0_stmt_19882; lo_module_0_stmt_19883; lo_module_0_stmt_19884; lo_module_0_stmt_19754;
 lo_module_0_stmt_19886; lo_module_0_stmt_19887; lo_module_0_stmt_19888; lo_module_0_stmt_19732; lo_module_0_stmt_19890; lo_module_0_stmt_19891; lo_module_0_stmt_19892; lo_module_0_stmt_19719;
 lo_module_0_stmt_19894; lo_module_0_stmt_19895; lo_module_0_stmt_19896; lo_module_0_stmt_19734; lo_module_0_stmt_19898; lo_module_0_stmt_19899; lo_module_0_stmt_19900; lo_module_0_stmt_19738;
 lo_module_0_stmt_19902; lo_module_0_stmt_19903; lo_module_0_stmt_19904; lo_module_0_stmt_19682; lo_module_0_stmt_19906; lo_module_0_stmt_19907; lo_module_0_stmt_19908; lo_module_0_stmt_19752;
 lo_module_0_stmt_19910; lo_module_0_stmt_19911; lo_module_0_stmt_19912; lo_module_0_stmt_19688; lo_module_0_stmt_19914; lo_module_0_stmt_19915; lo_module_0_stmt_19916; lo_module_0_stmt_19917;
 lo_module_0_stmt_19918; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414; lo_module_0_stmt_26415;
 lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423;
 lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431;
 lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439;
 lo_module_0_stmt_26440; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727;
 lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735;
 lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743;
 lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751;
 lo_module_0_stmt_28752; lo_module_0_stmt_55775; lo_module_0_stmt_56986; lo_module_0_stmt_58204; lo_module_0_stmt_59415; lo_module_0_stmt_19767; lo_module_0_stmt_32794; lo_module_0_stmt_32795;
 lo_module_0_stmt_32796; lo_module_0_stmt_32797; lo_module_0_stmt_32798; lo_module_0_stmt_32799; lo_module_0_stmt_32800; lo_module_0_stmt_32801; lo_module_0_stmt_32802; lo_module_0_stmt_32803;
 lo_module_0_stmt_32804; lo_module_0_stmt_32805; lo_module_0_stmt_32806; lo_module_0_stmt_32807; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320; lo_module_0_stmt_28322;
 lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28341;
 lo_module_0_stmt_28346; lo_module_0_stmt_28351; lo_module_0_stmt_28356; lo_module_0_stmt_28361; lo_module_0_stmt_28366; lo_module_0_stmt_28371; lo_module_0_stmt_28376; lo_module_0_stmt_28381;
 lo_module_0_stmt_28386; lo_module_0_stmt_28391; lo_module_0_stmt_28396; lo_module_0_stmt_28401; lo_module_0_stmt_28405; lo_module_0_stmt_28409; lo_module_0_stmt_28414; lo_module_0_stmt_28420;
 lo_module_0_stmt_28428; lo_module_0_stmt_28436; lo_module_0_stmt_28440; lo_module_0_stmt_28451; lo_module_0_stmt_28460; lo_module_0_stmt_28474; lo_module_0_stmt_28478; lo_module_0_stmt_28486;
 lo_module_0_stmt_28494; lo_module_0_stmt_28498; lo_module_0_stmt_28503; lo_module_0_stmt_28508; lo_module_0_stmt_28513; lo_module_0_stmt_28518; lo_module_0_stmt_28523; lo_module_0_stmt_28525;
 lo_module_0_stmt_28527; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28532; lo_module_0_stmt_28534; lo_module_0_stmt_28536; lo_module_0_stmt_28538; lo_module_0_stmt_28540;
 lo_module_0_stmt_28542; lo_module_0_stmt_28547; lo_module_0_stmt_28552; lo_module_0_stmt_28557; lo_module_0_stmt_28562; lo_module_0_stmt_28567; lo_module_0_stmt_28572; lo_module_0_stmt_28577;
 lo_module_0_stmt_28582; lo_module_0_stmt_28587; lo_module_0_stmt_28592; lo_module_0_stmt_28594; lo_module_0_stmt_28596; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602;
 lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28611; lo_module_0_stmt_28612; lo_module_0_stmt_28613; lo_module_0_stmt_28615;
 lo_module_0_stmt_28617; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28624; lo_module_0_stmt_28625; lo_module_0_stmt_28626; lo_module_0_stmt_28627;
 lo_module_0_stmt_28628; lo_module_0_stmt_28629; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28636;
 lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644;
 lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652;
 lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660;
 lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668;
 lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676;
 lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684;
 lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692;
 lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700;
 lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708;
 lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716;
 lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_26301; lo_module_0_stmt_26302; lo_module_0_stmt_26303; lo_module_0_stmt_19956;
 lo_module_0_stmt_19957; lo_module_0_stmt_19958; lo_module_0_stmt_19946; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19952; lo_module_0_stmt_19953; lo_module_0_stmt_19954;
 lo_module_0_stmt_19955; lo_module_0_stmt_19959; lo_module_0_stmt_19960; lo_module_0_stmt_19961; lo_module_0_stmt_19962; lo_module_0_stmt_19963; lo_module_0_stmt_19964; lo_module_0_stmt_19970;
 lo_module_0_stmt_19971; lo_module_0_stmt_19972; lo_module_0_stmt_19965; lo_module_0_stmt_19966; lo_module_0_stmt_19967; lo_module_0_stmt_19968; lo_module_0_stmt_19969; lo_module_0_stmt_19973;
 lo_module_0_stmt_19974; lo_module_0_stmt_19975; lo_module_0_stmt_19976; lo_module_0_stmt_19977; lo_module_0_stmt_26144; lo_module_0_stmt_55776; lo_module_0_stmt_55777; lo_module_0_stmt_55778;
 lo_module_0_stmt_56987; lo_module_0_stmt_56988; lo_module_0_stmt_56996; lo_module_0_stmt_58205; lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_59416; lo_module_0_stmt_59417;
 lo_module_0_stmt_74966; lo_module_0_stmt_19931; lo_module_0_stmt_19919; lo_module_0_stmt_19932; lo_module_0_stmt_19937; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19933;
 lo_module_0_stmt_19938; lo_module_0_stmt_19768; lo_module_0_stmt_19769; lo_module_0_stmt_19934; lo_module_0_stmt_19939; lo_module_0_stmt_19922; lo_module_0_stmt_19935; lo_module_0_stmt_19940;
 lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19936; lo_module_0_stmt_19941; lo_module_0_stmt_19942; lo_module_0_stmt_32483; lo_module_0_stmt_63268; lo_module_0_stmt_54802;
 lo_module_0_stmt_63404; lo_module_0_stmt_63335; lo_module_0_stmt_54785; lo_module_0_stmt_63748; lo_module_0_stmt_63679; lo_module_0_stmt_20332; lo_module_0_stmt_20333].
Definition positions : seq nat := [::
 19717; 19771; 19772; 19715; 19774; 19775; 19776; 19762;
 19778; 19779; 19780; 19756; 19782; 19783; 19784; 19684;
 19786; 19787; 19788; 19723; 19790; 19791; 19792; 19680;
 19794; 19795; 19796; 19686; 19798; 19799; 19800; 19736;
 19802; 19803; 19804; 19730; 19806; 19807; 19808; 19716;
 19810; 19811; 19812; 19814; 19815; 19816; 19587; 19707;
 19586; 19708; 19709; 19585; 19710; 19711; 19584; 19702;
 19583; 19703; 19704; 19582; 19705; 19706; 19712; 19581;
 19696; 19580; 19697; 19698; 19579; 19699; 19700; 19578;
 19691; 19577; 19692; 19693; 19576; 19694; 19695; 19701;
 19713; 19818; 19819; 19820; 19644; 19822; 19823; 19824;
 19728; 19826; 19827; 19828; 19726; 19830; 19831; 19832;
 19667; 19834; 19835; 19836; 19766; 19838; 19839; 19840;
 19690; 19842; 19843; 19844; 19722; 19846; 19847; 19848;
 19720; 19850; 19851; 19852; 19665; 19854; 19855; 19856;
 19760; 19858; 19859; 19860; 19746; 19747; 19744; 19745;
 19748; 19741; 19742; 19739; 19740; 19743; 19749; 19750;
 19862; 19863; 19864; 19669; 19866; 19867; 19868; 19758;
 19870; 19871; 19872; 19724; 19874; 19875; 19876; 19764;
 19878; 19879; 19880; 19718; 19882; 19883; 19884; 19754;
 19886; 19887; 19888; 19732; 19890; 19891; 19892; 19719;
 19894; 19895; 19896; 19734; 19898; 19899; 19900; 19738;
 19902; 19903; 19904; 19682; 19906; 19907; 19908; 19752;
 19910; 19911; 19912; 19688; 19914; 19915; 19916; 19917;
 19918; 26409; 26410; 26411; 26412; 26413; 26414; 26415;
 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423;
 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431;
 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439;
 26440; 28721; 28722; 28723; 28724; 28725; 28726; 28727;
 28728; 28729; 28730; 28731; 28732; 28733; 28734; 28735;
 28736; 28737; 28738; 28739; 28740; 28741; 28742; 28743;
 28744; 28745; 28746; 28747; 28748; 28749; 28750; 28751;
 28752; 55775; 56986; 58204; 59415; 19767; 32794; 32795;
 32796; 32797; 32798; 32799; 32800; 32801; 32802; 32803;
 32804; 32805; 32806; 32807; 28316; 28318; 28320; 28322;
 28324; 28326; 28328; 28330; 28332; 28334; 28336; 28341;
 28346; 28351; 28356; 28361; 28366; 28371; 28376; 28381;
 28386; 28391; 28396; 28401; 28405; 28409; 28414; 28420;
 28428; 28436; 28440; 28451; 28460; 28474; 28478; 28486;
 28494; 28498; 28503; 28508; 28513; 28518; 28523; 28525;
 28527; 28529; 28531; 28532; 28534; 28536; 28538; 28540;
 28542; 28547; 28552; 28557; 28562; 28567; 28572; 28577;
 28582; 28587; 28592; 28594; 28596; 28598; 28600; 28602;
 28604; 28606; 28608; 28610; 28611; 28612; 28613; 28615;
 28617; 28619; 28621; 28623; 28624; 28625; 28626; 28627;
 28628; 28629; 28631; 28632; 28633; 28634; 28635; 28636;
 28637; 28638; 28639; 28640; 28641; 28642; 28643; 28644;
 28645; 28646; 28647; 28648; 28649; 28650; 28651; 28652;
 28653; 28654; 28655; 28656; 28657; 28658; 28659; 28660;
 28661; 28662; 28663; 28664; 28665; 28666; 28667; 28668;
 28669; 28670; 28671; 28672; 28673; 28674; 28675; 28676;
 28677; 28678; 28679; 28680; 28681; 28682; 28683; 28684;
 28685; 28686; 28687; 28688; 28689; 28690; 28691; 28692;
 28693; 28694; 28695; 28696; 28697; 28698; 28699; 28700;
 28701; 28702; 28703; 28704; 28705; 28706; 28707; 28708;
 28709; 28710; 28711; 28712; 28713; 28714; 28715; 28716;
 28717; 28718; 28719; 28720; 26301; 26302; 26303; 19956;
 19957; 19958; 19946; 19947; 19948; 19952; 19953; 19954;
 19955; 19959; 19960; 19961; 19962; 19963; 19964; 19970;
 19971; 19972; 19965; 19966; 19967; 19968; 19969; 19973;
 19974; 19975; 19976; 19977; 26144; 55776; 55777; 55778;
 56987; 56988; 56996; 58205; 58206; 58207; 59416; 59417;
 74966; 19931; 19919; 19932; 19937; 19920; 19921; 19933;
 19938; 19768; 19769; 19934; 19939; 19922; 19935; 19940;
 19923; 19924; 19936; 19941; 19942; 32483; 63268; 54802;
 63404; 63335; 54785; 63748; 63679; 20332; 20333; 19925;
 19931; 19926; 19919; 19932; 19937; 19927; 19920; 19921;
 19933; 19938; 19928; 19768; 19769; 19934; 19939; 19929;
 19922; 19935; 19940; 19930; 19923; 19924; 19936; 19941;
 19942; 55776; 55777; 55778; 56987; 56988; 56996; 58205;
 58206; 58207; 59416; 59417; 26477; 26478; 26480; 26481;
 26483; 26484; 26486; 26487; 26489; 26490; 26492; 26493;
 74976; 74973; 74974; 74975; 74977; 74978; 55778; 74983;
 74980; 74981; 74982; 74984; 74985; 56988; 74990; 74987;
 74988; 74989; 74991; 74992; 56996; 74997; 74994; 74995;
 74996; 74998; 74999; 58207; 75004; 75001; 75002; 75003;
 75005; 75006; 59417; 74965; 74962; 74963; 74964; 74967;
 74968; 74966; 28752; 19714; 19981; 19982; 19980; 19983;
 19942; 26144; 19979; 19978; 74972; 74979; 74986; 74993;
 75000; 74960; 63275; 63276; 63277; 63278; 55778; 63280;
 63281; 63282; 63283; 56988; 63285; 63286; 63287; 63288;
 56996; 63290; 63291; 63292; 63293; 58207; 63295; 63296;
 63297; 63298; 59417; 63266; 63267; 63269; 63270; 63268;
 28752; 19721; 20123; 20124; 20122; 20125; 19942; 32483;
 20121; 20120; 63274; 63279; 63284; 63289; 63294; 63265;
 63342; 63343; 63344; 63345; 55778; 63350; 63347; 63348;
 63349; 63351; 63352; 63354; 63355; 63356; 63357; 56988;
 63362; 63359; 63360; 63361; 63363; 63364; 63366; 63367;
 63368; 63369; 56996; 63374; 63371; 63372; 63373; 63375;
 63376; 63378; 63379; 63380; 63381; 58207; 63386; 63383;
 63384; 63385; 63387; 63388; 63390; 63391; 63392; 63393;
 59417; 63398; 63395; 63396; 63397; 63399; 63400; 63402;
 63403; 63405; 63406; 63404; 28752; 63334; 63331; 63332;
 63333; 63336; 63337; 63335; 19725; 20095; 20096; 20094;
 20097; 19942; 20044; 20045; 20043; 20046; 54802; 20093;
 20092; 20042; 20041; 63341; 63346; 63353; 63358; 63365;
 63370; 63377; 63382; 63389; 63394; 63401; 63329; 63686;
 63687; 63688; 63689; 55778; 63694; 63691; 63692; 63693;
 63695; 63696; 63698; 63699; 63700; 63701; 56988; 63706;
 63703; 63704; 63705; 63707; 63708; 63710; 63711; 63712;
 63713; 56996; 63718; 63715; 63716; 63717; 63719; 63720;
 63722; 63723; 63724; 63725; 58207; 63730; 63727; 63728;
 63729; 63731; 63732; 63734; 63735; 63736; 63737; 59417;
 63742; 63739; 63740; 63741; 63743; 63744; 63746; 63747;
 63749; 63750; 63748; 28752; 63678; 63675; 63676; 63677;
 63680; 63681; 63679; 20351; 20352; 20350; 20353; 19942;
 20344; 20345; 20343; 20346; 54785; 20349; 20348; 20342;
 20341; 63685; 63690; 63697; 63702; 63709; 63714; 63721;
 63726; 63733; 63738; 63745; 63673].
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
