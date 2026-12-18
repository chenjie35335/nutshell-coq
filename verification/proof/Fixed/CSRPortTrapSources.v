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
From NutFixed Require Import CSRPortLocal.
Module CSRPortTrapSourceCones.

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

Definition sepc_slice : seq LoCircuit.LoCircuit.stmt := [::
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
 lo_module_0_stmt_55797;
 lo_module_0_stmt_54426;
 lo_module_0_stmt_54427;
 lo_module_0_stmt_54428;
 lo_module_0_stmt_55798;
 lo_module_0_stmt_55799;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_57007;
 lo_module_0_stmt_55801;
 lo_module_0_stmt_55802;
 lo_module_0_stmt_55803;
 lo_module_0_stmt_57008;
 lo_module_0_stmt_57009;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_57015;
 lo_module_0_stmt_57011;
 lo_module_0_stmt_57012;
 lo_module_0_stmt_57013;
 lo_module_0_stmt_57016;
 lo_module_0_stmt_57017;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_58226;
 lo_module_0_stmt_57019;
 lo_module_0_stmt_57020;
 lo_module_0_stmt_57021;
 lo_module_0_stmt_58227;
 lo_module_0_stmt_58228;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_59436;
 lo_module_0_stmt_58230;
 lo_module_0_stmt_58231;
 lo_module_0_stmt_58232;
 lo_module_0_stmt_59437;
 lo_module_0_stmt_59438;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_59444;
 lo_module_0_stmt_59440;
 lo_module_0_stmt_59441;
 lo_module_0_stmt_59442;
 lo_module_0_stmt_59445;
 lo_module_0_stmt_59446;
 lo_module_0_stmt_59443;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19691;
 lo_module_0_stmt_20029;
 lo_module_0_stmt_20030;
 lo_module_0_stmt_20028;
 lo_module_0_stmt_20031;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_21393;
 lo_module_0_stmt_20027;
 lo_module_0_stmt_20026;
 lo_module_0_stmt_54424;
 lo_module_0_stmt_55800;
 lo_module_0_stmt_57010;
 lo_module_0_stmt_57018;
 lo_module_0_stmt_58229;
 lo_module_0_stmt_59439].
Definition sepc_widths : seq (VarOrder.T * nat) := [::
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
 ((76571%num), 64);
 ((21041%num), 64);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((45400%num), 64);
 ((78921%num), 64);
 ((78026%num), 25);
 ((76034%num), 39)].
Definition scause_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74775;
 lo_module_0_stmt_74772;
 lo_module_0_stmt_74773;
 lo_module_0_stmt_74774;
 lo_module_0_stmt_74776;
 lo_module_0_stmt_74777;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_74782;
 lo_module_0_stmt_74779;
 lo_module_0_stmt_74780;
 lo_module_0_stmt_74781;
 lo_module_0_stmt_74783;
 lo_module_0_stmt_74784;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_74789;
 lo_module_0_stmt_74786;
 lo_module_0_stmt_74787;
 lo_module_0_stmt_74788;
 lo_module_0_stmt_74790;
 lo_module_0_stmt_74791;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_74796;
 lo_module_0_stmt_74793;
 lo_module_0_stmt_74794;
 lo_module_0_stmt_74795;
 lo_module_0_stmt_74797;
 lo_module_0_stmt_74798;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_74803;
 lo_module_0_stmt_74800;
 lo_module_0_stmt_74801;
 lo_module_0_stmt_74802;
 lo_module_0_stmt_74804;
 lo_module_0_stmt_74805;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_74760;
 lo_module_0_stmt_74757;
 lo_module_0_stmt_74758;
 lo_module_0_stmt_74759;
 lo_module_0_stmt_74762;
 lo_module_0_stmt_74763;
 lo_module_0_stmt_74761;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19693;
 lo_module_0_stmt_20257;
 lo_module_0_stmt_20258;
 lo_module_0_stmt_20256;
 lo_module_0_stmt_20259;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20838;
 lo_module_0_stmt_74768;
 lo_module_0_stmt_74767;
 lo_module_0_stmt_74770;
 lo_module_0_stmt_74769;
 lo_module_0_stmt_20255;
 lo_module_0_stmt_20254;
 lo_module_0_stmt_74771;
 lo_module_0_stmt_74778;
 lo_module_0_stmt_74785;
 lo_module_0_stmt_74792;
 lo_module_0_stmt_74799;
 lo_module_0_stmt_74755].
Definition scause_widths : seq (VarOrder.T * nat) := [::
 ((76575%num), 64);
 ((21038%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31183%num), 64);
 ((30773%num), 64);
 ((78921%num), 64);
 ((78463%num), 64);
 ((78462%num), 4);
 ((19341%num), 6);
 ((31176%num), 31);
 ((31175%num), 63)].
Definition mcause_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63622;
 lo_module_0_stmt_63619;
 lo_module_0_stmt_63620;
 lo_module_0_stmt_63621;
 lo_module_0_stmt_63623;
 lo_module_0_stmt_63624;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_63629;
 lo_module_0_stmt_63626;
 lo_module_0_stmt_63627;
 lo_module_0_stmt_63628;
 lo_module_0_stmt_63630;
 lo_module_0_stmt_63631;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_63636;
 lo_module_0_stmt_63633;
 lo_module_0_stmt_63634;
 lo_module_0_stmt_63635;
 lo_module_0_stmt_63637;
 lo_module_0_stmt_63638;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_63643;
 lo_module_0_stmt_63640;
 lo_module_0_stmt_63641;
 lo_module_0_stmt_63642;
 lo_module_0_stmt_63644;
 lo_module_0_stmt_63645;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_63650;
 lo_module_0_stmt_63647;
 lo_module_0_stmt_63648;
 lo_module_0_stmt_63649;
 lo_module_0_stmt_63651;
 lo_module_0_stmt_63652;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_63611;
 lo_module_0_stmt_63608;
 lo_module_0_stmt_63609;
 lo_module_0_stmt_63610;
 lo_module_0_stmt_63613;
 lo_module_0_stmt_63614;
 lo_module_0_stmt_63612;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19741;
 lo_module_0_stmt_20036;
 lo_module_0_stmt_20037;
 lo_module_0_stmt_20035;
 lo_module_0_stmt_20038;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20838;
 lo_module_0_stmt_63681;
 lo_module_0_stmt_63680;
 lo_module_0_stmt_63683;
 lo_module_0_stmt_63682;
 lo_module_0_stmt_20034;
 lo_module_0_stmt_20033;
 lo_module_0_stmt_63618;
 lo_module_0_stmt_63625;
 lo_module_0_stmt_63632;
 lo_module_0_stmt_63639;
 lo_module_0_stmt_63646;
 lo_module_0_stmt_63606].
Definition mcause_widths : seq (VarOrder.T * nat) := [::
 ((76581%num), 64);
 ((21505%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41410%num), 64);
 ((30773%num), 64);
 ((78921%num), 64);
 ((78463%num), 64);
 ((78462%num), 4);
 ((19341%num), 6);
 ((41346%num), 31);
 ((41345%num), 63)].
Definition mcounteren_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_74299;
 lo_module_0_stmt_74296;
 lo_module_0_stmt_74297;
 lo_module_0_stmt_74298;
 lo_module_0_stmt_74300;
 lo_module_0_stmt_74301;
 lo_module_0_stmt_55796;
 lo_module_0_stmt_74306;
 lo_module_0_stmt_74303;
 lo_module_0_stmt_74304;
 lo_module_0_stmt_74305;
 lo_module_0_stmt_74307;
 lo_module_0_stmt_74308;
 lo_module_0_stmt_57006;
 lo_module_0_stmt_74313;
 lo_module_0_stmt_74310;
 lo_module_0_stmt_74311;
 lo_module_0_stmt_74312;
 lo_module_0_stmt_74314;
 lo_module_0_stmt_74315;
 lo_module_0_stmt_57014;
 lo_module_0_stmt_74320;
 lo_module_0_stmt_74317;
 lo_module_0_stmt_74318;
 lo_module_0_stmt_74319;
 lo_module_0_stmt_74321;
 lo_module_0_stmt_74322;
 lo_module_0_stmt_58225;
 lo_module_0_stmt_74327;
 lo_module_0_stmt_74324;
 lo_module_0_stmt_74325;
 lo_module_0_stmt_74326;
 lo_module_0_stmt_74328;
 lo_module_0_stmt_74329;
 lo_module_0_stmt_59435;
 lo_module_0_stmt_74288;
 lo_module_0_stmt_74285;
 lo_module_0_stmt_74286;
 lo_module_0_stmt_74287;
 lo_module_0_stmt_74290;
 lo_module_0_stmt_74291;
 lo_module_0_stmt_74289;
 lo_module_0_stmt_28758;
 lo_module_0_stmt_19735;
 lo_module_0_stmt_20043;
 lo_module_0_stmt_20044;
 lo_module_0_stmt_20042;
 lo_module_0_stmt_20045;
 lo_module_0_stmt_19948;
 lo_module_0_stmt_20041;
 lo_module_0_stmt_20040;
 lo_module_0_stmt_74295;
 lo_module_0_stmt_74302;
 lo_module_0_stmt_74309;
 lo_module_0_stmt_74316;
 lo_module_0_stmt_74323;
 lo_module_0_stmt_74283].
Definition mcounteren_widths : seq (VarOrder.T * nat) := [::
 ((76593%num), 64);
 ((21064%num), 64);
 ((19671%num), 12);
 ((78898%num), 12);
 ((79019%num), 1);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31622%num), 64);
 ((30773%num), 64);
 ((78921%num), 64)].
End CSRPortTrapSourceCones.

Module CSRPortTrapSourceCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11073%num); (11074%num); (11075%num); (11076%num); (11501%num); (11502%num); (11511%num); (11512%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11611%num); (75992%num); (76000%num); (76001%num); (76002%num); (76003%num); (76004%num); (76005%num);
 (76006%num); (76007%num); (76008%num); (76009%num); (76010%num); (76011%num); (76034%num); (76035%num);
 (76037%num); (76039%num); (76041%num); (76549%num); (76551%num); (76553%num); (76555%num); (76557%num);
 (76559%num); (76561%num); (76563%num); (76565%num); (76567%num); (76569%num); (76571%num); (76572%num);
 (76573%num); (76575%num); (76576%num); (76577%num); (76579%num); (76581%num); (76582%num); (76583%num);
 (76585%num); (76589%num); (76591%num); (76593%num); (76594%num); (76595%num); (76597%num); (76599%num);
 (76601%num); (76603%num); (76605%num); (76607%num); (76609%num); (76652%num); (76654%num); (76656%num);
 (76658%num)].
Definition regs : seq VarOrder.T := [::
 (76571%num); (76572%num); (76575%num); (76576%num); (76581%num); (76582%num); (76593%num); (76594%num);
 (11075%num); (11073%num); (11501%num); (11511%num)].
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
 lo_module_0_stmt_19980; lo_module_0_stmt_19981; lo_module_0_stmt_19982; lo_module_0_stmt_19983; lo_module_0_stmt_54425; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796;
 lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_57014; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_59434; lo_module_0_stmt_59435;
 lo_module_0_stmt_59443; lo_module_0_stmt_19937; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939;
 lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946;
 lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_21392; lo_module_0_stmt_54807; lo_module_0_stmt_74761;
 lo_module_0_stmt_20740; lo_module_0_stmt_20741; lo_module_0_stmt_20738; lo_module_0_stmt_20739; lo_module_0_stmt_20742; lo_module_0_stmt_20735; lo_module_0_stmt_20736; lo_module_0_stmt_20733;
 lo_module_0_stmt_20734; lo_module_0_stmt_20737; lo_module_0_stmt_20743; lo_module_0_stmt_20744; lo_module_0_stmt_20836; lo_module_0_stmt_20724; lo_module_0_stmt_20725; lo_module_0_stmt_20726;
 lo_module_0_stmt_20727; lo_module_0_stmt_20728; lo_module_0_stmt_20729; lo_module_0_stmt_20730; lo_module_0_stmt_20731; lo_module_0_stmt_20732; lo_module_0_stmt_20809; lo_module_0_stmt_20811;
 lo_module_0_stmt_20813; lo_module_0_stmt_20815; lo_module_0_stmt_20817; lo_module_0_stmt_20819; lo_module_0_stmt_20821; lo_module_0_stmt_20823; lo_module_0_stmt_20825; lo_module_0_stmt_20827;
 lo_module_0_stmt_20829; lo_module_0_stmt_20831; lo_module_0_stmt_20833; lo_module_0_stmt_20835; lo_module_0_stmt_20837; lo_module_0_stmt_26146; lo_module_0_stmt_26149; lo_module_0_stmt_30369;
 lo_module_0_stmt_32261; lo_module_0_stmt_32298; lo_module_0_stmt_32326; lo_module_0_stmt_32337; lo_module_0_stmt_32344; lo_module_0_stmt_32350; lo_module_0_stmt_32682; lo_module_0_stmt_37143;
 lo_module_0_stmt_37146; lo_module_0_stmt_37152; lo_module_0_stmt_37158; lo_module_0_stmt_74767; lo_module_0_stmt_74769; lo_module_0_stmt_55115; lo_module_0_stmt_63612; lo_module_0_stmt_63680;
 lo_module_0_stmt_63682; lo_module_0_stmt_54823; lo_module_0_stmt_74289].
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
 19980; 19981; 19982; 19983; 54425; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 59443; 19937; 19925; 19938; 19943; 19926; 19927; 19939;
 19944; 19774; 19775; 19940; 19945; 19928; 19941; 19946;
 19929; 19930; 19942; 19947; 19948; 21392; 54807; 74761;
 20740; 20741; 20738; 20739; 20742; 20735; 20736; 20733;
 20734; 20737; 20743; 20744; 20836; 20724; 20725; 20726;
 20727; 20728; 20729; 20730; 20731; 20732; 20809; 20811;
 20813; 20815; 20817; 20819; 20821; 20823; 20825; 20827;
 20829; 20831; 20833; 20835; 20837; 26146; 26149; 30369;
 32261; 32298; 32326; 32337; 32344; 32350; 32682; 37143;
 37146; 37152; 37158; 74767; 74769; 55115; 63612; 63680;
 63682; 54823; 74289; 19931; 19937; 19932; 19925; 19938;
 19943; 19933; 19926; 19927; 19939; 19944; 19934; 19774;
 19775; 19940; 19945; 19935; 19928; 19941; 19946; 19936;
 19929; 19930; 19942; 19947; 19948; 55794; 55795; 55796;
 57005; 57006; 57014; 58223; 58224; 58225; 59434; 59435;
 26483; 26484; 26486; 26487; 26489; 26490; 26492; 26493;
 26495; 26496; 26498; 26499; 55797; 54426; 54427; 54428;
 55798; 55799; 55796; 57007; 55801; 55802; 55803; 57008;
 57009; 57006; 57015; 57011; 57012; 57013; 57016; 57017;
 57014; 58226; 57019; 57020; 57021; 58227; 58228; 58225;
 59436; 58230; 58231; 58232; 59437; 59438; 59435; 59444;
 59440; 59441; 59442; 59445; 59446; 59443; 28758; 19691;
 20029; 20030; 20028; 20031; 19948; 21393; 20027; 20026;
 54424; 55800; 57010; 57018; 58229; 59439; 74775; 74772;
 74773; 74774; 74776; 74777; 55796; 74782; 74779; 74780;
 74781; 74783; 74784; 57006; 74789; 74786; 74787; 74788;
 74790; 74791; 57014; 74796; 74793; 74794; 74795; 74797;
 74798; 58225; 74803; 74800; 74801; 74802; 74804; 74805;
 59435; 74760; 74757; 74758; 74759; 74762; 74763; 74761;
 28758; 19693; 20257; 20258; 20256; 20259; 19948; 20838;
 74768; 74767; 74770; 74769; 20255; 20254; 74771; 74778;
 74785; 74792; 74799; 74755; 63622; 63619; 63620; 63621;
 63623; 63624; 55796; 63629; 63626; 63627; 63628; 63630;
 63631; 57006; 63636; 63633; 63634; 63635; 63637; 63638;
 57014; 63643; 63640; 63641; 63642; 63644; 63645; 58225;
 63650; 63647; 63648; 63649; 63651; 63652; 59435; 63611;
 63608; 63609; 63610; 63613; 63614; 63612; 28758; 19741;
 20036; 20037; 20035; 20038; 19948; 20838; 63681; 63680;
 63683; 63682; 20034; 20033; 63618; 63625; 63632; 63639;
 63646; 63606; 74299; 74296; 74297; 74298; 74300; 74301;
 55796; 74306; 74303; 74304; 74305; 74307; 74308; 57006;
 74313; 74310; 74311; 74312; 74314; 74315; 57014; 74320;
 74317; 74318; 74319; 74321; 74322; 58225; 74327; 74324;
 74325; 74326; 74328; 74329; 59435; 74288; 74285; 74286;
 74287; 74290; 74291; 74289; 28758; 19735; 20043; 20044;
 20042; 20045; 19948; 20041; 20040; 74295; 74302; 74309;
 74316; 74323; 74283].
Definition statements := type_slice ++ CSRPortTrapSourceCones.sepc_slice ++ CSRPortTrapSourceCones.scause_slice ++ CSRPortTrapSourceCones.mcause_slice ++ CSRPortTrapSourceCones.mcounteren_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortTrapSourceCones.sepc_widths ++ CSRPortTrapSourceCones.scause_widths ++ CSRPortTrapSourceCones.mcause_widths ++ CSRPortTrapSourceCones.mcounteren_widths.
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
End CSRPortTrapSourceCertificate.

Module CSRPortTrapSourceEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortTrapSourceCertificate.type_slice CSRPortTrapSourceCertificate.leaves CSRPortTrapSourceCertificate.required CSRPortTrapSourceCertificate.positions CSRPortTrapSourceCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortTrapSourceCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortTrapSourceCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortTrapSourceCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapSourceCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapSourceCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortTrapSourceCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortTrapSourceCertificate.leaves te CSRPortTrapSourceCertificate.initial ->
 CSRPortTrapSourceCones.widths te CSRPortTrapSourceCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortTrapSourceCertificate.type_slice CSRPortTrapSourceCertificate.leaves CSRPortTrapSourceCertificate.initial Nodes CSRPortTrapSourceCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortTrapSourceCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapSourceCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapSourceCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortTrapSourceCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortTrapSourceCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortTrapSourceCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortTrapSourceCones.widths te CSRPortTrapSourceCertificate.required /\
 CSRPortTrapSourceCones.equations choices phase te s CSRPortTrapSourceCones.sepc_slice /\
 CSRPortTrapSourceCones.equations choices phase te s CSRPortTrapSourceCones.scause_slice /\
 CSRPortTrapSourceCones.equations choices phase te s CSRPortTrapSourceCones.mcause_slice /\
 CSRPortTrapSourceCones.equations choices phase te s CSRPortTrapSourceCones.mcounteren_slice.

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
 have All st : List.In st CSRPortTrapSourceCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapSourceCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortTrapSourceCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortTrapSourceCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortTrapSourceCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortTrapSourceCertificate.initial Frame).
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
End CSRPortTrapSourceEvaluation.

Module CSRPortTrapMasks.
Import CSRPortTrapSourceCones CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.

Definition sepc_effects (s : Store.t) :=
 (Store.acc (45369%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (45375%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (45380%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (45386%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (45392%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (45396%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79193%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (19712%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321))) /\
 (Store.acc (22044%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321))) /\
 (Store.acc (24206%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321))) /\
 (Store.acc (26411%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321))) /\
 (Store.acc (28581%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321))) /\
 (Store.acc (31188%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 321))) /\
 (Store.acc (79194%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 321))) /\
 (Store.acc (78021%num) s) = (run_binop Bcat 25 39 (Store.acc (78026%num) s) (Store.acc (76034%num) s)).
Lemma sepc_masks choices phase te s :
 equations choices phase te s sepc_slice -> widths te sepc_widths ->
 sepc_effects s.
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
 destruct E as [E49026 E].
 destruct E as [E50229 E].
 destruct E as [E50228 E].
 destruct E as [E49025 E].
 destruct E as [E49024 E].
 destruct E as [E45369 E].
 destruct E as [_ E].
 destruct E as [E47821 E].
 destruct E as [E49023 E].
 destruct E as [E49022 E].
 destruct E as [E47820 E].
 destruct E as [E47819 E].
 destruct E as [E45375 E].
 destruct E as [_ E].
 destruct E as [E47816 E].
 destruct E as [E47818 E].
 destruct E as [E47817 E].
 destruct E as [E47815 E].
 destruct E as [E47814 E].
 destruct E as [E45380 E].
 destruct E as [_ E].
 destruct E as [E46610 E].
 destruct E as [E47813 E].
 destruct E as [E47812 E].
 destruct E as [E46609 E].
 destruct E as [E46608 E].
 destruct E as [E45386 E].
 destruct E as [_ E].
 destruct E as [E45405 E].
 destruct E as [E46607 E].
 destruct E as [E46606 E].
 destruct E as [E45404 E].
 destruct E as [E45403 E].
 destruct E as [E45392 E].
 destruct E as [_ E].
 destruct E as [E45399 E].
 destruct E as [E45402 E].
 destruct E as [E45401 E].
 destruct E as [E45398 E].
 destruct E as [E45397 E].
 destruct E as [E45396 E].
 destruct E as [E45400 E].
 destruct E as [E30773 E].
 destruct E as [E79186 E].
 destruct E as [E79185 E].
 destruct E as [E79183 E].
 destruct E as [E79184 E].
 destruct E as [E79181 E].
 destruct E as [_ E].
 destruct E as [E78009 E].
 destruct E as [E79182 E].
 destruct E as [E79187 E].
 destruct E as [E19712 E].
 destruct E as [E22044 E].
 destruct E as [E24206 E].
 destruct E as [E26411 E].
 destruct E as [E28581 E].
 destruct E as [E31188 E].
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
 destruct T as [T76559 T].
 destruct T as [T21041 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T45400 T].
 destruct T as [T78909 T].
 destruct T as [T78014 T].
 destruct T as [T76022 T].
 have H49026 := full choices phase te s (49026%num) E49026.
 have H50229 := full choices phase te s (50229%num) E50229.
 have H50228 := inverse choices phase te s (50228%num) (50229%num) _ E50228 H50229.
 have H49025 := retained choices phase te s (49025%num) (21041%num) (50228%num) E49025 T21041 H50228.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H49024 := applied choices phase te s (49024%num) (30765%num) (49026%num) E49024 T30765 W30765 H49026.
 have [_ V45369] := join choices phase te s (45369%num) (49025%num) (49024%num) _ _ E45369 H49025 H49024.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V45369.
 have H47821 := full choices phase te s (47821%num) E47821.
 have H49023 := full choices phase te s (49023%num) E49023.
 have H49022 := inverse choices phase te s (49022%num) (49023%num) _ E49022 H49023.
 have H47820 := retained choices phase te s (47820%num) (21041%num) (49022%num) E47820 T21041 H49022.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H47819 := applied choices phase te s (47819%num) (30761%num) (47821%num) E47819 T30761 W30761 H47821.
 have [_ V45375] := join choices phase te s (45375%num) (47820%num) (47819%num) _ _ E45375 H47820 H47819.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V45375.
 have H47816 := full choices phase te s (47816%num) E47816.
 have H47818 := full choices phase te s (47818%num) E47818.
 have H47817 := inverse choices phase te s (47817%num) (47818%num) _ E47817 H47818.
 have H47815 := retained choices phase te s (47815%num) (21041%num) (47817%num) E47815 T21041 H47817.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H47814 := applied choices phase te s (47814%num) (30757%num) (47816%num) E47814 T30757 W30757 H47816.
 have [_ V45380] := join choices phase te s (45380%num) (47815%num) (47814%num) _ _ E45380 H47815 H47814.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V45380.
 have H46610 := full choices phase te s (46610%num) E46610.
 have H47813 := full choices phase te s (47813%num) E47813.
 have H47812 := inverse choices phase te s (47812%num) (47813%num) _ E47812 H47813.
 have H46609 := retained choices phase te s (46609%num) (21041%num) (47812%num) E46609 T21041 H47812.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H46608 := applied choices phase te s (46608%num) (30753%num) (46610%num) E46608 T30753 W30753 H46610.
 have [_ V45386] := join choices phase te s (45386%num) (46609%num) (46608%num) _ _ E45386 H46609 H46608.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V45386.
 have H45405 := full choices phase te s (45405%num) E45405.
 have H46607 := full choices phase te s (46607%num) E46607.
 have H46606 := inverse choices phase te s (46606%num) (46607%num) _ E46606 H46607.
 have H45404 := retained choices phase te s (45404%num) (21041%num) (46606%num) E45404 T21041 H46606.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H45403 := applied choices phase te s (45403%num) (30749%num) (45405%num) E45403 T30749 W30749 H45405.
 have [_ V45392] := join choices phase te s (45392%num) (45404%num) (45403%num) _ _ E45392 H45404 H45403.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V45392.
 have H45399 := full choices phase te s (45399%num) E45399.
 have H45402 := full choices phase te s (45402%num) E45402.
 have H45401 := inverse choices phase te s (45401%num) (45402%num) _ E45401 H45402.
 have H45398 := retained choices phase te s (45398%num) (21041%num) (45401%num) E45398 T21041 H45401.
 have W45400 := node_size choices phase te s (45400%num) _ E45400 T45400.
 have H45397 := applied choices phase te s (45397%num) (45400%num) (45399%num) E45397 T45400 W45400 H45399.
 have [_ V45396] := join choices phase te s (45396%num) (45398%num) (45397%num) _ _ E45396 H45398 H45397.
 rewrite left_id /norm (dut_fit_at_width _ _ W45400) in V45396.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (45400%num) (@Eref VarOrder.T (30773%num)) E45400 Logic.eq_refl.
 change ((Store.acc (45400%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V45396.
 have H79186 := full choices phase te s (79198%num) E79186.
 have H79185 := inverse choices phase te s (79197%num) (79198%num) _ E79185 H79186.
 have H79183 := retained choices phase te s (79195%num) (76571%num) (79197%num) E79183 T76559 H79185.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79184 := applied choices phase te s (79196%num) (78921%num) (79198%num) E79184 T78909 W78909 H79186.
 have [_ V79181] := join choices phase te s (79193%num) (79196%num) (79195%num) _ _ E79181 H79184 H79183.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79181.
 have A79187 := CSRPortDecode.CSRPortDecode.right choices phase te s (79199%num) (78898%num) 12 9 (from_nat 9 321) (Bcomp Beq) E79187 T78886.
 have A19712 := CSRPortDecode.CSRPortDecode.right choices phase te s (19712%num) (19671%num) 12 12 (from_nat 12 321) (Bcomp Beq) E19712 T19671.
 have A22044 := CSRPortDecode.CSRPortDecode.right choices phase te s (22044%num) (19671%num) 12 12 (from_nat 12 321) (Bcomp Beq) E22044 T19671.
 have A24206 := CSRPortDecode.CSRPortDecode.right choices phase te s (24206%num) (19671%num) 12 12 (from_nat 12 321) (Bcomp Beq) E24206 T19671.
 have A26411 := CSRPortDecode.CSRPortDecode.right choices phase te s (26411%num) (19671%num) 12 12 (from_nat 12 321) (Bcomp Beq) E26411 T19671.
 have A28581 := CSRPortDecode.CSRPortDecode.right choices phase te s (28581%num) (19671%num) 12 12 (from_nat 12 321) (Bcomp Beq) E28581 T19671.
 have A31188 := CSRPortDecode.CSRPortDecode.right choices phase te s (31188%num) (19671%num) 12 12 (from_nat 12 321) (Bcomp Beq) E31188 T19671.
 have T79187 : TE.vtyp (79199%num) te = Fuint 1 := proj1 E79187.
 have Gate := gate choices phase te s (79194%num) (79019%num) (79199%num) E79182 T79007 T79187.
 rewrite A79187 in Gate.
 have X78009 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78021%num) (78026%num) (76034%num) 25 39 Bcat E78009 T78014 T76022.
 exact (conj V45369 (conj V45375 (conj V45380 (conj V45386 (conj V45392 (conj V45396 (conj V79181 (conj A19712 (conj A22044 (conj A24206 (conj A26411 (conj A28581 (conj A31188 (conj Gate X78009)))))))))))))).
Qed.

Definition scause_effects (s : Store.t) :=
 (Store.acc (31123%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (31129%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (31134%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (31140%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (31146%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (31179%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79012%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (19707%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322))) /\
 (Store.acc (22039%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322))) /\
 (Store.acc (24201%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322))) /\
 (Store.acc (26406%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322))) /\
 (Store.acc (28576%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322))) /\
 (Store.acc (31109%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 322))) /\
 (Store.acc (79013%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 322))) /\
 (Store.acc (78010%num) s) = (run_binop Bor 64 4 (Store.acc (78463%num) s) (Store.acc (78462%num) s)) /\
 (Store.acc (31116%num) s) = (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s))) /\
 (Store.acc (31117%num) s) = (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))).
Lemma scause_masks choices phase te s :
 equations choices phase te s scause_slice -> widths te scause_widths ->
 scause_effects s.
Proof.
 move=> E T.
 destruct E as [E31172 E].
 destruct E as [E31174 E].
 destruct E as [E31173 E].
 destruct E as [E31171 E].
 destruct E as [E31170 E].
 destruct E as [E31123 E].
 destruct E as [E30765 E].
 destruct E as [E31167 E].
 destruct E as [E31169 E].
 destruct E as [E31168 E].
 destruct E as [E31166 E].
 destruct E as [E31165 E].
 destruct E as [E31129 E].
 destruct E as [E30761 E].
 destruct E as [E31162 E].
 destruct E as [E31164 E].
 destruct E as [E31163 E].
 destruct E as [E31161 E].
 destruct E as [E31160 E].
 destruct E as [E31134 E].
 destruct E as [E30757 E].
 destruct E as [E31157 E].
 destruct E as [E31159 E].
 destruct E as [E31158 E].
 destruct E as [E31156 E].
 destruct E as [E31155 E].
 destruct E as [E31140 E].
 destruct E as [E30753 E].
 destruct E as [E31152 E].
 destruct E as [E31154 E].
 destruct E as [E31153 E].
 destruct E as [E31151 E].
 destruct E as [E31150 E].
 destruct E as [E31146 E].
 destruct E as [E30749 E].
 destruct E as [E31182 E].
 destruct E as [E31185 E].
 destruct E as [E31184 E].
 destruct E as [E31181 E].
 destruct E as [E31180 E].
 destruct E as [E31179 E].
 destruct E as [E31183 E].
 destruct E as [E30773 E].
 destruct E as [E79005 E].
 destruct E as [E79004 E].
 destruct E as [E79002 E].
 destruct E as [E79003 E].
 destruct E as [E79000 E].
 destruct E as [E78909 E].
 destruct E as [E77998 E].
 destruct E as [E31116 E].
 destruct E as [E31176 E].
 destruct E as [E31117 E].
 destruct E as [E31175 E].
 destruct E as [E79001 E].
 destruct E as [E79006 E].
 destruct E as [E19707 E].
 destruct E as [E22039 E].
 destruct E as [E24201 E].
 destruct E as [E26406 E].
 destruct E as [E28576 E].
 destruct E as [E31109 E].
 destruct T as [T76563 T].
 destruct T as [T21038 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T31183 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 destruct T as [T78451 T].
 destruct T as [T78450 T].
 destruct T as [T19341 T].
 destruct T as [T31176 T].
 destruct T as [T31175 T].
 have H31172 := full choices phase te s (31172%num) E31172.
 have H31174 := full choices phase te s (31174%num) E31174.
 have H31173 := inverse choices phase te s (31173%num) (31174%num) _ E31173 H31174.
 have H31171 := retained choices phase te s (31171%num) (21038%num) (31173%num) E31171 T21038 H31173.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H31170 := applied choices phase te s (31170%num) (30765%num) (31172%num) E31170 T30765 W30765 H31172.
 have [_ V31123] := join choices phase te s (31123%num) (31171%num) (31170%num) _ _ E31123 H31171 H31170.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V31123.
 have H31167 := full choices phase te s (31167%num) E31167.
 have H31169 := full choices phase te s (31169%num) E31169.
 have H31168 := inverse choices phase te s (31168%num) (31169%num) _ E31168 H31169.
 have H31166 := retained choices phase te s (31166%num) (21038%num) (31168%num) E31166 T21038 H31168.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H31165 := applied choices phase te s (31165%num) (30761%num) (31167%num) E31165 T30761 W30761 H31167.
 have [_ V31129] := join choices phase te s (31129%num) (31166%num) (31165%num) _ _ E31129 H31166 H31165.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V31129.
 have H31162 := full choices phase te s (31162%num) E31162.
 have H31164 := full choices phase te s (31164%num) E31164.
 have H31163 := inverse choices phase te s (31163%num) (31164%num) _ E31163 H31164.
 have H31161 := retained choices phase te s (31161%num) (21038%num) (31163%num) E31161 T21038 H31163.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H31160 := applied choices phase te s (31160%num) (30757%num) (31162%num) E31160 T30757 W30757 H31162.
 have [_ V31134] := join choices phase te s (31134%num) (31161%num) (31160%num) _ _ E31134 H31161 H31160.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V31134.
 have H31157 := full choices phase te s (31157%num) E31157.
 have H31159 := full choices phase te s (31159%num) E31159.
 have H31158 := inverse choices phase te s (31158%num) (31159%num) _ E31158 H31159.
 have H31156 := retained choices phase te s (31156%num) (21038%num) (31158%num) E31156 T21038 H31158.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H31155 := applied choices phase te s (31155%num) (30753%num) (31157%num) E31155 T30753 W30753 H31157.
 have [_ V31140] := join choices phase te s (31140%num) (31156%num) (31155%num) _ _ E31140 H31156 H31155.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V31140.
 have H31152 := full choices phase te s (31152%num) E31152.
 have H31154 := full choices phase te s (31154%num) E31154.
 have H31153 := inverse choices phase te s (31153%num) (31154%num) _ E31153 H31154.
 have H31151 := retained choices phase te s (31151%num) (21038%num) (31153%num) E31151 T21038 H31153.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H31150 := applied choices phase te s (31150%num) (30749%num) (31152%num) E31150 T30749 W30749 H31152.
 have [_ V31146] := join choices phase te s (31146%num) (31151%num) (31150%num) _ _ E31146 H31151 H31150.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V31146.
 have H31182 := full choices phase te s (31182%num) E31182.
 have H31185 := full choices phase te s (31185%num) E31185.
 have H31184 := inverse choices phase te s (31184%num) (31185%num) _ E31184 H31185.
 have H31181 := retained choices phase te s (31181%num) (21038%num) (31184%num) E31181 T21038 H31184.
 have W31183 := node_size choices phase te s (31183%num) _ E31183 T31183.
 have H31180 := applied choices phase te s (31180%num) (31183%num) (31182%num) E31180 T31183 W31183 H31182.
 have [_ V31179] := join choices phase te s (31179%num) (31181%num) (31180%num) _ _ E31179 H31181 H31180.
 rewrite left_id /norm (dut_fit_at_width _ _ W31183) in V31179.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (31183%num) (@Eref VarOrder.T (30773%num)) E31183 Logic.eq_refl.
 change ((Store.acc (31183%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V31179.
 have H79005 := full choices phase te s (79017%num) E79005.
 have H79004 := inverse choices phase te s (79016%num) (79017%num) _ E79004 H79005.
 have H79002 := retained choices phase te s (79014%num) (76575%num) (79016%num) E79002 T76563 H79004.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79003 := applied choices phase te s (79015%num) (78921%num) (79017%num) E79003 T78909 W78909 H79005.
 have [_ V79000] := join choices phase te s (79012%num) (79015%num) (79014%num) _ _ E79000 H79003 H79002.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79000.
 have A79006 := CSRPortDecode.CSRPortDecode.right choices phase te s (79018%num) (78898%num) 12 9 (from_nat 9 322) (Bcomp Beq) E79006 T78886.
 have A19707 := CSRPortDecode.CSRPortDecode.right choices phase te s (19707%num) (19671%num) 12 12 (from_nat 12 322) (Bcomp Beq) E19707 T19671.
 have A22039 := CSRPortDecode.CSRPortDecode.right choices phase te s (22039%num) (19671%num) 12 12 (from_nat 12 322) (Bcomp Beq) E22039 T19671.
 have A24201 := CSRPortDecode.CSRPortDecode.right choices phase te s (24201%num) (19671%num) 12 12 (from_nat 12 322) (Bcomp Beq) E24201 T19671.
 have A26406 := CSRPortDecode.CSRPortDecode.right choices phase te s (26406%num) (19671%num) 12 12 (from_nat 12 322) (Bcomp Beq) E26406 T19671.
 have A28576 := CSRPortDecode.CSRPortDecode.right choices phase te s (28576%num) (19671%num) 12 12 (from_nat 12 322) (Bcomp Beq) E28576 T19671.
 have A31109 := CSRPortDecode.CSRPortDecode.right choices phase te s (31109%num) (19671%num) 12 12 (from_nat 12 322) (Bcomp Beq) E31109 T19671.
 have T79006 : TE.vtyp (79018%num) te = Fuint 1 := proj1 E79006.
 have Gate := gate choices phase te s (79013%num) (79019%num) (79018%num) E79001 T79007 T79006.
 rewrite A79006 in Gate.
 have X77998 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78010%num) (78463%num) (78462%num) 64 4 Bor E77998 T78451 T78450.
 have X31176 := CSRPortDecode.CSRPortDecode.left choices phase te s (31176%num) (19341%num) 6 25 (zeros 25) Bcat E31176 T19341.
 have X31116 := CSRPortDecode.CSRPortDecode.left choices phase te s (31116%num) (31176%num) 31 1 (zeros 1) Bcat E31116 T31176.
 rewrite X31176 in X31116.
 have X31175 := CSRPortDecode.CSRPortDecode.left choices phase te s (31175%num) (19341%num) 6 57 (zeros 57) Bcat E31175 T19341.
 have X31117 := CSRPortDecode.CSRPortDecode.left choices phase te s (31117%num) (31175%num) 63 1 (zeros 1) Bcat E31117 T31175.
 rewrite X31175 in X31117.
 exact (conj V31123 (conj V31129 (conj V31134 (conj V31140 (conj V31146 (conj V31179 (conj V79000 (conj A19707 (conj A22039 (conj A24201 (conj A26406 (conj A28576 (conj A31109 (conj Gate (conj X77998 (conj X31116 X31117)))))))))))))))).
Qed.

Definition mcause_effects (s : Store.t) :=
 (Store.acc (41352%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (41358%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (41363%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (41369%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (41375%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (41406%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79186%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (20432%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834))) /\
 (Store.acc (22764%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834))) /\
 (Store.acc (24926%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834))) /\
 (Store.acc (27131%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834))) /\
 (Store.acc (29301%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834))) /\
 (Store.acc (41336%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 834))) /\
 (Store.acc (79187%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 834))) /\
 (Store.acc (78010%num) s) = (run_binop Bor 64 4 (Store.acc (78463%num) s) (Store.acc (78462%num) s)) /\
 (Store.acc (41343%num) s) = (run_binop Bcat 1 31 (literal 1 (zeros 1)) (run_binop Bcat 25 6 (literal 25 (zeros 25)) (Store.acc (19341%num) s))) /\
 (Store.acc (41344%num) s) = (run_binop Bcat 1 63 (literal 1 (zeros 1)) (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc (19341%num) s))).
Lemma mcause_masks choices phase te s :
 equations choices phase te s mcause_slice -> widths te mcause_widths ->
 mcause_effects s.
Proof.
 move=> E T.
 destruct E as [E41401 E].
 destruct E as [E41403 E].
 destruct E as [E41402 E].
 destruct E as [E41400 E].
 destruct E as [E41399 E].
 destruct E as [E41352 E].
 destruct E as [E30765 E].
 destruct E as [E41396 E].
 destruct E as [E41398 E].
 destruct E as [E41397 E].
 destruct E as [E41395 E].
 destruct E as [E41394 E].
 destruct E as [E41358 E].
 destruct E as [E30761 E].
 destruct E as [E41391 E].
 destruct E as [E41393 E].
 destruct E as [E41392 E].
 destruct E as [E41390 E].
 destruct E as [E41389 E].
 destruct E as [E41363 E].
 destruct E as [E30757 E].
 destruct E as [E41386 E].
 destruct E as [E41388 E].
 destruct E as [E41387 E].
 destruct E as [E41385 E].
 destruct E as [E41384 E].
 destruct E as [E41369 E].
 destruct E as [E30753 E].
 destruct E as [E41381 E].
 destruct E as [E41383 E].
 destruct E as [E41382 E].
 destruct E as [E41380 E].
 destruct E as [E41379 E].
 destruct E as [E41375 E].
 destruct E as [E30749 E].
 destruct E as [E41409 E].
 destruct E as [E41412 E].
 destruct E as [E41411 E].
 destruct E as [E41408 E].
 destruct E as [E41407 E].
 destruct E as [E41406 E].
 destruct E as [E41410 E].
 destruct E as [E30773 E].
 destruct E as [E79179 E].
 destruct E as [E79178 E].
 destruct E as [E79176 E].
 destruct E as [E79177 E].
 destruct E as [E79174 E].
 destruct E as [E78909 E].
 destruct E as [E77998 E].
 destruct E as [E41343 E].
 destruct E as [E41346 E].
 destruct E as [E41344 E].
 destruct E as [E41345 E].
 destruct E as [E79175 E].
 destruct E as [E79180 E].
 destruct E as [E20432 E].
 destruct E as [E22764 E].
 destruct E as [E24926 E].
 destruct E as [E27131 E].
 destruct E as [E29301 E].
 destruct E as [E41336 E].
 destruct T as [T76569 T].
 destruct T as [T21505 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T41410 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 destruct T as [T78451 T].
 destruct T as [T78450 T].
 destruct T as [T19341 T].
 destruct T as [T41346 T].
 destruct T as [T41345 T].
 have H41401 := full choices phase te s (41401%num) E41401.
 have H41403 := full choices phase te s (41403%num) E41403.
 have H41402 := inverse choices phase te s (41402%num) (41403%num) _ E41402 H41403.
 have H41400 := retained choices phase te s (41400%num) (21505%num) (41402%num) E41400 T21505 H41402.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H41399 := applied choices phase te s (41399%num) (30765%num) (41401%num) E41399 T30765 W30765 H41401.
 have [_ V41352] := join choices phase te s (41352%num) (41400%num) (41399%num) _ _ E41352 H41400 H41399.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V41352.
 have H41396 := full choices phase te s (41396%num) E41396.
 have H41398 := full choices phase te s (41398%num) E41398.
 have H41397 := inverse choices phase te s (41397%num) (41398%num) _ E41397 H41398.
 have H41395 := retained choices phase te s (41395%num) (21505%num) (41397%num) E41395 T21505 H41397.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H41394 := applied choices phase te s (41394%num) (30761%num) (41396%num) E41394 T30761 W30761 H41396.
 have [_ V41358] := join choices phase te s (41358%num) (41395%num) (41394%num) _ _ E41358 H41395 H41394.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V41358.
 have H41391 := full choices phase te s (41391%num) E41391.
 have H41393 := full choices phase te s (41393%num) E41393.
 have H41392 := inverse choices phase te s (41392%num) (41393%num) _ E41392 H41393.
 have H41390 := retained choices phase te s (41390%num) (21505%num) (41392%num) E41390 T21505 H41392.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H41389 := applied choices phase te s (41389%num) (30757%num) (41391%num) E41389 T30757 W30757 H41391.
 have [_ V41363] := join choices phase te s (41363%num) (41390%num) (41389%num) _ _ E41363 H41390 H41389.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V41363.
 have H41386 := full choices phase te s (41386%num) E41386.
 have H41388 := full choices phase te s (41388%num) E41388.
 have H41387 := inverse choices phase te s (41387%num) (41388%num) _ E41387 H41388.
 have H41385 := retained choices phase te s (41385%num) (21505%num) (41387%num) E41385 T21505 H41387.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H41384 := applied choices phase te s (41384%num) (30753%num) (41386%num) E41384 T30753 W30753 H41386.
 have [_ V41369] := join choices phase te s (41369%num) (41385%num) (41384%num) _ _ E41369 H41385 H41384.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V41369.
 have H41381 := full choices phase te s (41381%num) E41381.
 have H41383 := full choices phase te s (41383%num) E41383.
 have H41382 := inverse choices phase te s (41382%num) (41383%num) _ E41382 H41383.
 have H41380 := retained choices phase te s (41380%num) (21505%num) (41382%num) E41380 T21505 H41382.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H41379 := applied choices phase te s (41379%num) (30749%num) (41381%num) E41379 T30749 W30749 H41381.
 have [_ V41375] := join choices phase te s (41375%num) (41380%num) (41379%num) _ _ E41375 H41380 H41379.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V41375.
 have H41409 := full choices phase te s (41409%num) E41409.
 have H41412 := full choices phase te s (41412%num) E41412.
 have H41411 := inverse choices phase te s (41411%num) (41412%num) _ E41411 H41412.
 have H41408 := retained choices phase te s (41408%num) (21505%num) (41411%num) E41408 T21505 H41411.
 have W41410 := node_size choices phase te s (41410%num) _ E41410 T41410.
 have H41407 := applied choices phase te s (41407%num) (41410%num) (41409%num) E41407 T41410 W41410 H41409.
 have [_ V41406] := join choices phase te s (41406%num) (41408%num) (41407%num) _ _ E41406 H41408 H41407.
 rewrite left_id /norm (dut_fit_at_width _ _ W41410) in V41406.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (41410%num) (@Eref VarOrder.T (30773%num)) E41410 Logic.eq_refl.
 change ((Store.acc (41410%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V41406.
 have H79179 := full choices phase te s (79191%num) E79179.
 have H79178 := inverse choices phase te s (79190%num) (79191%num) _ E79178 H79179.
 have H79176 := retained choices phase te s (79188%num) (76581%num) (79190%num) E79176 T76569 H79178.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79177 := applied choices phase te s (79189%num) (78921%num) (79191%num) E79177 T78909 W78909 H79179.
 have [_ V79174] := join choices phase te s (79186%num) (79189%num) (79188%num) _ _ E79174 H79177 H79176.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79174.
 have A79180 := CSRPortDecode.CSRPortDecode.right choices phase te s (79192%num) (78898%num) 12 10 (from_nat 10 834) (Bcomp Beq) E79180 T78886.
 have A20432 := CSRPortDecode.CSRPortDecode.right choices phase te s (20432%num) (19671%num) 12 12 (from_nat 12 834) (Bcomp Beq) E20432 T19671.
 have A22764 := CSRPortDecode.CSRPortDecode.right choices phase te s (22764%num) (19671%num) 12 12 (from_nat 12 834) (Bcomp Beq) E22764 T19671.
 have A24926 := CSRPortDecode.CSRPortDecode.right choices phase te s (24926%num) (19671%num) 12 12 (from_nat 12 834) (Bcomp Beq) E24926 T19671.
 have A27131 := CSRPortDecode.CSRPortDecode.right choices phase te s (27131%num) (19671%num) 12 12 (from_nat 12 834) (Bcomp Beq) E27131 T19671.
 have A29301 := CSRPortDecode.CSRPortDecode.right choices phase te s (29301%num) (19671%num) 12 12 (from_nat 12 834) (Bcomp Beq) E29301 T19671.
 have A41336 := CSRPortDecode.CSRPortDecode.right choices phase te s (41336%num) (19671%num) 12 12 (from_nat 12 834) (Bcomp Beq) E41336 T19671.
 have T79180 : TE.vtyp (79192%num) te = Fuint 1 := proj1 E79180.
 have Gate := gate choices phase te s (79187%num) (79019%num) (79192%num) E79175 T79007 T79180.
 rewrite A79180 in Gate.
 have X77998 := CSRPortTrapLogic.CSRPortTrapLogic.binary choices phase te s (78010%num) (78463%num) (78462%num) 64 4 Bor E77998 T78451 T78450.
 have X41346 := CSRPortDecode.CSRPortDecode.left choices phase te s (41346%num) (19341%num) 6 25 (zeros 25) Bcat E41346 T19341.
 have X41343 := CSRPortDecode.CSRPortDecode.left choices phase te s (41343%num) (41346%num) 31 1 (zeros 1) Bcat E41343 T41346.
 rewrite X41346 in X41343.
 have X41345 := CSRPortDecode.CSRPortDecode.left choices phase te s (41345%num) (19341%num) 6 57 (zeros 57) Bcat E41345 T19341.
 have X41344 := CSRPortDecode.CSRPortDecode.left choices phase te s (41344%num) (41345%num) 63 1 (zeros 1) Bcat E41344 T41345.
 rewrite X41345 in X41344.
 exact (conj V41352 (conj V41358 (conj V41363 (conj V41369 (conj V41375 (conj V41406 (conj V79174 (conj A20432 (conj A22764 (conj A24926 (conj A27131 (conj A29301 (conj A41336 (conj Gate (conj X77998 (conj X41343 X41344)))))))))))))))).
Qed.

Definition mcounteren_effects (s : Store.t) :=
 (Store.acc (31564%num) s) = (Store.acc (30765%num) s) /\
 (Store.acc (31570%num) s) = (Store.acc (30761%num) s) /\
 (Store.acc (31575%num) s) = (Store.acc (30757%num) s) /\
 (Store.acc (31581%num) s) = (Store.acc (30753%num) s) /\
 (Store.acc (31587%num) s) = (Store.acc (30749%num) s) /\
 (Store.acc (31618%num) s) = (Store.acc (30773%num) s) /\
 (Store.acc (79179%num) s) = (Store.acc (78921%num) s) /\
 (Store.acc (19750%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774))) /\
 (Store.acc (22082%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774))) /\
 (Store.acc (24244%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774))) /\
 (Store.acc (26449%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774))) /\
 (Store.acc (28619%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774))) /\
 (Store.acc (31556%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 774))) /\
 (Store.acc (79180%num) s) = run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 774))).
Lemma mcounteren_masks choices phase te s :
 equations choices phase te s mcounteren_slice -> widths te mcounteren_widths ->
 mcounteren_effects s.
Proof.
 move=> E T.
 destruct E as [E31613 E].
 destruct E as [E31615 E].
 destruct E as [E31614 E].
 destruct E as [E31612 E].
 destruct E as [E31611 E].
 destruct E as [E31564 E].
 destruct E as [E30765 E].
 destruct E as [E31608 E].
 destruct E as [E31610 E].
 destruct E as [E31609 E].
 destruct E as [E31607 E].
 destruct E as [E31606 E].
 destruct E as [E31570 E].
 destruct E as [E30761 E].
 destruct E as [E31603 E].
 destruct E as [E31605 E].
 destruct E as [E31604 E].
 destruct E as [E31602 E].
 destruct E as [E31601 E].
 destruct E as [E31575 E].
 destruct E as [E30757 E].
 destruct E as [E31598 E].
 destruct E as [E31600 E].
 destruct E as [E31599 E].
 destruct E as [E31597 E].
 destruct E as [E31596 E].
 destruct E as [E31581 E].
 destruct E as [E30753 E].
 destruct E as [E31593 E].
 destruct E as [E31595 E].
 destruct E as [E31594 E].
 destruct E as [E31592 E].
 destruct E as [E31591 E].
 destruct E as [E31587 E].
 destruct E as [E30749 E].
 destruct E as [E31621 E].
 destruct E as [E31624 E].
 destruct E as [E31623 E].
 destruct E as [E31620 E].
 destruct E as [E31619 E].
 destruct E as [E31618 E].
 destruct E as [E31622 E].
 destruct E as [E30773 E].
 destruct E as [E79172 E].
 destruct E as [E79171 E].
 destruct E as [E79169 E].
 destruct E as [E79170 E].
 destruct E as [E79167 E].
 destruct E as [E78909 E].
 destruct E as [E79168 E].
 destruct E as [E79173 E].
 destruct E as [E19750 E].
 destruct E as [E22082 E].
 destruct E as [E24244 E].
 destruct E as [E26449 E].
 destruct E as [E28619 E].
 destruct E as [E31556 E].
 destruct T as [T76581 T].
 destruct T as [T21064 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T31622 T].
 destruct T as [T30773 T].
 destruct T as [T78909 T].
 have H31613 := full choices phase te s (31613%num) E31613.
 have H31615 := full choices phase te s (31615%num) E31615.
 have H31614 := inverse choices phase te s (31614%num) (31615%num) _ E31614 H31615.
 have H31612 := retained choices phase te s (31612%num) (21064%num) (31614%num) E31612 T21064 H31614.
 have W30765 := node_size choices phase te s (30765%num) _ E30765 T30765.
 have H31611 := applied choices phase te s (31611%num) (30765%num) (31613%num) E31611 T30765 W30765 H31613.
 have [_ V31564] := join choices phase te s (31564%num) (31612%num) (31611%num) _ _ E31564 H31612 H31611.
 rewrite left_id /norm (dut_fit_at_width _ _ W30765) in V31564.
 have H31608 := full choices phase te s (31608%num) E31608.
 have H31610 := full choices phase te s (31610%num) E31610.
 have H31609 := inverse choices phase te s (31609%num) (31610%num) _ E31609 H31610.
 have H31607 := retained choices phase te s (31607%num) (21064%num) (31609%num) E31607 T21064 H31609.
 have W30761 := node_size choices phase te s (30761%num) _ E30761 T30761.
 have H31606 := applied choices phase te s (31606%num) (30761%num) (31608%num) E31606 T30761 W30761 H31608.
 have [_ V31570] := join choices phase te s (31570%num) (31607%num) (31606%num) _ _ E31570 H31607 H31606.
 rewrite left_id /norm (dut_fit_at_width _ _ W30761) in V31570.
 have H31603 := full choices phase te s (31603%num) E31603.
 have H31605 := full choices phase te s (31605%num) E31605.
 have H31604 := inverse choices phase te s (31604%num) (31605%num) _ E31604 H31605.
 have H31602 := retained choices phase te s (31602%num) (21064%num) (31604%num) E31602 T21064 H31604.
 have W30757 := node_size choices phase te s (30757%num) _ E30757 T30757.
 have H31601 := applied choices phase te s (31601%num) (30757%num) (31603%num) E31601 T30757 W30757 H31603.
 have [_ V31575] := join choices phase te s (31575%num) (31602%num) (31601%num) _ _ E31575 H31602 H31601.
 rewrite left_id /norm (dut_fit_at_width _ _ W30757) in V31575.
 have H31598 := full choices phase te s (31598%num) E31598.
 have H31600 := full choices phase te s (31600%num) E31600.
 have H31599 := inverse choices phase te s (31599%num) (31600%num) _ E31599 H31600.
 have H31597 := retained choices phase te s (31597%num) (21064%num) (31599%num) E31597 T21064 H31599.
 have W30753 := node_size choices phase te s (30753%num) _ E30753 T30753.
 have H31596 := applied choices phase te s (31596%num) (30753%num) (31598%num) E31596 T30753 W30753 H31598.
 have [_ V31581] := join choices phase te s (31581%num) (31597%num) (31596%num) _ _ E31581 H31597 H31596.
 rewrite left_id /norm (dut_fit_at_width _ _ W30753) in V31581.
 have H31593 := full choices phase te s (31593%num) E31593.
 have H31595 := full choices phase te s (31595%num) E31595.
 have H31594 := inverse choices phase te s (31594%num) (31595%num) _ E31594 H31595.
 have H31592 := retained choices phase te s (31592%num) (21064%num) (31594%num) E31592 T21064 H31594.
 have W30749 := node_size choices phase te s (30749%num) _ E30749 T30749.
 have H31591 := applied choices phase te s (31591%num) (30749%num) (31593%num) E31591 T30749 W30749 H31593.
 have [_ V31587] := join choices phase te s (31587%num) (31592%num) (31591%num) _ _ E31587 H31592 H31591.
 rewrite left_id /norm (dut_fit_at_width _ _ W30749) in V31587.
 have H31621 := full choices phase te s (31621%num) E31621.
 have H31624 := full choices phase te s (31624%num) E31624.
 have H31623 := inverse choices phase te s (31623%num) (31624%num) _ E31623 H31624.
 have H31620 := retained choices phase te s (31620%num) (21064%num) (31623%num) E31620 T21064 H31623.
 have W31622 := node_size choices phase te s (31622%num) _ E31622 T31622.
 have H31619 := applied choices phase te s (31619%num) (31622%num) (31621%num) E31619 T31622 W31622 H31621.
 have [_ V31618] := join choices phase te s (31618%num) (31620%num) (31619%num) _ _ E31618 H31620 H31619.
 rewrite left_id /norm (dut_fit_at_width _ _ W31622) in V31618.
 have [_ Alias] := CSRZero.CSRZero.node choices phase [::] te s (31622%num) (@Eref VarOrder.T (30773%num)) E31622 Logic.eq_refl.
 change ((Store.acc (31622%num) s) = LoCircuit.LoCircuit.fit (TE.vtyp (30773%num) te) (Store.acc (30773%num) s)) in Alias.
 rewrite T30773 (dut_fit_at_width _ _ (node_size choices phase te s (30773%num) _ E30773 T30773)) in Alias.
 rewrite Alias in V31618.
 have H79172 := full choices phase te s (79184%num) E79172.
 have H79171 := inverse choices phase te s (79183%num) (79184%num) _ E79171 H79172.
 have H79169 := retained choices phase te s (79181%num) (76593%num) (79183%num) E79169 T76581 H79171.
 have W78909 := node_size choices phase te s (78921%num) _ E78909 T78909.
 have H79170 := applied choices phase te s (79182%num) (78921%num) (79184%num) E79170 T78909 W78909 H79172.
 have [_ V79167] := join choices phase te s (79179%num) (79182%num) (79181%num) _ _ E79167 H79170 H79169.
 rewrite right_id /norm (dut_fit_at_width _ _ W78909) in V79167.
 have A79173 := CSRPortDecode.CSRPortDecode.right choices phase te s (79185%num) (78898%num) 12 10 (from_nat 10 774) (Bcomp Beq) E79173 T78886.
 have A19750 := CSRPortDecode.CSRPortDecode.right choices phase te s (19750%num) (19671%num) 12 12 (from_nat 12 774) (Bcomp Beq) E19750 T19671.
 have A22082 := CSRPortDecode.CSRPortDecode.right choices phase te s (22082%num) (19671%num) 12 12 (from_nat 12 774) (Bcomp Beq) E22082 T19671.
 have A24244 := CSRPortDecode.CSRPortDecode.right choices phase te s (24244%num) (19671%num) 12 12 (from_nat 12 774) (Bcomp Beq) E24244 T19671.
 have A26449 := CSRPortDecode.CSRPortDecode.right choices phase te s (26449%num) (19671%num) 12 12 (from_nat 12 774) (Bcomp Beq) E26449 T19671.
 have A28619 := CSRPortDecode.CSRPortDecode.right choices phase te s (28619%num) (19671%num) 12 12 (from_nat 12 774) (Bcomp Beq) E28619 T19671.
 have A31556 := CSRPortDecode.CSRPortDecode.right choices phase te s (31556%num) (19671%num) 12 12 (from_nat 12 774) (Bcomp Beq) E31556 T19671.
 have T79173 : TE.vtyp (79185%num) te = Fuint 1 := proj1 E79173.
 have Gate := gate choices phase te s (79180%num) (79019%num) (79185%num) E79168 T79007 T79173.
 rewrite A79173 in Gate.
 exact (conj V31564 (conj V31570 (conj V31575 (conj V31581 (conj V31587 (conj V31618 (conj V79167 (conj A19750 (conj A22082 (conj A24244 (conj A26449 (conj A28619 (conj A31556 Gate))))))))))))).
Qed.

End CSRPortTrapMasks.

Module CSRPortTrapLocal.
Import CSRPortALU.CSRPortALU CSRPortTrapMasks.
Definition facts (s : Store.t) :=
 operands s /\ sepc_effects s /\ scause_effects s /\ mcause_effects s /\ mcounteren_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortTrapSourceCones.widths te (xs ++ ys) -> CSRPortTrapSourceCones.widths te xs /\ CSRPortTrapSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortTrapSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 [E1 [E2 E3]]]]] Common.
 have [Types Ws] := widths_cat te CSRPortTrapSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortTrapSourceCones.sepc_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortTrapSourceCones.scause_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortTrapSourceCones.mcause_widths _ Last.

 exact (conj Common
  (conj (sepc_masks choices phase te s E0 W0)
  (conj (scause_masks choices phase te s E1 W1)
  (conj (mcause_masks choices phase te s E2 W2)
        (mcounteren_masks choices phase te s E3 W3))))).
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
 have View := CSRPortTrapSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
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
End CSRPortTrapLocal.
