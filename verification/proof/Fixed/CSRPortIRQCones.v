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
Module CSRPortIRQWriteCones.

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
 lo_module_0_stmt_22486;
 lo_module_0_stmt_22813;
 lo_module_0_stmt_23459;
 lo_module_0_stmt_93848;
 lo_module_0_stmt_94475;
 lo_module_0_stmt_92997;
 lo_module_0_stmt_93318;
 lo_module_0_stmt_92661;
 lo_module_0_stmt_74996;
 lo_module_0_stmt_75003;
 lo_module_0_stmt_75010;
 lo_module_0_stmt_75017;
 lo_module_0_stmt_75024;
 lo_module_0_stmt_74986;
 lo_module_0_stmt_91293;
 lo_module_0_stmt_26150;
 lo_module_0_stmt_74987;
 lo_module_0_stmt_75025;
 lo_module_0_stmt_75026;
 lo_module_0_stmt_75027;
 lo_module_0_stmt_75028;
 lo_module_0_stmt_75029;
 lo_module_0_stmt_75030;
 lo_module_0_stmt_75031;
 lo_module_0_stmt_75032;
 lo_module_0_stmt_75033;
 lo_module_0_stmt_75034;
 lo_module_0_stmt_75035;
 lo_module_0_stmt_75036;
 lo_module_0_stmt_75037;
 lo_module_0_stmt_75038;
 lo_module_0_stmt_75039;
 lo_module_0_stmt_75040;
 lo_module_0_stmt_75041;
 lo_module_0_stmt_75042;
 lo_module_0_stmt_75043;
 lo_module_0_stmt_75044;
 lo_module_0_stmt_75045;
 lo_module_0_stmt_75046;
 lo_module_0_stmt_75047;
 lo_module_0_stmt_75048;
 lo_module_0_stmt_75049;
 lo_module_0_stmt_75050;
 lo_module_0_stmt_75051;
 lo_module_0_stmt_75052;
 lo_module_0_stmt_75053;
 lo_module_0_stmt_88793;
 lo_module_0_stmt_90744;
 lo_module_0_stmt_92015;
 lo_module_0_stmt_90124;
 lo_module_0_stmt_90125;
 lo_module_0_stmt_90126;
 lo_module_0_stmt_92350;
 lo_module_0_stmt_89391;
 lo_module_0_stmt_19989;
 lo_module_0_stmt_19990].
Definition satp_widths : seq (VarOrder.T * nat) := [::
 ((9672%num), 64);
 ((9072%num), 64);
 ((7706%num), 64);
 ((8620%num), 64);
 ((76126%num), 64);
 ((10487%num), 64);
 ((12156%num), 64);
 ((30913%num), 64);
 ((30919%num), 64);
 ((30924%num), 64);
 ((30930%num), 64);
 ((30936%num), 64);
 ((30967%num), 64);
 ((11070%num), 64);
 ((10162%num), 64);
 ((79234%num), 64)].
Definition misa_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22059;
 lo_module_0_stmt_22587;
 lo_module_0_stmt_23233;
 lo_module_0_stmt_93622;
 lo_module_0_stmt_94249;
 lo_module_0_stmt_92771;
 lo_module_0_stmt_93092;
 lo_module_0_stmt_92435;
 lo_module_0_stmt_63296;
 lo_module_0_stmt_63301;
 lo_module_0_stmt_63306;
 lo_module_0_stmt_63311;
 lo_module_0_stmt_63316;
 lo_module_0_stmt_63288;
 lo_module_0_stmt_91067;
 lo_module_0_stmt_32489;
 lo_module_0_stmt_63289;
 lo_module_0_stmt_63317;
 lo_module_0_stmt_63318;
 lo_module_0_stmt_63319;
 lo_module_0_stmt_63320;
 lo_module_0_stmt_63321;
 lo_module_0_stmt_63322;
 lo_module_0_stmt_63323;
 lo_module_0_stmt_63324;
 lo_module_0_stmt_63325;
 lo_module_0_stmt_63326;
 lo_module_0_stmt_63327;
 lo_module_0_stmt_63328;
 lo_module_0_stmt_63329;
 lo_module_0_stmt_63330;
 lo_module_0_stmt_63331;
 lo_module_0_stmt_63332;
 lo_module_0_stmt_63333;
 lo_module_0_stmt_63334;
 lo_module_0_stmt_63335;
 lo_module_0_stmt_63336;
 lo_module_0_stmt_63337;
 lo_module_0_stmt_63338;
 lo_module_0_stmt_63339;
 lo_module_0_stmt_63340;
 lo_module_0_stmt_63341;
 lo_module_0_stmt_63342;
 lo_module_0_stmt_63343;
 lo_module_0_stmt_63344;
 lo_module_0_stmt_63345;
 lo_module_0_stmt_88567;
 lo_module_0_stmt_90518;
 lo_module_0_stmt_91915;
 lo_module_0_stmt_88842;
 lo_module_0_stmt_88843;
 lo_module_0_stmt_88844;
 lo_module_0_stmt_88845;
 lo_module_0_stmt_88846;
 lo_module_0_stmt_88847;
 lo_module_0_stmt_88848;
 lo_module_0_stmt_88849;
 lo_module_0_stmt_88850;
 lo_module_0_stmt_88851;
 lo_module_0_stmt_88852;
 lo_module_0_stmt_88853;
 lo_module_0_stmt_88854;
 lo_module_0_stmt_88855;
 lo_module_0_stmt_89446;
 lo_module_0_stmt_89447;
 lo_module_0_stmt_89448;
 lo_module_0_stmt_92124;
 lo_module_0_stmt_89165;
 lo_module_0_stmt_20131;
 lo_module_0_stmt_20132;
 lo_module_0_stmt_19594;
 lo_module_0_stmt_19595;
 lo_module_0_stmt_19596;
 lo_module_0_stmt_19597;
 lo_module_0_stmt_19598;
 lo_module_0_stmt_19599;
 lo_module_0_stmt_19600;
 lo_module_0_stmt_19601;
 lo_module_0_stmt_19602;
 lo_module_0_stmt_19603;
 lo_module_0_stmt_19604;
 lo_module_0_stmt_19605;
 lo_module_0_stmt_19606;
 lo_module_0_stmt_19607].
Definition misa_widths : seq (VarOrder.T * nat) := [::
 ((9898%num), 64);
 ((9524%num), 64);
 ((8158%num), 64);
 ((8846%num), 64);
 ((76352%num), 64);
 ((10559%num), 64);
 ((12583%num), 64);
 ((41659%num), 64);
 ((41665%num), 64);
 ((41670%num), 64);
 ((41676%num), 64);
 ((41682%num), 64);
 ((41703%num), 64);
 ((11522%num), 64);
 ((10388%num), 64);
 ((79117%num), 64)].
Definition sie_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22062;
 lo_module_0_stmt_22590;
 lo_module_0_stmt_23236;
 lo_module_0_stmt_93625;
 lo_module_0_stmt_94252;
 lo_module_0_stmt_92774;
 lo_module_0_stmt_93095;
 lo_module_0_stmt_92438;
 lo_module_0_stmt_63363;
 lo_module_0_stmt_63370;
 lo_module_0_stmt_63375;
 lo_module_0_stmt_63382;
 lo_module_0_stmt_63387;
 lo_module_0_stmt_63394;
 lo_module_0_stmt_63399;
 lo_module_0_stmt_63406;
 lo_module_0_stmt_63411;
 lo_module_0_stmt_63418;
 lo_module_0_stmt_63424;
 lo_module_0_stmt_63355;
 lo_module_0_stmt_91070;
 lo_module_0_stmt_54820;
 lo_module_0_stmt_63356;
 lo_module_0_stmt_63425;
 lo_module_0_stmt_63426;
 lo_module_0_stmt_63427;
 lo_module_0_stmt_63428;
 lo_module_0_stmt_63429;
 lo_module_0_stmt_63430;
 lo_module_0_stmt_63431;
 lo_module_0_stmt_63432;
 lo_module_0_stmt_63433;
 lo_module_0_stmt_63434;
 lo_module_0_stmt_63435;
 lo_module_0_stmt_63436;
 lo_module_0_stmt_63437;
 lo_module_0_stmt_63438;
 lo_module_0_stmt_63439;
 lo_module_0_stmt_63440;
 lo_module_0_stmt_63441;
 lo_module_0_stmt_63442;
 lo_module_0_stmt_63443;
 lo_module_0_stmt_63444;
 lo_module_0_stmt_63445;
 lo_module_0_stmt_63446;
 lo_module_0_stmt_63447;
 lo_module_0_stmt_63448;
 lo_module_0_stmt_63449;
 lo_module_0_stmt_63450;
 lo_module_0_stmt_63451;
 lo_module_0_stmt_63452;
 lo_module_0_stmt_63453;
 lo_module_0_stmt_63454;
 lo_module_0_stmt_63455;
 lo_module_0_stmt_63456;
 lo_module_0_stmt_63457;
 lo_module_0_stmt_63458;
 lo_module_0_stmt_63459;
 lo_module_0_stmt_88570;
 lo_module_0_stmt_90521;
 lo_module_0_stmt_92003;
 lo_module_0_stmt_89455;
 lo_module_0_stmt_89456;
 lo_module_0_stmt_89457;
 lo_module_0_stmt_92127;
 lo_module_0_stmt_89168;
 lo_module_0_stmt_20103;
 lo_module_0_stmt_20052;
 lo_module_0_stmt_20053;
 lo_module_0_stmt_20104;
 lo_module_0_stmt_91955].
Definition sie_widths : seq (VarOrder.T * nat) := [::
 ((9895%num), 64);
 ((9518%num), 64);
 ((8152%num), 64);
 ((8843%num), 64);
 ((76349%num), 64);
 ((10496%num), 64);
 ((12580%num), 64);
 ((41558%num), 64);
 ((41559%num), 64);
 ((41566%num), 64);
 ((41567%num), 64);
 ((41573%num), 64);
 ((41574%num), 64);
 ((41581%num), 64);
 ((41582%num), 64);
 ((41589%num), 64);
 ((41590%num), 64);
 ((41595%num), 64);
 ((41642%num), 64);
 ((11516%num), 64);
 ((10385%num), 64);
 ((79146%num), 64);
 ((79173%num), 64)].
Definition sip_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22072;
 lo_module_0_stmt_22598;
 lo_module_0_stmt_23244;
 lo_module_0_stmt_93633;
 lo_module_0_stmt_94260;
 lo_module_0_stmt_92782;
 lo_module_0_stmt_93103;
 lo_module_0_stmt_92446;
 lo_module_0_stmt_63707;
 lo_module_0_stmt_63714;
 lo_module_0_stmt_63719;
 lo_module_0_stmt_63726;
 lo_module_0_stmt_63731;
 lo_module_0_stmt_63738;
 lo_module_0_stmt_63743;
 lo_module_0_stmt_63750;
 lo_module_0_stmt_63755;
 lo_module_0_stmt_63762;
 lo_module_0_stmt_63768;
 lo_module_0_stmt_63699;
 lo_module_0_stmt_91078;
 lo_module_0_stmt_54803;
 lo_module_0_stmt_63700;
 lo_module_0_stmt_63769;
 lo_module_0_stmt_63770;
 lo_module_0_stmt_63771;
 lo_module_0_stmt_63772;
 lo_module_0_stmt_63773;
 lo_module_0_stmt_63774;
 lo_module_0_stmt_63775;
 lo_module_0_stmt_63776;
 lo_module_0_stmt_63777;
 lo_module_0_stmt_63778;
 lo_module_0_stmt_63779;
 lo_module_0_stmt_63780;
 lo_module_0_stmt_63781;
 lo_module_0_stmt_63782;
 lo_module_0_stmt_63783;
 lo_module_0_stmt_63784;
 lo_module_0_stmt_63785;
 lo_module_0_stmt_63786;
 lo_module_0_stmt_63787;
 lo_module_0_stmt_63788;
 lo_module_0_stmt_63789;
 lo_module_0_stmt_63790;
 lo_module_0_stmt_63791;
 lo_module_0_stmt_63792;
 lo_module_0_stmt_63793;
 lo_module_0_stmt_63794;
 lo_module_0_stmt_63795;
 lo_module_0_stmt_63796;
 lo_module_0_stmt_63797;
 lo_module_0_stmt_63798;
 lo_module_0_stmt_63799;
 lo_module_0_stmt_63800;
 lo_module_0_stmt_63801;
 lo_module_0_stmt_63802;
 lo_module_0_stmt_63803;
 lo_module_0_stmt_88578;
 lo_module_0_stmt_90529;
 lo_module_0_stmt_92007;
 lo_module_0_stmt_89479;
 lo_module_0_stmt_89480;
 lo_module_0_stmt_89481;
 lo_module_0_stmt_92135;
 lo_module_0_stmt_89176;
 lo_module_0_stmt_20359;
 lo_module_0_stmt_20352;
 lo_module_0_stmt_20353;
 lo_module_0_stmt_20360;
 lo_module_0_stmt_91951;
 lo_module_0_stmt_19537;
 lo_module_0_stmt_19538;
 lo_module_0_stmt_19539;
 lo_module_0_stmt_19540;
 lo_module_0_stmt_19541;
 lo_module_0_stmt_19532;
 lo_module_0_stmt_19533;
 lo_module_0_stmt_19534;
 lo_module_0_stmt_19535;
 lo_module_0_stmt_19536;
 lo_module_0_stmt_19542;
 lo_module_0_stmt_19526;
 lo_module_0_stmt_19527;
 lo_module_0_stmt_19528;
 lo_module_0_stmt_19529;
 lo_module_0_stmt_19530;
 lo_module_0_stmt_19521;
 lo_module_0_stmt_19522;
 lo_module_0_stmt_19523;
 lo_module_0_stmt_19524;
 lo_module_0_stmt_19525;
 lo_module_0_stmt_19531;
 lo_module_0_stmt_19543].
Definition sip_widths : seq (VarOrder.T * nat) := [::
 ((9887%num), 64);
 ((9502%num), 64);
 ((8136%num), 64);
 ((8835%num), 64);
 ((76341%num), 64);
 ((10493%num), 64);
 ((12570%num), 64);
 ((41243%num), 64);
 ((41244%num), 64);
 ((41251%num), 64);
 ((41252%num), 64);
 ((41258%num), 64);
 ((41259%num), 64);
 ((41266%num), 64);
 ((41267%num), 64);
 ((41274%num), 64);
 ((41275%num), 64);
 ((41280%num), 64);
 ((41327%num), 64);
 ((11500%num), 64);
 ((10377%num), 64);
 ((78916%num), 64);
 ((78924%num), 64)].
End CSRPortIRQWriteCones.

Module CSRPortIRQWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (7706%num); (8136%num); (8152%num); (8158%num); (8620%num); (8835%num); (8843%num); (8846%num);
 (9072%num); (9502%num); (9518%num); (9524%num); (9672%num); (9887%num); (9895%num); (9898%num);
 (10162%num); (10377%num); (10385%num); (10388%num); (10487%num); (10493%num); (10496%num); (10559%num);
 (11069%num); (11070%num); (11499%num); (11500%num); (11515%num); (11516%num); (11521%num); (11522%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (12156%num); (12570%num); (12580%num); (12583%num); (76039%num); (76126%num); (76341%num); (76349%num);
 (76352%num); (76549%num); (76551%num); (76553%num); (76555%num); (76557%num); (76559%num); (76561%num);
 (76563%num); (76565%num); (76566%num); (76567%num); (76569%num); (76571%num); (76573%num); (76575%num);
 (76577%num); (76579%num); (76581%num); (76583%num); (76585%num); (76586%num); (76587%num); (76588%num);
 (76589%num); (76591%num); (76593%num); (76595%num); (76597%num); (76599%num); (76601%num); (76603%num);
 (76605%num); (76607%num); (76609%num); (76610%num); (76652%num); (76654%num); (76656%num)].
Definition regs : seq VarOrder.T := [::
 (76565%num); (76566%num); (76609%num); (76610%num); (76585%num); (76586%num); (76587%num); (76588%num);
 (11069%num); (11521%num); (11515%num); (11499%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_26150; lo_module_0_stmt_74991; lo_module_0_stmt_74992; lo_module_0_stmt_74993; lo_module_0_stmt_55793; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326;
 lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342;
 lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382;
 lo_module_0_stmt_28387; lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420;
 lo_module_0_stmt_28426; lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484;
 lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524; lo_module_0_stmt_28529;
 lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28544;
 lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578;
 lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606;
 lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619;
 lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632;
 lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641;
 lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649;
 lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657;
 lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665;
 lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673;
 lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681;
 lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689;
 lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697;
 lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705;
 lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713;
 lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721;
 lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796;
 lo_module_0_stmt_74994; lo_module_0_stmt_74995; lo_module_0_stmt_74996; lo_module_0_stmt_74998; lo_module_0_stmt_74999; lo_module_0_stmt_75000; lo_module_0_stmt_57004; lo_module_0_stmt_57005;
 lo_module_0_stmt_57006; lo_module_0_stmt_75001; lo_module_0_stmt_75002; lo_module_0_stmt_75003; lo_module_0_stmt_75005; lo_module_0_stmt_75006; lo_module_0_stmt_75007; lo_module_0_stmt_57014;
 lo_module_0_stmt_75008; lo_module_0_stmt_75009; lo_module_0_stmt_75010; lo_module_0_stmt_75012; lo_module_0_stmt_75013; lo_module_0_stmt_75014; lo_module_0_stmt_58222; lo_module_0_stmt_26415;
 lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423;
 lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431;
 lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439;
 lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_26446; lo_module_0_stmt_28727;
 lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735;
 lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743;
 lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751;
 lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757; lo_module_0_stmt_28758; lo_module_0_stmt_58223;
 lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_75015; lo_module_0_stmt_75016; lo_module_0_stmt_75017; lo_module_0_stmt_75019; lo_module_0_stmt_75020; lo_module_0_stmt_75021;
 lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_75022; lo_module_0_stmt_75023; lo_module_0_stmt_75024; lo_module_0_stmt_74980; lo_module_0_stmt_74981;
 lo_module_0_stmt_74982; lo_module_0_stmt_74984; lo_module_0_stmt_74983; lo_module_0_stmt_74985; lo_module_0_stmt_74986; lo_module_0_stmt_19937; lo_module_0_stmt_19723; lo_module_0_stmt_19777;
 lo_module_0_stmt_19778; lo_module_0_stmt_19721; lo_module_0_stmt_19780; lo_module_0_stmt_19781; lo_module_0_stmt_19782; lo_module_0_stmt_19768; lo_module_0_stmt_19784; lo_module_0_stmt_19785;
 lo_module_0_stmt_19786; lo_module_0_stmt_19762; lo_module_0_stmt_19788; lo_module_0_stmt_19789; lo_module_0_stmt_19790; lo_module_0_stmt_19690; lo_module_0_stmt_19792; lo_module_0_stmt_19793;
 lo_module_0_stmt_19794; lo_module_0_stmt_19729; lo_module_0_stmt_19796; lo_module_0_stmt_19797; lo_module_0_stmt_19798; lo_module_0_stmt_19686; lo_module_0_stmt_19800; lo_module_0_stmt_19801;
 lo_module_0_stmt_19802; lo_module_0_stmt_19692; lo_module_0_stmt_19804; lo_module_0_stmt_19805; lo_module_0_stmt_19806; lo_module_0_stmt_19742; lo_module_0_stmt_19808; lo_module_0_stmt_19809;
 lo_module_0_stmt_19810; lo_module_0_stmt_19736; lo_module_0_stmt_19812; lo_module_0_stmt_19813; lo_module_0_stmt_19814; lo_module_0_stmt_19722; lo_module_0_stmt_19816; lo_module_0_stmt_19817;
 lo_module_0_stmt_19818; lo_module_0_stmt_19820; lo_module_0_stmt_19821; lo_module_0_stmt_19822; lo_module_0_stmt_19593; lo_module_0_stmt_19713; lo_module_0_stmt_19592; lo_module_0_stmt_19714;
 lo_module_0_stmt_19715; lo_module_0_stmt_19591; lo_module_0_stmt_19716; lo_module_0_stmt_19717; lo_module_0_stmt_19590; lo_module_0_stmt_19708; lo_module_0_stmt_19589; lo_module_0_stmt_19709;
 lo_module_0_stmt_19710; lo_module_0_stmt_19588; lo_module_0_stmt_19711; lo_module_0_stmt_19712; lo_module_0_stmt_19718; lo_module_0_stmt_19587; lo_module_0_stmt_19702; lo_module_0_stmt_19586;
 lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19585; lo_module_0_stmt_19705; lo_module_0_stmt_19706; lo_module_0_stmt_19584; lo_module_0_stmt_19697; lo_module_0_stmt_19583;
 lo_module_0_stmt_19698; lo_module_0_stmt_19699; lo_module_0_stmt_19582; lo_module_0_stmt_19700; lo_module_0_stmt_19701; lo_module_0_stmt_19707; lo_module_0_stmt_19719; lo_module_0_stmt_19824;
 lo_module_0_stmt_19825; lo_module_0_stmt_19826; lo_module_0_stmt_19650; lo_module_0_stmt_19828; lo_module_0_stmt_19829; lo_module_0_stmt_19830; lo_module_0_stmt_19734; lo_module_0_stmt_19832;
 lo_module_0_stmt_19833; lo_module_0_stmt_19834; lo_module_0_stmt_19732; lo_module_0_stmt_19836; lo_module_0_stmt_19837; lo_module_0_stmt_19838; lo_module_0_stmt_19673; lo_module_0_stmt_19840;
 lo_module_0_stmt_19841; lo_module_0_stmt_19842; lo_module_0_stmt_19772; lo_module_0_stmt_19844; lo_module_0_stmt_19845; lo_module_0_stmt_19846; lo_module_0_stmt_19696; lo_module_0_stmt_19848;
 lo_module_0_stmt_19849; lo_module_0_stmt_19850; lo_module_0_stmt_19728; lo_module_0_stmt_19852; lo_module_0_stmt_19853; lo_module_0_stmt_19854; lo_module_0_stmt_19726; lo_module_0_stmt_19856;
 lo_module_0_stmt_19857; lo_module_0_stmt_19858; lo_module_0_stmt_19671; lo_module_0_stmt_19860; lo_module_0_stmt_19861; lo_module_0_stmt_19862; lo_module_0_stmt_19766; lo_module_0_stmt_19864;
 lo_module_0_stmt_19865; lo_module_0_stmt_19866; lo_module_0_stmt_19752; lo_module_0_stmt_19753; lo_module_0_stmt_19750; lo_module_0_stmt_19751; lo_module_0_stmt_19754; lo_module_0_stmt_19747;
 lo_module_0_stmt_19748; lo_module_0_stmt_19745; lo_module_0_stmt_19746; lo_module_0_stmt_19749; lo_module_0_stmt_19755; lo_module_0_stmt_19756; lo_module_0_stmt_19868; lo_module_0_stmt_19869;
 lo_module_0_stmt_19870; lo_module_0_stmt_19675; lo_module_0_stmt_19872; lo_module_0_stmt_19873; lo_module_0_stmt_19874; lo_module_0_stmt_19764; lo_module_0_stmt_19876; lo_module_0_stmt_19877;
 lo_module_0_stmt_19878; lo_module_0_stmt_19730; lo_module_0_stmt_19880; lo_module_0_stmt_19881; lo_module_0_stmt_19882; lo_module_0_stmt_19770; lo_module_0_stmt_19884; lo_module_0_stmt_19885;
 lo_module_0_stmt_19886; lo_module_0_stmt_19724; lo_module_0_stmt_19888; lo_module_0_stmt_19889; lo_module_0_stmt_19890; lo_module_0_stmt_19760; lo_module_0_stmt_19892; lo_module_0_stmt_19893;
 lo_module_0_stmt_19894; lo_module_0_stmt_19738; lo_module_0_stmt_19896; lo_module_0_stmt_19897; lo_module_0_stmt_19898; lo_module_0_stmt_19725; lo_module_0_stmt_19900; lo_module_0_stmt_19901;
 lo_module_0_stmt_19902; lo_module_0_stmt_19740; lo_module_0_stmt_19904; lo_module_0_stmt_19905; lo_module_0_stmt_19906; lo_module_0_stmt_19744; lo_module_0_stmt_19908; lo_module_0_stmt_19909;
 lo_module_0_stmt_19910; lo_module_0_stmt_19688; lo_module_0_stmt_19912; lo_module_0_stmt_19913; lo_module_0_stmt_19914; lo_module_0_stmt_19758; lo_module_0_stmt_19916; lo_module_0_stmt_19917;
 lo_module_0_stmt_19918; lo_module_0_stmt_19694; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19922; lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19925;
 lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939; lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775;
 lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946; lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942;
 lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19720; lo_module_0_stmt_19986; lo_module_0_stmt_19987; lo_module_0_stmt_19988; lo_module_0_stmt_19989; lo_module_0_stmt_32489;
 lo_module_0_stmt_63293; lo_module_0_stmt_63294; lo_module_0_stmt_63295; lo_module_0_stmt_63296; lo_module_0_stmt_63298; lo_module_0_stmt_63299; lo_module_0_stmt_63300; lo_module_0_stmt_63301;
 lo_module_0_stmt_63303; lo_module_0_stmt_63304; lo_module_0_stmt_63305; lo_module_0_stmt_63306; lo_module_0_stmt_63308; lo_module_0_stmt_63309; lo_module_0_stmt_63310; lo_module_0_stmt_63311;
 lo_module_0_stmt_63313; lo_module_0_stmt_63314; lo_module_0_stmt_63315; lo_module_0_stmt_63316; lo_module_0_stmt_63284; lo_module_0_stmt_63285; lo_module_0_stmt_63286; lo_module_0_stmt_63287;
 lo_module_0_stmt_63288; lo_module_0_stmt_19727; lo_module_0_stmt_20128; lo_module_0_stmt_20129; lo_module_0_stmt_20130; lo_module_0_stmt_20131; lo_module_0_stmt_54820; lo_module_0_stmt_63360;
 lo_module_0_stmt_63361; lo_module_0_stmt_63362; lo_module_0_stmt_63363; lo_module_0_stmt_63365; lo_module_0_stmt_63366; lo_module_0_stmt_63367; lo_module_0_stmt_63368; lo_module_0_stmt_63369;
 lo_module_0_stmt_63370; lo_module_0_stmt_63372; lo_module_0_stmt_63373; lo_module_0_stmt_63374; lo_module_0_stmt_63375; lo_module_0_stmt_63377; lo_module_0_stmt_63378; lo_module_0_stmt_63379;
 lo_module_0_stmt_63380; lo_module_0_stmt_63381; lo_module_0_stmt_63382; lo_module_0_stmt_63384; lo_module_0_stmt_63385; lo_module_0_stmt_63386; lo_module_0_stmt_63387; lo_module_0_stmt_63389;
 lo_module_0_stmt_63390; lo_module_0_stmt_63391; lo_module_0_stmt_63392; lo_module_0_stmt_63393; lo_module_0_stmt_63394; lo_module_0_stmt_63396; lo_module_0_stmt_63397; lo_module_0_stmt_63398;
 lo_module_0_stmt_63399; lo_module_0_stmt_63401; lo_module_0_stmt_63402; lo_module_0_stmt_63403; lo_module_0_stmt_63404; lo_module_0_stmt_63405; lo_module_0_stmt_63406; lo_module_0_stmt_63408;
 lo_module_0_stmt_63409; lo_module_0_stmt_63410; lo_module_0_stmt_63411; lo_module_0_stmt_63413; lo_module_0_stmt_63414; lo_module_0_stmt_63415; lo_module_0_stmt_63416; lo_module_0_stmt_63417;
 lo_module_0_stmt_63418; lo_module_0_stmt_63420; lo_module_0_stmt_63421; lo_module_0_stmt_63422; lo_module_0_stmt_63423; lo_module_0_stmt_63424; lo_module_0_stmt_63349; lo_module_0_stmt_63350;
 lo_module_0_stmt_63351; lo_module_0_stmt_63353; lo_module_0_stmt_63352; lo_module_0_stmt_63354; lo_module_0_stmt_63355; lo_module_0_stmt_19731; lo_module_0_stmt_20100; lo_module_0_stmt_20101;
 lo_module_0_stmt_20102; lo_module_0_stmt_20103; lo_module_0_stmt_20049; lo_module_0_stmt_20050; lo_module_0_stmt_20051; lo_module_0_stmt_20052; lo_module_0_stmt_54803; lo_module_0_stmt_63704;
 lo_module_0_stmt_63705; lo_module_0_stmt_63706; lo_module_0_stmt_63707; lo_module_0_stmt_63709; lo_module_0_stmt_63710; lo_module_0_stmt_63711; lo_module_0_stmt_63712; lo_module_0_stmt_63713;
 lo_module_0_stmt_63714; lo_module_0_stmt_63716; lo_module_0_stmt_63717; lo_module_0_stmt_63718; lo_module_0_stmt_63719; lo_module_0_stmt_63721; lo_module_0_stmt_63722; lo_module_0_stmt_63723;
 lo_module_0_stmt_63724; lo_module_0_stmt_63725; lo_module_0_stmt_63726; lo_module_0_stmt_63728; lo_module_0_stmt_63729; lo_module_0_stmt_63730; lo_module_0_stmt_63731; lo_module_0_stmt_63733;
 lo_module_0_stmt_63734; lo_module_0_stmt_63735; lo_module_0_stmt_63736; lo_module_0_stmt_63737; lo_module_0_stmt_63738; lo_module_0_stmt_63740; lo_module_0_stmt_63741; lo_module_0_stmt_63742;
 lo_module_0_stmt_63743; lo_module_0_stmt_63745; lo_module_0_stmt_63746; lo_module_0_stmt_63747; lo_module_0_stmt_63748; lo_module_0_stmt_63749; lo_module_0_stmt_63750; lo_module_0_stmt_63752;
 lo_module_0_stmt_63753; lo_module_0_stmt_63754; lo_module_0_stmt_63755; lo_module_0_stmt_63757; lo_module_0_stmt_63758; lo_module_0_stmt_63759; lo_module_0_stmt_63760; lo_module_0_stmt_63761;
 lo_module_0_stmt_63762; lo_module_0_stmt_63764; lo_module_0_stmt_63765; lo_module_0_stmt_63766; lo_module_0_stmt_63767; lo_module_0_stmt_63768; lo_module_0_stmt_63693; lo_module_0_stmt_63694;
 lo_module_0_stmt_63695; lo_module_0_stmt_63697; lo_module_0_stmt_63696; lo_module_0_stmt_63698; lo_module_0_stmt_63699; lo_module_0_stmt_20356; lo_module_0_stmt_20357; lo_module_0_stmt_20358;
 lo_module_0_stmt_20359; lo_module_0_stmt_20349; lo_module_0_stmt_20350; lo_module_0_stmt_20351; lo_module_0_stmt_20352].
Definition positions : seq nat := [::
 26150; 74991; 74992; 74993; 55793; 28322; 28324; 28326;
 28328; 28330; 28332; 28334; 28336; 28338; 28340; 28342;
 28347; 28352; 28357; 28362; 28367; 28372; 28377; 28382;
 28387; 28392; 28397; 28402; 28407; 28411; 28415; 28420;
 28426; 28434; 28442; 28446; 28457; 28466; 28480; 28484;
 28492; 28500; 28504; 28509; 28514; 28519; 28524; 28529;
 28531; 28533; 28535; 28537; 28538; 28540; 28542; 28544;
 28546; 28548; 28553; 28558; 28563; 28568; 28573; 28578;
 28583; 28588; 28593; 28598; 28600; 28602; 28604; 28606;
 28608; 28610; 28612; 28614; 28616; 28617; 28618; 28619;
 28621; 28623; 28625; 28627; 28629; 28630; 28631; 28632;
 28633; 28634; 28635; 28637; 28638; 28639; 28640; 28641;
 28642; 28643; 28644; 28645; 28646; 28647; 28648; 28649;
 28650; 28651; 28652; 28653; 28654; 28655; 28656; 28657;
 28658; 28659; 28660; 28661; 28662; 28663; 28664; 28665;
 28666; 28667; 28668; 28669; 28670; 28671; 28672; 28673;
 28674; 28675; 28676; 28677; 28678; 28679; 28680; 28681;
 28682; 28683; 28684; 28685; 28686; 28687; 28688; 28689;
 28690; 28691; 28692; 28693; 28694; 28695; 28696; 28697;
 28698; 28699; 28700; 28701; 28702; 28703; 28704; 28705;
 28706; 28707; 28708; 28709; 28710; 28711; 28712; 28713;
 28714; 28715; 28716; 28717; 28718; 28719; 28720; 28721;
 28722; 28723; 28724; 28725; 28726; 55794; 55795; 55796;
 74994; 74995; 74996; 74998; 74999; 75000; 57004; 57005;
 57006; 75001; 75002; 75003; 75005; 75006; 75007; 57014;
 75008; 75009; 75010; 75012; 75013; 75014; 58222; 26415;
 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423;
 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431;
 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439;
 26440; 26441; 26442; 26443; 26444; 26445; 26446; 28727;
 28728; 28729; 28730; 28731; 28732; 28733; 28734; 28735;
 28736; 28737; 28738; 28739; 28740; 28741; 28742; 28743;
 28744; 28745; 28746; 28747; 28748; 28749; 28750; 28751;
 28752; 28753; 28754; 28755; 28756; 28757; 28758; 58223;
 58224; 58225; 75015; 75016; 75017; 75019; 75020; 75021;
 59433; 59434; 59435; 75022; 75023; 75024; 74980; 74981;
 74982; 74984; 74983; 74985; 74986; 19937; 19723; 19777;
 19778; 19721; 19780; 19781; 19782; 19768; 19784; 19785;
 19786; 19762; 19788; 19789; 19790; 19690; 19792; 19793;
 19794; 19729; 19796; 19797; 19798; 19686; 19800; 19801;
 19802; 19692; 19804; 19805; 19806; 19742; 19808; 19809;
 19810; 19736; 19812; 19813; 19814; 19722; 19816; 19817;
 19818; 19820; 19821; 19822; 19593; 19713; 19592; 19714;
 19715; 19591; 19716; 19717; 19590; 19708; 19589; 19709;
 19710; 19588; 19711; 19712; 19718; 19587; 19702; 19586;
 19703; 19704; 19585; 19705; 19706; 19584; 19697; 19583;
 19698; 19699; 19582; 19700; 19701; 19707; 19719; 19824;
 19825; 19826; 19650; 19828; 19829; 19830; 19734; 19832;
 19833; 19834; 19732; 19836; 19837; 19838; 19673; 19840;
 19841; 19842; 19772; 19844; 19845; 19846; 19696; 19848;
 19849; 19850; 19728; 19852; 19853; 19854; 19726; 19856;
 19857; 19858; 19671; 19860; 19861; 19862; 19766; 19864;
 19865; 19866; 19752; 19753; 19750; 19751; 19754; 19747;
 19748; 19745; 19746; 19749; 19755; 19756; 19868; 19869;
 19870; 19675; 19872; 19873; 19874; 19764; 19876; 19877;
 19878; 19730; 19880; 19881; 19882; 19770; 19884; 19885;
 19886; 19724; 19888; 19889; 19890; 19760; 19892; 19893;
 19894; 19738; 19896; 19897; 19898; 19725; 19900; 19901;
 19902; 19740; 19904; 19905; 19906; 19744; 19908; 19909;
 19910; 19688; 19912; 19913; 19914; 19758; 19916; 19917;
 19918; 19694; 19920; 19921; 19922; 19923; 19924; 19925;
 19938; 19943; 19926; 19927; 19939; 19944; 19774; 19775;
 19940; 19945; 19928; 19941; 19946; 19929; 19930; 19942;
 19947; 19948; 19720; 19986; 19987; 19988; 19989; 32489;
 63293; 63294; 63295; 63296; 63298; 63299; 63300; 63301;
 63303; 63304; 63305; 63306; 63308; 63309; 63310; 63311;
 63313; 63314; 63315; 63316; 63284; 63285; 63286; 63287;
 63288; 19727; 20128; 20129; 20130; 20131; 54820; 63360;
 63361; 63362; 63363; 63365; 63366; 63367; 63368; 63369;
 63370; 63372; 63373; 63374; 63375; 63377; 63378; 63379;
 63380; 63381; 63382; 63384; 63385; 63386; 63387; 63389;
 63390; 63391; 63392; 63393; 63394; 63396; 63397; 63398;
 63399; 63401; 63402; 63403; 63404; 63405; 63406; 63408;
 63409; 63410; 63411; 63413; 63414; 63415; 63416; 63417;
 63418; 63420; 63421; 63422; 63423; 63424; 63349; 63350;
 63351; 63353; 63352; 63354; 63355; 19731; 20100; 20101;
 20102; 20103; 20049; 20050; 20051; 20052; 54803; 63704;
 63705; 63706; 63707; 63709; 63710; 63711; 63712; 63713;
 63714; 63716; 63717; 63718; 63719; 63721; 63722; 63723;
 63724; 63725; 63726; 63728; 63729; 63730; 63731; 63733;
 63734; 63735; 63736; 63737; 63738; 63740; 63741; 63742;
 63743; 63745; 63746; 63747; 63748; 63749; 63750; 63752;
 63753; 63754; 63755; 63757; 63758; 63759; 63760; 63761;
 63762; 63764; 63765; 63766; 63767; 63768; 63693; 63694;
 63695; 63697; 63696; 63698; 63699; 20356; 20357; 20358;
 20359; 20349; 20350; 20351; 20352; 22486; 22813; 23459;
 93848; 94475; 92997; 93318; 92661; 74996; 75003; 75010;
 75017; 75024; 74986; 91293; 26150; 74987; 75025; 75026;
 75027; 75028; 75029; 75030; 75031; 75032; 75033; 75034;
 75035; 75036; 75037; 75038; 75039; 75040; 75041; 75042;
 75043; 75044; 75045; 75046; 75047; 75048; 75049; 75050;
 75051; 75052; 75053; 88793; 90744; 92015; 90124; 90125;
 90126; 92350; 89391; 19989; 19990; 22059; 22587; 23233;
 93622; 94249; 92771; 93092; 92435; 63296; 63301; 63306;
 63311; 63316; 63288; 91067; 32489; 63289; 63317; 63318;
 63319; 63320; 63321; 63322; 63323; 63324; 63325; 63326;
 63327; 63328; 63329; 63330; 63331; 63332; 63333; 63334;
 63335; 63336; 63337; 63338; 63339; 63340; 63341; 63342;
 63343; 63344; 63345; 88567; 90518; 91915; 88842; 88843;
 88844; 88845; 88846; 88847; 88848; 88849; 88850; 88851;
 88852; 88853; 88854; 88855; 89446; 89447; 89448; 92124;
 89165; 20131; 20132; 19594; 19595; 19596; 19597; 19598;
 19599; 19600; 19601; 19602; 19603; 19604; 19605; 19606;
 19607; 22062; 22590; 23236; 93625; 94252; 92774; 93095;
 92438; 63363; 63370; 63375; 63382; 63387; 63394; 63399;
 63406; 63411; 63418; 63424; 63355; 91070; 54820; 63356;
 63425; 63426; 63427; 63428; 63429; 63430; 63431; 63432;
 63433; 63434; 63435; 63436; 63437; 63438; 63439; 63440;
 63441; 63442; 63443; 63444; 63445; 63446; 63447; 63448;
 63449; 63450; 63451; 63452; 63453; 63454; 63455; 63456;
 63457; 63458; 63459; 88570; 90521; 92003; 89455; 89456;
 89457; 92127; 89168; 20103; 20052; 20053; 20104; 91955;
 22072; 22598; 23244; 93633; 94260; 92782; 93103; 92446;
 63707; 63714; 63719; 63726; 63731; 63738; 63743; 63750;
 63755; 63762; 63768; 63699; 91078; 54803; 63700; 63769;
 63770; 63771; 63772; 63773; 63774; 63775; 63776; 63777;
 63778; 63779; 63780; 63781; 63782; 63783; 63784; 63785;
 63786; 63787; 63788; 63789; 63790; 63791; 63792; 63793;
 63794; 63795; 63796; 63797; 63798; 63799; 63800; 63801;
 63802; 63803; 88578; 90529; 92007; 89479; 89480; 89481;
 92135; 89176; 20359; 20352; 20353; 20360; 91951; 19537;
 19538; 19539; 19540; 19541; 19532; 19533; 19534; 19535;
 19536; 19542; 19526; 19527; 19528; 19529; 19530; 19521;
 19522; 19523; 19524; 19525; 19531; 19543].
Definition statements := type_slice ++ CSRPortIRQWriteCones.satp_slice ++ CSRPortIRQWriteCones.misa_slice ++ CSRPortIRQWriteCones.sie_slice ++ CSRPortIRQWriteCones.sip_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortIRQWriteCones.satp_widths ++ CSRPortIRQWriteCones.misa_widths ++ CSRPortIRQWriteCones.sie_widths ++ CSRPortIRQWriteCones.sip_widths.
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
End CSRPortIRQWriteCertificate.

Module CSRPortIRQWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortIRQWriteCertificate.type_slice CSRPortIRQWriteCertificate.leaves CSRPortIRQWriteCertificate.required CSRPortIRQWriteCertificate.positions CSRPortIRQWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortIRQWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortIRQWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortIRQWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortIRQWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortIRQWriteCertificate.leaves te CSRPortIRQWriteCertificate.initial ->
 CSRPortIRQWriteCones.widths te CSRPortIRQWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortIRQWriteCertificate.type_slice CSRPortIRQWriteCertificate.leaves CSRPortIRQWriteCertificate.initial Nodes CSRPortIRQWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortIRQWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortIRQWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortIRQWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortIRQWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortIRQWriteCones.widths te CSRPortIRQWriteCertificate.required /\
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.satp_slice /\
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.misa_slice /\
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.sie_slice /\
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.sip_slice.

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
 have All st : List.In st CSRPortIRQWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortIRQWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortIRQWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortIRQWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortIRQWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortIRQWriteCertificate.initial Frame).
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
End CSRPortIRQWriteEvaluation.

Module CSRPortIRQBindings.

Definition satp_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76669%num))).
Lemma satp_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76565%num) 64 (76043%num) 19652 22844 satp_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition satp_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76565%num)).
Lemma satp_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76566%num) 64 (76043%num) 21608 22902 satp_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition satp_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11619%num)) (@Eref VarOrder.T (11618%num))).
Lemma satp_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11069%num) 64 (10445%num) 89122 91013 satp_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition misa_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Eref VarOrder.T (76684%num)) (@Eref VarOrder.T (76683%num))).
Lemma misa_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76609%num) 64 (76043%num) 19608 22826 misa_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition misa_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76609%num)).
Lemma misa_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76610%num) 64 (76043%num) 21586 22880 misa_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition misa_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12071%num)) (@Eref VarOrder.T (12070%num))).
Lemma misa_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11521%num) 64 (10445%num) 88896 90787 misa_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sie_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (76687%num))).
Lemma sie_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76585%num) 64 (76043%num) 19520 22824 sie_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sie_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76585%num)).
Lemma sie_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76586%num) 64 (76043%num) 21598 22892 sie_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sie_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12065%num)) (@Eref VarOrder.T (12064%num))).
Lemma sie_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11515%num) 64 (10445%num) 88899 90790 sie_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sip_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Eref VarOrder.T (76686%num)) (@Eref VarOrder.T (76685%num))).
Lemma sip_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76587%num) 64 (76043%num) 19544 22825 sip_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sip_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76587%num)).
Lemma sip_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76588%num) 64 (76043%num) 21597 22891 sip_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sip_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12049%num)) (@Eref VarOrder.T (12048%num))).
Lemma sip_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11499%num) 64 (10445%num) 88907 90798 sip_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortIRQBindings.

Module CSRPortIRQStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition satp_zero (s : Store.t) :=
 Store.acc (76565%num) s = zeros 64 /\ Store.acc (76566%num) s = zeros 64 /\
 Store.acc (11069%num) s = zeros 64.

Theorem satp_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => satp_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 satp_zero s' /\ satp_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.satp_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.satp_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.satp_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition misa_zero (s : Store.t) :=
 Store.acc (76609%num) s = zeros 64 /\ Store.acc (76610%num) s = zeros 64 /\
 Store.acc (11521%num) s = zeros 64.

Theorem misa_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => misa_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 misa_zero s' /\ misa_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.misa_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.misa_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.misa_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition sie_zero (s : Store.t) :=
 Store.acc (76585%num) s = zeros 64 /\ Store.acc (76586%num) s = zeros 64 /\
 Store.acc (11515%num) s = zeros 64.

Theorem sie_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => sie_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 sie_zero s' /\ sie_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.sie_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.sie_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.sie_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition sip_zero (s : Store.t) :=
 Store.acc (76587%num) s = zeros 64 /\ Store.acc (76588%num) s = zeros 64 /\
 Store.acc (11499%num) s = zeros 64.

Theorem sip_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => sip_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 sip_zero s' /\ sip_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.sip_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.sip_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortIRQBindings.sip_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortIRQStep.
Module CSRPortIRQHistory.
Definition ids s := CSRPortIRQStep.satp_zero s /\ CSRPortIRQStep.misa_zero s /\ CSRPortIRQStep.sie_zero s /\ CSRPortIRQStep.sip_zero s.
Definition selected (s:Store.t) :=
 exists choices phase state, LoCircuit.LoCircuit.current_values state = s /\
 (CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_satp choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_misa choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_sie choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_sip choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_mie choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_mip choices phase state).
Definition checks (s : Store.t) := selected s ->
 Store.acc (9974%num) s = [::true] /\ Store.acc (10024%num) s = [::true] /\
 (Store.acc (9980%num) s = [::true] /\ Store.acc (10004%num) s = [::true]) /\ (Store.acc (9978%num) s = [::true] /\ Store.acc (10006%num) s = [::true]).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortIRQStep.satp_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortIRQStep.misa_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRPortIRQStep.sie_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRPortIRQStep.sip_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

End CSRPortIRQHistory.
