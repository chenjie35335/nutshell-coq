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
 lo_module_0_stmt_22480;
 lo_module_0_stmt_22807;
 lo_module_0_stmt_23453;
 lo_module_0_stmt_93830;
 lo_module_0_stmt_94457;
 lo_module_0_stmt_92979;
 lo_module_0_stmt_93300;
 lo_module_0_stmt_92643;
 lo_module_0_stmt_74978;
 lo_module_0_stmt_74985;
 lo_module_0_stmt_74992;
 lo_module_0_stmt_74999;
 lo_module_0_stmt_75006;
 lo_module_0_stmt_74968;
 lo_module_0_stmt_91275;
 lo_module_0_stmt_26144;
 lo_module_0_stmt_74969;
 lo_module_0_stmt_75007;
 lo_module_0_stmt_75008;
 lo_module_0_stmt_75009;
 lo_module_0_stmt_75010;
 lo_module_0_stmt_75011;
 lo_module_0_stmt_75012;
 lo_module_0_stmt_75013;
 lo_module_0_stmt_75014;
 lo_module_0_stmt_75015;
 lo_module_0_stmt_75016;
 lo_module_0_stmt_75017;
 lo_module_0_stmt_75018;
 lo_module_0_stmt_75019;
 lo_module_0_stmt_75020;
 lo_module_0_stmt_75021;
 lo_module_0_stmt_75022;
 lo_module_0_stmt_75023;
 lo_module_0_stmt_75024;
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
 lo_module_0_stmt_88775;
 lo_module_0_stmt_90726;
 lo_module_0_stmt_91997;
 lo_module_0_stmt_90106;
 lo_module_0_stmt_90107;
 lo_module_0_stmt_90108;
 lo_module_0_stmt_92332;
 lo_module_0_stmt_89373;
 lo_module_0_stmt_19983;
 lo_module_0_stmt_19984].
Definition satp_widths : seq (VarOrder.T * nat) := [::
 ((9672%num), 64);
 ((9072%num), 64);
 ((7706%num), 64);
 ((8620%num), 64);
 ((76114%num), 64);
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
 ((79222%num), 64)].
Definition misa_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22053;
 lo_module_0_stmt_22581;
 lo_module_0_stmt_23227;
 lo_module_0_stmt_93604;
 lo_module_0_stmt_94231;
 lo_module_0_stmt_92753;
 lo_module_0_stmt_93074;
 lo_module_0_stmt_92417;
 lo_module_0_stmt_63278;
 lo_module_0_stmt_63283;
 lo_module_0_stmt_63288;
 lo_module_0_stmt_63293;
 lo_module_0_stmt_63298;
 lo_module_0_stmt_63270;
 lo_module_0_stmt_91049;
 lo_module_0_stmt_32483;
 lo_module_0_stmt_63271;
 lo_module_0_stmt_63299;
 lo_module_0_stmt_63300;
 lo_module_0_stmt_63301;
 lo_module_0_stmt_63302;
 lo_module_0_stmt_63303;
 lo_module_0_stmt_63304;
 lo_module_0_stmt_63305;
 lo_module_0_stmt_63306;
 lo_module_0_stmt_63307;
 lo_module_0_stmt_63308;
 lo_module_0_stmt_63309;
 lo_module_0_stmt_63310;
 lo_module_0_stmt_63311;
 lo_module_0_stmt_63312;
 lo_module_0_stmt_63313;
 lo_module_0_stmt_63314;
 lo_module_0_stmt_63315;
 lo_module_0_stmt_63316;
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
 lo_module_0_stmt_88549;
 lo_module_0_stmt_90500;
 lo_module_0_stmt_91897;
 lo_module_0_stmt_88824;
 lo_module_0_stmt_88825;
 lo_module_0_stmt_88826;
 lo_module_0_stmt_88827;
 lo_module_0_stmt_88828;
 lo_module_0_stmt_88829;
 lo_module_0_stmt_88830;
 lo_module_0_stmt_88831;
 lo_module_0_stmt_88832;
 lo_module_0_stmt_88833;
 lo_module_0_stmt_88834;
 lo_module_0_stmt_88835;
 lo_module_0_stmt_88836;
 lo_module_0_stmt_88837;
 lo_module_0_stmt_89428;
 lo_module_0_stmt_89429;
 lo_module_0_stmt_89430;
 lo_module_0_stmt_92106;
 lo_module_0_stmt_89147;
 lo_module_0_stmt_20125;
 lo_module_0_stmt_20126;
 lo_module_0_stmt_19588;
 lo_module_0_stmt_19589;
 lo_module_0_stmt_19590;
 lo_module_0_stmt_19591;
 lo_module_0_stmt_19592;
 lo_module_0_stmt_19593;
 lo_module_0_stmt_19594;
 lo_module_0_stmt_19595;
 lo_module_0_stmt_19596;
 lo_module_0_stmt_19597;
 lo_module_0_stmt_19598;
 lo_module_0_stmt_19599;
 lo_module_0_stmt_19600;
 lo_module_0_stmt_19601].
Definition misa_widths : seq (VarOrder.T * nat) := [::
 ((9898%num), 64);
 ((9524%num), 64);
 ((8158%num), 64);
 ((8846%num), 64);
 ((76340%num), 64);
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
 ((79105%num), 64)].
Definition sie_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22056;
 lo_module_0_stmt_22584;
 lo_module_0_stmt_23230;
 lo_module_0_stmt_93607;
 lo_module_0_stmt_94234;
 lo_module_0_stmt_92756;
 lo_module_0_stmt_93077;
 lo_module_0_stmt_92420;
 lo_module_0_stmt_63345;
 lo_module_0_stmt_63352;
 lo_module_0_stmt_63357;
 lo_module_0_stmt_63364;
 lo_module_0_stmt_63369;
 lo_module_0_stmt_63376;
 lo_module_0_stmt_63381;
 lo_module_0_stmt_63388;
 lo_module_0_stmt_63393;
 lo_module_0_stmt_63400;
 lo_module_0_stmt_63406;
 lo_module_0_stmt_63337;
 lo_module_0_stmt_91052;
 lo_module_0_stmt_54802;
 lo_module_0_stmt_63338;
 lo_module_0_stmt_63407;
 lo_module_0_stmt_63408;
 lo_module_0_stmt_63409;
 lo_module_0_stmt_63410;
 lo_module_0_stmt_63411;
 lo_module_0_stmt_63412;
 lo_module_0_stmt_63413;
 lo_module_0_stmt_63414;
 lo_module_0_stmt_63415;
 lo_module_0_stmt_63416;
 lo_module_0_stmt_63417;
 lo_module_0_stmt_63418;
 lo_module_0_stmt_63419;
 lo_module_0_stmt_63420;
 lo_module_0_stmt_63421;
 lo_module_0_stmt_63422;
 lo_module_0_stmt_63423;
 lo_module_0_stmt_63424;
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
 lo_module_0_stmt_88552;
 lo_module_0_stmt_90503;
 lo_module_0_stmt_91985;
 lo_module_0_stmt_89437;
 lo_module_0_stmt_89438;
 lo_module_0_stmt_89439;
 lo_module_0_stmt_92109;
 lo_module_0_stmt_89150;
 lo_module_0_stmt_20097;
 lo_module_0_stmt_20046;
 lo_module_0_stmt_20047;
 lo_module_0_stmt_20098;
 lo_module_0_stmt_91937].
Definition sie_widths : seq (VarOrder.T * nat) := [::
 ((9895%num), 64);
 ((9518%num), 64);
 ((8152%num), 64);
 ((8843%num), 64);
 ((76337%num), 64);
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
 ((79134%num), 64);
 ((79161%num), 64)].
Definition sip_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22066;
 lo_module_0_stmt_22592;
 lo_module_0_stmt_23238;
 lo_module_0_stmt_93615;
 lo_module_0_stmt_94242;
 lo_module_0_stmt_92764;
 lo_module_0_stmt_93085;
 lo_module_0_stmt_92428;
 lo_module_0_stmt_63689;
 lo_module_0_stmt_63696;
 lo_module_0_stmt_63701;
 lo_module_0_stmt_63708;
 lo_module_0_stmt_63713;
 lo_module_0_stmt_63720;
 lo_module_0_stmt_63725;
 lo_module_0_stmt_63732;
 lo_module_0_stmt_63737;
 lo_module_0_stmt_63744;
 lo_module_0_stmt_63750;
 lo_module_0_stmt_63681;
 lo_module_0_stmt_91060;
 lo_module_0_stmt_54785;
 lo_module_0_stmt_63682;
 lo_module_0_stmt_63751;
 lo_module_0_stmt_63752;
 lo_module_0_stmt_63753;
 lo_module_0_stmt_63754;
 lo_module_0_stmt_63755;
 lo_module_0_stmt_63756;
 lo_module_0_stmt_63757;
 lo_module_0_stmt_63758;
 lo_module_0_stmt_63759;
 lo_module_0_stmt_63760;
 lo_module_0_stmt_63761;
 lo_module_0_stmt_63762;
 lo_module_0_stmt_63763;
 lo_module_0_stmt_63764;
 lo_module_0_stmt_63765;
 lo_module_0_stmt_63766;
 lo_module_0_stmt_63767;
 lo_module_0_stmt_63768;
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
 lo_module_0_stmt_88560;
 lo_module_0_stmt_90511;
 lo_module_0_stmt_91989;
 lo_module_0_stmt_89461;
 lo_module_0_stmt_89462;
 lo_module_0_stmt_89463;
 lo_module_0_stmt_92117;
 lo_module_0_stmt_89158;
 lo_module_0_stmt_20353;
 lo_module_0_stmt_20346;
 lo_module_0_stmt_20347;
 lo_module_0_stmt_20354;
 lo_module_0_stmt_91933;
 lo_module_0_stmt_19531;
 lo_module_0_stmt_19532;
 lo_module_0_stmt_19533;
 lo_module_0_stmt_19534;
 lo_module_0_stmt_19535;
 lo_module_0_stmt_19526;
 lo_module_0_stmt_19527;
 lo_module_0_stmt_19528;
 lo_module_0_stmt_19529;
 lo_module_0_stmt_19530;
 lo_module_0_stmt_19536;
 lo_module_0_stmt_19520;
 lo_module_0_stmt_19521;
 lo_module_0_stmt_19522;
 lo_module_0_stmt_19523;
 lo_module_0_stmt_19524;
 lo_module_0_stmt_19515;
 lo_module_0_stmt_19516;
 lo_module_0_stmt_19517;
 lo_module_0_stmt_19518;
 lo_module_0_stmt_19519;
 lo_module_0_stmt_19525;
 lo_module_0_stmt_19537].
Definition sip_widths : seq (VarOrder.T * nat) := [::
 ((9887%num), 64);
 ((9502%num), 64);
 ((8136%num), 64);
 ((8835%num), 64);
 ((76329%num), 64);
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
 ((78904%num), 64);
 ((78912%num), 64)].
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
 (12156%num); (12570%num); (12580%num); (12583%num); (76027%num); (76114%num); (76329%num); (76337%num);
 (76340%num); (76537%num); (76539%num); (76541%num); (76543%num); (76545%num); (76547%num); (76549%num);
 (76551%num); (76553%num); (76554%num); (76555%num); (76557%num); (76559%num); (76561%num); (76563%num);
 (76565%num); (76567%num); (76569%num); (76571%num); (76573%num); (76574%num); (76575%num); (76576%num);
 (76577%num); (76579%num); (76581%num); (76583%num); (76585%num); (76587%num); (76589%num); (76591%num);
 (76593%num); (76595%num); (76597%num); (76598%num); (76640%num); (76642%num); (76644%num)].
Definition regs : seq VarOrder.T := [::
 (76553%num); (76554%num); (76597%num); (76598%num); (76573%num); (76574%num); (76575%num); (76576%num);
 (11069%num); (11521%num); (11515%num); (11499%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_26144; lo_module_0_stmt_74973; lo_module_0_stmt_74974; lo_module_0_stmt_74975; lo_module_0_stmt_55775; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320;
 lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336;
 lo_module_0_stmt_28341; lo_module_0_stmt_28346; lo_module_0_stmt_28351; lo_module_0_stmt_28356; lo_module_0_stmt_28361; lo_module_0_stmt_28366; lo_module_0_stmt_28371; lo_module_0_stmt_28376;
 lo_module_0_stmt_28381; lo_module_0_stmt_28386; lo_module_0_stmt_28391; lo_module_0_stmt_28396; lo_module_0_stmt_28401; lo_module_0_stmt_28405; lo_module_0_stmt_28409; lo_module_0_stmt_28414;
 lo_module_0_stmt_28420; lo_module_0_stmt_28428; lo_module_0_stmt_28436; lo_module_0_stmt_28440; lo_module_0_stmt_28451; lo_module_0_stmt_28460; lo_module_0_stmt_28474; lo_module_0_stmt_28478;
 lo_module_0_stmt_28486; lo_module_0_stmt_28494; lo_module_0_stmt_28498; lo_module_0_stmt_28503; lo_module_0_stmt_28508; lo_module_0_stmt_28513; lo_module_0_stmt_28518; lo_module_0_stmt_28523;
 lo_module_0_stmt_28525; lo_module_0_stmt_28527; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28532; lo_module_0_stmt_28534; lo_module_0_stmt_28536; lo_module_0_stmt_28538;
 lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28547; lo_module_0_stmt_28552; lo_module_0_stmt_28557; lo_module_0_stmt_28562; lo_module_0_stmt_28567; lo_module_0_stmt_28572;
 lo_module_0_stmt_28577; lo_module_0_stmt_28582; lo_module_0_stmt_28587; lo_module_0_stmt_28592; lo_module_0_stmt_28594; lo_module_0_stmt_28596; lo_module_0_stmt_28598; lo_module_0_stmt_28600;
 lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28611; lo_module_0_stmt_28612; lo_module_0_stmt_28613;
 lo_module_0_stmt_28615; lo_module_0_stmt_28617; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28624; lo_module_0_stmt_28625; lo_module_0_stmt_28626;
 lo_module_0_stmt_28627; lo_module_0_stmt_28628; lo_module_0_stmt_28629; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635;
 lo_module_0_stmt_28636; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643;
 lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651;
 lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659;
 lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667;
 lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675;
 lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683;
 lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691;
 lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699;
 lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707;
 lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715;
 lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_55776; lo_module_0_stmt_55777; lo_module_0_stmt_55778;
 lo_module_0_stmt_74976; lo_module_0_stmt_74977; lo_module_0_stmt_74978; lo_module_0_stmt_74980; lo_module_0_stmt_74981; lo_module_0_stmt_74982; lo_module_0_stmt_56986; lo_module_0_stmt_56987;
 lo_module_0_stmt_56988; lo_module_0_stmt_74983; lo_module_0_stmt_74984; lo_module_0_stmt_74985; lo_module_0_stmt_74987; lo_module_0_stmt_74988; lo_module_0_stmt_74989; lo_module_0_stmt_56996;
 lo_module_0_stmt_74990; lo_module_0_stmt_74991; lo_module_0_stmt_74992; lo_module_0_stmt_74994; lo_module_0_stmt_74995; lo_module_0_stmt_74996; lo_module_0_stmt_58204; lo_module_0_stmt_26409;
 lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417;
 lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425;
 lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433;
 lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_28721;
 lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729;
 lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737;
 lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745;
 lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_58205;
 lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_74997; lo_module_0_stmt_74998; lo_module_0_stmt_74999; lo_module_0_stmt_75001; lo_module_0_stmt_75002; lo_module_0_stmt_75003;
 lo_module_0_stmt_59415; lo_module_0_stmt_59416; lo_module_0_stmt_59417; lo_module_0_stmt_75004; lo_module_0_stmt_75005; lo_module_0_stmt_75006; lo_module_0_stmt_74962; lo_module_0_stmt_74963;
 lo_module_0_stmt_74964; lo_module_0_stmt_74966; lo_module_0_stmt_74965; lo_module_0_stmt_74967; lo_module_0_stmt_74968; lo_module_0_stmt_19931; lo_module_0_stmt_19717; lo_module_0_stmt_19771;
 lo_module_0_stmt_19772; lo_module_0_stmt_19715; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19776; lo_module_0_stmt_19762; lo_module_0_stmt_19778; lo_module_0_stmt_19779;
 lo_module_0_stmt_19780; lo_module_0_stmt_19756; lo_module_0_stmt_19782; lo_module_0_stmt_19783; lo_module_0_stmt_19784; lo_module_0_stmt_19684; lo_module_0_stmt_19786; lo_module_0_stmt_19787;
 lo_module_0_stmt_19788; lo_module_0_stmt_19723; lo_module_0_stmt_19790; lo_module_0_stmt_19791; lo_module_0_stmt_19792; lo_module_0_stmt_19680; lo_module_0_stmt_19794; lo_module_0_stmt_19795;
 lo_module_0_stmt_19796; lo_module_0_stmt_19686; lo_module_0_stmt_19798; lo_module_0_stmt_19799; lo_module_0_stmt_19800; lo_module_0_stmt_19736; lo_module_0_stmt_19802; lo_module_0_stmt_19803;
 lo_module_0_stmt_19804; lo_module_0_stmt_19730; lo_module_0_stmt_19806; lo_module_0_stmt_19807; lo_module_0_stmt_19808; lo_module_0_stmt_19716; lo_module_0_stmt_19810; lo_module_0_stmt_19811;
 lo_module_0_stmt_19812; lo_module_0_stmt_19814; lo_module_0_stmt_19815; lo_module_0_stmt_19816; lo_module_0_stmt_19587; lo_module_0_stmt_19707; lo_module_0_stmt_19586; lo_module_0_stmt_19708;
 lo_module_0_stmt_19709; lo_module_0_stmt_19585; lo_module_0_stmt_19710; lo_module_0_stmt_19711; lo_module_0_stmt_19584; lo_module_0_stmt_19702; lo_module_0_stmt_19583; lo_module_0_stmt_19703;
 lo_module_0_stmt_19704; lo_module_0_stmt_19582; lo_module_0_stmt_19705; lo_module_0_stmt_19706; lo_module_0_stmt_19712; lo_module_0_stmt_19581; lo_module_0_stmt_19696; lo_module_0_stmt_19580;
 lo_module_0_stmt_19697; lo_module_0_stmt_19698; lo_module_0_stmt_19579; lo_module_0_stmt_19699; lo_module_0_stmt_19700; lo_module_0_stmt_19578; lo_module_0_stmt_19691; lo_module_0_stmt_19577;
 lo_module_0_stmt_19692; lo_module_0_stmt_19693; lo_module_0_stmt_19576; lo_module_0_stmt_19694; lo_module_0_stmt_19695; lo_module_0_stmt_19701; lo_module_0_stmt_19713; lo_module_0_stmt_19818;
 lo_module_0_stmt_19819; lo_module_0_stmt_19820; lo_module_0_stmt_19644; lo_module_0_stmt_19822; lo_module_0_stmt_19823; lo_module_0_stmt_19824; lo_module_0_stmt_19728; lo_module_0_stmt_19826;
 lo_module_0_stmt_19827; lo_module_0_stmt_19828; lo_module_0_stmt_19726; lo_module_0_stmt_19830; lo_module_0_stmt_19831; lo_module_0_stmt_19832; lo_module_0_stmt_19667; lo_module_0_stmt_19834;
 lo_module_0_stmt_19835; lo_module_0_stmt_19836; lo_module_0_stmt_19766; lo_module_0_stmt_19838; lo_module_0_stmt_19839; lo_module_0_stmt_19840; lo_module_0_stmt_19690; lo_module_0_stmt_19842;
 lo_module_0_stmt_19843; lo_module_0_stmt_19844; lo_module_0_stmt_19722; lo_module_0_stmt_19846; lo_module_0_stmt_19847; lo_module_0_stmt_19848; lo_module_0_stmt_19720; lo_module_0_stmt_19850;
 lo_module_0_stmt_19851; lo_module_0_stmt_19852; lo_module_0_stmt_19665; lo_module_0_stmt_19854; lo_module_0_stmt_19855; lo_module_0_stmt_19856; lo_module_0_stmt_19760; lo_module_0_stmt_19858;
 lo_module_0_stmt_19859; lo_module_0_stmt_19860; lo_module_0_stmt_19746; lo_module_0_stmt_19747; lo_module_0_stmt_19744; lo_module_0_stmt_19745; lo_module_0_stmt_19748; lo_module_0_stmt_19741;
 lo_module_0_stmt_19742; lo_module_0_stmt_19739; lo_module_0_stmt_19740; lo_module_0_stmt_19743; lo_module_0_stmt_19749; lo_module_0_stmt_19750; lo_module_0_stmt_19862; lo_module_0_stmt_19863;
 lo_module_0_stmt_19864; lo_module_0_stmt_19669; lo_module_0_stmt_19866; lo_module_0_stmt_19867; lo_module_0_stmt_19868; lo_module_0_stmt_19758; lo_module_0_stmt_19870; lo_module_0_stmt_19871;
 lo_module_0_stmt_19872; lo_module_0_stmt_19724; lo_module_0_stmt_19874; lo_module_0_stmt_19875; lo_module_0_stmt_19876; lo_module_0_stmt_19764; lo_module_0_stmt_19878; lo_module_0_stmt_19879;
 lo_module_0_stmt_19880; lo_module_0_stmt_19718; lo_module_0_stmt_19882; lo_module_0_stmt_19883; lo_module_0_stmt_19884; lo_module_0_stmt_19754; lo_module_0_stmt_19886; lo_module_0_stmt_19887;
 lo_module_0_stmt_19888; lo_module_0_stmt_19732; lo_module_0_stmt_19890; lo_module_0_stmt_19891; lo_module_0_stmt_19892; lo_module_0_stmt_19719; lo_module_0_stmt_19894; lo_module_0_stmt_19895;
 lo_module_0_stmt_19896; lo_module_0_stmt_19734; lo_module_0_stmt_19898; lo_module_0_stmt_19899; lo_module_0_stmt_19900; lo_module_0_stmt_19738; lo_module_0_stmt_19902; lo_module_0_stmt_19903;
 lo_module_0_stmt_19904; lo_module_0_stmt_19682; lo_module_0_stmt_19906; lo_module_0_stmt_19907; lo_module_0_stmt_19908; lo_module_0_stmt_19752; lo_module_0_stmt_19910; lo_module_0_stmt_19911;
 lo_module_0_stmt_19912; lo_module_0_stmt_19688; lo_module_0_stmt_19914; lo_module_0_stmt_19915; lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19919;
 lo_module_0_stmt_19932; lo_module_0_stmt_19937; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19933; lo_module_0_stmt_19938; lo_module_0_stmt_19768; lo_module_0_stmt_19769;
 lo_module_0_stmt_19934; lo_module_0_stmt_19939; lo_module_0_stmt_19922; lo_module_0_stmt_19935; lo_module_0_stmt_19940; lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19936;
 lo_module_0_stmt_19941; lo_module_0_stmt_19942; lo_module_0_stmt_19714; lo_module_0_stmt_19980; lo_module_0_stmt_19981; lo_module_0_stmt_19982; lo_module_0_stmt_19983; lo_module_0_stmt_32483;
 lo_module_0_stmt_63275; lo_module_0_stmt_63276; lo_module_0_stmt_63277; lo_module_0_stmt_63278; lo_module_0_stmt_63280; lo_module_0_stmt_63281; lo_module_0_stmt_63282; lo_module_0_stmt_63283;
 lo_module_0_stmt_63285; lo_module_0_stmt_63286; lo_module_0_stmt_63287; lo_module_0_stmt_63288; lo_module_0_stmt_63290; lo_module_0_stmt_63291; lo_module_0_stmt_63292; lo_module_0_stmt_63293;
 lo_module_0_stmt_63295; lo_module_0_stmt_63296; lo_module_0_stmt_63297; lo_module_0_stmt_63298; lo_module_0_stmt_63266; lo_module_0_stmt_63267; lo_module_0_stmt_63268; lo_module_0_stmt_63269;
 lo_module_0_stmt_63270; lo_module_0_stmt_19721; lo_module_0_stmt_20122; lo_module_0_stmt_20123; lo_module_0_stmt_20124; lo_module_0_stmt_20125; lo_module_0_stmt_54802; lo_module_0_stmt_63342;
 lo_module_0_stmt_63343; lo_module_0_stmt_63344; lo_module_0_stmt_63345; lo_module_0_stmt_63347; lo_module_0_stmt_63348; lo_module_0_stmt_63349; lo_module_0_stmt_63350; lo_module_0_stmt_63351;
 lo_module_0_stmt_63352; lo_module_0_stmt_63354; lo_module_0_stmt_63355; lo_module_0_stmt_63356; lo_module_0_stmt_63357; lo_module_0_stmt_63359; lo_module_0_stmt_63360; lo_module_0_stmt_63361;
 lo_module_0_stmt_63362; lo_module_0_stmt_63363; lo_module_0_stmt_63364; lo_module_0_stmt_63366; lo_module_0_stmt_63367; lo_module_0_stmt_63368; lo_module_0_stmt_63369; lo_module_0_stmt_63371;
 lo_module_0_stmt_63372; lo_module_0_stmt_63373; lo_module_0_stmt_63374; lo_module_0_stmt_63375; lo_module_0_stmt_63376; lo_module_0_stmt_63378; lo_module_0_stmt_63379; lo_module_0_stmt_63380;
 lo_module_0_stmt_63381; lo_module_0_stmt_63383; lo_module_0_stmt_63384; lo_module_0_stmt_63385; lo_module_0_stmt_63386; lo_module_0_stmt_63387; lo_module_0_stmt_63388; lo_module_0_stmt_63390;
 lo_module_0_stmt_63391; lo_module_0_stmt_63392; lo_module_0_stmt_63393; lo_module_0_stmt_63395; lo_module_0_stmt_63396; lo_module_0_stmt_63397; lo_module_0_stmt_63398; lo_module_0_stmt_63399;
 lo_module_0_stmt_63400; lo_module_0_stmt_63402; lo_module_0_stmt_63403; lo_module_0_stmt_63404; lo_module_0_stmt_63405; lo_module_0_stmt_63406; lo_module_0_stmt_63331; lo_module_0_stmt_63332;
 lo_module_0_stmt_63333; lo_module_0_stmt_63335; lo_module_0_stmt_63334; lo_module_0_stmt_63336; lo_module_0_stmt_63337; lo_module_0_stmt_19725; lo_module_0_stmt_20094; lo_module_0_stmt_20095;
 lo_module_0_stmt_20096; lo_module_0_stmt_20097; lo_module_0_stmt_20043; lo_module_0_stmt_20044; lo_module_0_stmt_20045; lo_module_0_stmt_20046; lo_module_0_stmt_54785; lo_module_0_stmt_63686;
 lo_module_0_stmt_63687; lo_module_0_stmt_63688; lo_module_0_stmt_63689; lo_module_0_stmt_63691; lo_module_0_stmt_63692; lo_module_0_stmt_63693; lo_module_0_stmt_63694; lo_module_0_stmt_63695;
 lo_module_0_stmt_63696; lo_module_0_stmt_63698; lo_module_0_stmt_63699; lo_module_0_stmt_63700; lo_module_0_stmt_63701; lo_module_0_stmt_63703; lo_module_0_stmt_63704; lo_module_0_stmt_63705;
 lo_module_0_stmt_63706; lo_module_0_stmt_63707; lo_module_0_stmt_63708; lo_module_0_stmt_63710; lo_module_0_stmt_63711; lo_module_0_stmt_63712; lo_module_0_stmt_63713; lo_module_0_stmt_63715;
 lo_module_0_stmt_63716; lo_module_0_stmt_63717; lo_module_0_stmt_63718; lo_module_0_stmt_63719; lo_module_0_stmt_63720; lo_module_0_stmt_63722; lo_module_0_stmt_63723; lo_module_0_stmt_63724;
 lo_module_0_stmt_63725; lo_module_0_stmt_63727; lo_module_0_stmt_63728; lo_module_0_stmt_63729; lo_module_0_stmt_63730; lo_module_0_stmt_63731; lo_module_0_stmt_63732; lo_module_0_stmt_63734;
 lo_module_0_stmt_63735; lo_module_0_stmt_63736; lo_module_0_stmt_63737; lo_module_0_stmt_63739; lo_module_0_stmt_63740; lo_module_0_stmt_63741; lo_module_0_stmt_63742; lo_module_0_stmt_63743;
 lo_module_0_stmt_63744; lo_module_0_stmt_63746; lo_module_0_stmt_63747; lo_module_0_stmt_63748; lo_module_0_stmt_63749; lo_module_0_stmt_63750; lo_module_0_stmt_63675; lo_module_0_stmt_63676;
 lo_module_0_stmt_63677; lo_module_0_stmt_63679; lo_module_0_stmt_63678; lo_module_0_stmt_63680; lo_module_0_stmt_63681; lo_module_0_stmt_20350; lo_module_0_stmt_20351; lo_module_0_stmt_20352;
 lo_module_0_stmt_20353; lo_module_0_stmt_20343; lo_module_0_stmt_20344; lo_module_0_stmt_20345; lo_module_0_stmt_20346].
Definition positions : seq nat := [::
 26144; 74973; 74974; 74975; 55775; 28316; 28318; 28320;
 28322; 28324; 28326; 28328; 28330; 28332; 28334; 28336;
 28341; 28346; 28351; 28356; 28361; 28366; 28371; 28376;
 28381; 28386; 28391; 28396; 28401; 28405; 28409; 28414;
 28420; 28428; 28436; 28440; 28451; 28460; 28474; 28478;
 28486; 28494; 28498; 28503; 28508; 28513; 28518; 28523;
 28525; 28527; 28529; 28531; 28532; 28534; 28536; 28538;
 28540; 28542; 28547; 28552; 28557; 28562; 28567; 28572;
 28577; 28582; 28587; 28592; 28594; 28596; 28598; 28600;
 28602; 28604; 28606; 28608; 28610; 28611; 28612; 28613;
 28615; 28617; 28619; 28621; 28623; 28624; 28625; 28626;
 28627; 28628; 28629; 28631; 28632; 28633; 28634; 28635;
 28636; 28637; 28638; 28639; 28640; 28641; 28642; 28643;
 28644; 28645; 28646; 28647; 28648; 28649; 28650; 28651;
 28652; 28653; 28654; 28655; 28656; 28657; 28658; 28659;
 28660; 28661; 28662; 28663; 28664; 28665; 28666; 28667;
 28668; 28669; 28670; 28671; 28672; 28673; 28674; 28675;
 28676; 28677; 28678; 28679; 28680; 28681; 28682; 28683;
 28684; 28685; 28686; 28687; 28688; 28689; 28690; 28691;
 28692; 28693; 28694; 28695; 28696; 28697; 28698; 28699;
 28700; 28701; 28702; 28703; 28704; 28705; 28706; 28707;
 28708; 28709; 28710; 28711; 28712; 28713; 28714; 28715;
 28716; 28717; 28718; 28719; 28720; 55776; 55777; 55778;
 74976; 74977; 74978; 74980; 74981; 74982; 56986; 56987;
 56988; 74983; 74984; 74985; 74987; 74988; 74989; 56996;
 74990; 74991; 74992; 74994; 74995; 74996; 58204; 26409;
 26410; 26411; 26412; 26413; 26414; 26415; 26416; 26417;
 26418; 26419; 26420; 26421; 26422; 26423; 26424; 26425;
 26426; 26427; 26428; 26429; 26430; 26431; 26432; 26433;
 26434; 26435; 26436; 26437; 26438; 26439; 26440; 28721;
 28722; 28723; 28724; 28725; 28726; 28727; 28728; 28729;
 28730; 28731; 28732; 28733; 28734; 28735; 28736; 28737;
 28738; 28739; 28740; 28741; 28742; 28743; 28744; 28745;
 28746; 28747; 28748; 28749; 28750; 28751; 28752; 58205;
 58206; 58207; 74997; 74998; 74999; 75001; 75002; 75003;
 59415; 59416; 59417; 75004; 75005; 75006; 74962; 74963;
 74964; 74966; 74965; 74967; 74968; 19931; 19717; 19771;
 19772; 19715; 19774; 19775; 19776; 19762; 19778; 19779;
 19780; 19756; 19782; 19783; 19784; 19684; 19786; 19787;
 19788; 19723; 19790; 19791; 19792; 19680; 19794; 19795;
 19796; 19686; 19798; 19799; 19800; 19736; 19802; 19803;
 19804; 19730; 19806; 19807; 19808; 19716; 19810; 19811;
 19812; 19814; 19815; 19816; 19587; 19707; 19586; 19708;
 19709; 19585; 19710; 19711; 19584; 19702; 19583; 19703;
 19704; 19582; 19705; 19706; 19712; 19581; 19696; 19580;
 19697; 19698; 19579; 19699; 19700; 19578; 19691; 19577;
 19692; 19693; 19576; 19694; 19695; 19701; 19713; 19818;
 19819; 19820; 19644; 19822; 19823; 19824; 19728; 19826;
 19827; 19828; 19726; 19830; 19831; 19832; 19667; 19834;
 19835; 19836; 19766; 19838; 19839; 19840; 19690; 19842;
 19843; 19844; 19722; 19846; 19847; 19848; 19720; 19850;
 19851; 19852; 19665; 19854; 19855; 19856; 19760; 19858;
 19859; 19860; 19746; 19747; 19744; 19745; 19748; 19741;
 19742; 19739; 19740; 19743; 19749; 19750; 19862; 19863;
 19864; 19669; 19866; 19867; 19868; 19758; 19870; 19871;
 19872; 19724; 19874; 19875; 19876; 19764; 19878; 19879;
 19880; 19718; 19882; 19883; 19884; 19754; 19886; 19887;
 19888; 19732; 19890; 19891; 19892; 19719; 19894; 19895;
 19896; 19734; 19898; 19899; 19900; 19738; 19902; 19903;
 19904; 19682; 19906; 19907; 19908; 19752; 19910; 19911;
 19912; 19688; 19914; 19915; 19916; 19917; 19918; 19919;
 19932; 19937; 19920; 19921; 19933; 19938; 19768; 19769;
 19934; 19939; 19922; 19935; 19940; 19923; 19924; 19936;
 19941; 19942; 19714; 19980; 19981; 19982; 19983; 32483;
 63275; 63276; 63277; 63278; 63280; 63281; 63282; 63283;
 63285; 63286; 63287; 63288; 63290; 63291; 63292; 63293;
 63295; 63296; 63297; 63298; 63266; 63267; 63268; 63269;
 63270; 19721; 20122; 20123; 20124; 20125; 54802; 63342;
 63343; 63344; 63345; 63347; 63348; 63349; 63350; 63351;
 63352; 63354; 63355; 63356; 63357; 63359; 63360; 63361;
 63362; 63363; 63364; 63366; 63367; 63368; 63369; 63371;
 63372; 63373; 63374; 63375; 63376; 63378; 63379; 63380;
 63381; 63383; 63384; 63385; 63386; 63387; 63388; 63390;
 63391; 63392; 63393; 63395; 63396; 63397; 63398; 63399;
 63400; 63402; 63403; 63404; 63405; 63406; 63331; 63332;
 63333; 63335; 63334; 63336; 63337; 19725; 20094; 20095;
 20096; 20097; 20043; 20044; 20045; 20046; 54785; 63686;
 63687; 63688; 63689; 63691; 63692; 63693; 63694; 63695;
 63696; 63698; 63699; 63700; 63701; 63703; 63704; 63705;
 63706; 63707; 63708; 63710; 63711; 63712; 63713; 63715;
 63716; 63717; 63718; 63719; 63720; 63722; 63723; 63724;
 63725; 63727; 63728; 63729; 63730; 63731; 63732; 63734;
 63735; 63736; 63737; 63739; 63740; 63741; 63742; 63743;
 63744; 63746; 63747; 63748; 63749; 63750; 63675; 63676;
 63677; 63679; 63678; 63680; 63681; 20350; 20351; 20352;
 20353; 20343; 20344; 20345; 20346; 22480; 22807; 23453;
 93830; 94457; 92979; 93300; 92643; 74978; 74985; 74992;
 74999; 75006; 74968; 91275; 26144; 74969; 75007; 75008;
 75009; 75010; 75011; 75012; 75013; 75014; 75015; 75016;
 75017; 75018; 75019; 75020; 75021; 75022; 75023; 75024;
 75025; 75026; 75027; 75028; 75029; 75030; 75031; 75032;
 75033; 75034; 75035; 88775; 90726; 91997; 90106; 90107;
 90108; 92332; 89373; 19983; 19984; 22053; 22581; 23227;
 93604; 94231; 92753; 93074; 92417; 63278; 63283; 63288;
 63293; 63298; 63270; 91049; 32483; 63271; 63299; 63300;
 63301; 63302; 63303; 63304; 63305; 63306; 63307; 63308;
 63309; 63310; 63311; 63312; 63313; 63314; 63315; 63316;
 63317; 63318; 63319; 63320; 63321; 63322; 63323; 63324;
 63325; 63326; 63327; 88549; 90500; 91897; 88824; 88825;
 88826; 88827; 88828; 88829; 88830; 88831; 88832; 88833;
 88834; 88835; 88836; 88837; 89428; 89429; 89430; 92106;
 89147; 20125; 20126; 19588; 19589; 19590; 19591; 19592;
 19593; 19594; 19595; 19596; 19597; 19598; 19599; 19600;
 19601; 22056; 22584; 23230; 93607; 94234; 92756; 93077;
 92420; 63345; 63352; 63357; 63364; 63369; 63376; 63381;
 63388; 63393; 63400; 63406; 63337; 91052; 54802; 63338;
 63407; 63408; 63409; 63410; 63411; 63412; 63413; 63414;
 63415; 63416; 63417; 63418; 63419; 63420; 63421; 63422;
 63423; 63424; 63425; 63426; 63427; 63428; 63429; 63430;
 63431; 63432; 63433; 63434; 63435; 63436; 63437; 63438;
 63439; 63440; 63441; 88552; 90503; 91985; 89437; 89438;
 89439; 92109; 89150; 20097; 20046; 20047; 20098; 91937;
 22066; 22592; 23238; 93615; 94242; 92764; 93085; 92428;
 63689; 63696; 63701; 63708; 63713; 63720; 63725; 63732;
 63737; 63744; 63750; 63681; 91060; 54785; 63682; 63751;
 63752; 63753; 63754; 63755; 63756; 63757; 63758; 63759;
 63760; 63761; 63762; 63763; 63764; 63765; 63766; 63767;
 63768; 63769; 63770; 63771; 63772; 63773; 63774; 63775;
 63776; 63777; 63778; 63779; 63780; 63781; 63782; 63783;
 63784; 63785; 88560; 90511; 91989; 89461; 89462; 89463;
 92117; 89158; 20353; 20346; 20347; 20354; 91933; 19531;
 19532; 19533; 19534; 19535; 19526; 19527; 19528; 19529;
 19530; 19536; 19520; 19521; 19522; 19523; 19524; 19515;
 19516; 19517; 19518; 19519; 19525; 19537].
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

Definition satp_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76657%num))).
Lemma satp_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76553%num) 64 (76031%num) 19646 22838 satp_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition satp_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76553%num)).
Lemma satp_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76554%num) 64 (76031%num) 21602 22896 satp_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition satp_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11619%num)) (@Eref VarOrder.T (11618%num))).
Lemma satp_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11069%num) 64 (10445%num) 89104 90995 satp_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition misa_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Eref VarOrder.T (76672%num)) (@Eref VarOrder.T (76671%num))).
Lemma misa_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76597%num) 64 (76031%num) 19602 22820 misa_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition misa_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76597%num)).
Lemma misa_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76598%num) 64 (76031%num) 21580 22874 misa_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition misa_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12071%num)) (@Eref VarOrder.T (12070%num))).
Lemma misa_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11521%num) 64 (10445%num) 88878 90769 misa_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sie_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) (@Eref VarOrder.T (76675%num))).
Lemma sie_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76573%num) 64 (76031%num) 19514 22818 sie_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sie_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76573%num)).
Lemma sie_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76574%num) 64 (76031%num) 21592 22886 sie_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sie_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12065%num)) (@Eref VarOrder.T (12064%num))).
Lemma sie_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11515%num) 64 (10445%num) 88881 90772 sie_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sip_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Eref VarOrder.T (76674%num)) (@Eref VarOrder.T (76673%num))).
Lemma sip_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76575%num) 64 (76031%num) 19538 22819 sip_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sip_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76575%num)).
Lemma sip_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76576%num) 64 (76031%num) 21591 22885 sip_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sip_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12049%num)) (@Eref VarOrder.T (12048%num))).
Lemma sip_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11499%num) 64 (10445%num) 88889 90780 sip_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortIRQBindings.

Module CSRPortIRQStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition satp_zero (s : Store.t) :=
 Store.acc (76553%num) s = zeros 64 /\ Store.acc (76554%num) s = zeros 64 /\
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
 Store.acc (76597%num) s = zeros 64 /\ Store.acc (76598%num) s = zeros 64 /\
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
 Store.acc (76573%num) s = zeros 64 /\ Store.acc (76574%num) s = zeros 64 /\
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
 Store.acc (76575%num) s = zeros 64 /\ Store.acc (76576%num) s = zeros 64 /\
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
