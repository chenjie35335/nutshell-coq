From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutProof Require Import UpdatedNutCoreModel X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutUpdated Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortWrites CSRPortAdvance CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
Module CSRPortConfigWriteCones.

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
 lo_module_0_stmt_22079;
 lo_module_0_stmt_22601;
 lo_module_0_stmt_23247;
 lo_module_0_stmt_93624;
 lo_module_0_stmt_94251;
 lo_module_0_stmt_92773;
 lo_module_0_stmt_93094;
 lo_module_0_stmt_92437;
 lo_module_0_stmt_68269;
 lo_module_0_stmt_68276;
 lo_module_0_stmt_68283;
 lo_module_0_stmt_68290;
 lo_module_0_stmt_68297;
 lo_module_0_stmt_68259;
 lo_module_0_stmt_91069;
 lo_module_0_stmt_54965;
 lo_module_0_stmt_68260;
 lo_module_0_stmt_68298;
 lo_module_0_stmt_68299;
 lo_module_0_stmt_68300;
 lo_module_0_stmt_68301;
 lo_module_0_stmt_68302;
 lo_module_0_stmt_68303;
 lo_module_0_stmt_68304;
 lo_module_0_stmt_68305;
 lo_module_0_stmt_68306;
 lo_module_0_stmt_68307;
 lo_module_0_stmt_68308;
 lo_module_0_stmt_68309;
 lo_module_0_stmt_68310;
 lo_module_0_stmt_68311;
 lo_module_0_stmt_68312;
 lo_module_0_stmt_68313;
 lo_module_0_stmt_68314;
 lo_module_0_stmt_68315;
 lo_module_0_stmt_68316;
 lo_module_0_stmt_68317;
 lo_module_0_stmt_68318;
 lo_module_0_stmt_68319;
 lo_module_0_stmt_68320;
 lo_module_0_stmt_68321;
 lo_module_0_stmt_68322;
 lo_module_0_stmt_68323;
 lo_module_0_stmt_68324;
 lo_module_0_stmt_68325;
 lo_module_0_stmt_68326;
 lo_module_0_stmt_88569;
 lo_module_0_stmt_90520;
 lo_module_0_stmt_92013;
 lo_module_0_stmt_89488;
 lo_module_0_stmt_89489;
 lo_module_0_stmt_89490;
 lo_module_0_stmt_92126;
 lo_module_0_stmt_89167;
 lo_module_0_stmt_20190;
 lo_module_0_stmt_20191].
Definition pmpcfg3_widths : seq (VarOrder.T * nat) := [::
 ((9878%num), 64);
 ((9484%num), 64);
 ((8118%num), 64);
 ((8826%num), 64);
 ((76320%num), 64);
 ((10475%num), 64);
 ((12557%num), 64);
 ((37112%num), 64);
 ((37118%num), 64);
 ((37123%num), 64);
 ((37129%num), 64);
 ((37135%num), 64);
 ((37166%num), 64);
 ((11482%num), 64);
 ((10368%num), 64);
 ((79063%num), 64)].
Definition pmpcfg2_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22078;
 lo_module_0_stmt_22600;
 lo_module_0_stmt_23246;
 lo_module_0_stmt_93623;
 lo_module_0_stmt_94250;
 lo_module_0_stmt_92772;
 lo_module_0_stmt_93093;
 lo_module_0_stmt_92436;
 lo_module_0_stmt_68192;
 lo_module_0_stmt_68199;
 lo_module_0_stmt_68206;
 lo_module_0_stmt_68213;
 lo_module_0_stmt_68220;
 lo_module_0_stmt_68182;
 lo_module_0_stmt_91068;
 lo_module_0_stmt_54967;
 lo_module_0_stmt_68183;
 lo_module_0_stmt_68221;
 lo_module_0_stmt_68222;
 lo_module_0_stmt_68223;
 lo_module_0_stmt_68224;
 lo_module_0_stmt_68225;
 lo_module_0_stmt_68226;
 lo_module_0_stmt_68227;
 lo_module_0_stmt_68228;
 lo_module_0_stmt_68229;
 lo_module_0_stmt_68230;
 lo_module_0_stmt_68231;
 lo_module_0_stmt_68232;
 lo_module_0_stmt_68233;
 lo_module_0_stmt_68234;
 lo_module_0_stmt_68235;
 lo_module_0_stmt_68236;
 lo_module_0_stmt_68237;
 lo_module_0_stmt_68238;
 lo_module_0_stmt_68239;
 lo_module_0_stmt_68240;
 lo_module_0_stmt_68241;
 lo_module_0_stmt_68242;
 lo_module_0_stmt_68243;
 lo_module_0_stmt_68244;
 lo_module_0_stmt_68245;
 lo_module_0_stmt_68246;
 lo_module_0_stmt_68247;
 lo_module_0_stmt_68248;
 lo_module_0_stmt_68249;
 lo_module_0_stmt_88568;
 lo_module_0_stmt_90519;
 lo_module_0_stmt_92009;
 lo_module_0_stmt_89485;
 lo_module_0_stmt_89486;
 lo_module_0_stmt_89487;
 lo_module_0_stmt_92125;
 lo_module_0_stmt_89166;
 lo_module_0_stmt_19997;
 lo_module_0_stmt_19998].
Definition pmpcfg2_widths : seq (VarOrder.T * nat) := [::
 ((9879%num), 64);
 ((9486%num), 64);
 ((8120%num), 64);
 ((8827%num), 64);
 ((76321%num), 64);
 ((10478%num), 64);
 ((12558%num), 64);
 ((37183%num), 64);
 ((37189%num), 64);
 ((37194%num), 64);
 ((37200%num), 64);
 ((37206%num), 64);
 ((37237%num), 64);
 ((11484%num), 64);
 ((10369%num), 64);
 ((79208%num), 64)].
Definition stvec_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22470;
 lo_module_0_stmt_22799;
 lo_module_0_stmt_23445;
 lo_module_0_stmt_93822;
 lo_module_0_stmt_94449;
 lo_module_0_stmt_92971;
 lo_module_0_stmt_93292;
 lo_module_0_stmt_92635;
 lo_module_0_stmt_74366;
 lo_module_0_stmt_74373;
 lo_module_0_stmt_74380;
 lo_module_0_stmt_74387;
 lo_module_0_stmt_74394;
 lo_module_0_stmt_74356;
 lo_module_0_stmt_91267;
 lo_module_0_stmt_54800;
 lo_module_0_stmt_74357;
 lo_module_0_stmt_74395;
 lo_module_0_stmt_74396;
 lo_module_0_stmt_74397;
 lo_module_0_stmt_74398;
 lo_module_0_stmt_74399;
 lo_module_0_stmt_74400;
 lo_module_0_stmt_74401;
 lo_module_0_stmt_74402;
 lo_module_0_stmt_74403;
 lo_module_0_stmt_74404;
 lo_module_0_stmt_74405;
 lo_module_0_stmt_74406;
 lo_module_0_stmt_74407;
 lo_module_0_stmt_74408;
 lo_module_0_stmt_74409;
 lo_module_0_stmt_74410;
 lo_module_0_stmt_74411;
 lo_module_0_stmt_74412;
 lo_module_0_stmt_74413;
 lo_module_0_stmt_74414;
 lo_module_0_stmt_74415;
 lo_module_0_stmt_74416;
 lo_module_0_stmt_74417;
 lo_module_0_stmt_74418;
 lo_module_0_stmt_74419;
 lo_module_0_stmt_74420;
 lo_module_0_stmt_74421;
 lo_module_0_stmt_74422;
 lo_module_0_stmt_74423;
 lo_module_0_stmt_88767;
 lo_module_0_stmt_90718;
 lo_module_0_stmt_91969;
 lo_module_0_stmt_90082;
 lo_module_0_stmt_90083;
 lo_module_0_stmt_90084;
 lo_module_0_stmt_92324;
 lo_module_0_stmt_89365;
 lo_module_0_stmt_20018;
 lo_module_0_stmt_20019].
Definition stvec_widths : seq (VarOrder.T * nat) := [::
 ((9680%num), 64);
 ((9088%num), 64);
 ((7722%num), 64);
 ((8628%num), 64);
 ((76122%num), 64);
 ((10508%num), 64);
 ((12166%num), 64);
 ((31485%num), 64);
 ((31491%num), 64);
 ((31496%num), 64);
 ((31502%num), 64);
 ((31508%num), 64);
 ((31539%num), 64);
 ((11086%num), 64);
 ((10170%num), 64);
 ((79188%num), 64)].
Definition scounteren_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22471;
 lo_module_0_stmt_22800;
 lo_module_0_stmt_23446;
 lo_module_0_stmt_93823;
 lo_module_0_stmt_94450;
 lo_module_0_stmt_92972;
 lo_module_0_stmt_93293;
 lo_module_0_stmt_92636;
 lo_module_0_stmt_74443;
 lo_module_0_stmt_74450;
 lo_module_0_stmt_74457;
 lo_module_0_stmt_74464;
 lo_module_0_stmt_74471;
 lo_module_0_stmt_74433;
 lo_module_0_stmt_91268;
 lo_module_0_stmt_54798;
 lo_module_0_stmt_74434;
 lo_module_0_stmt_74472;
 lo_module_0_stmt_74473;
 lo_module_0_stmt_74474;
 lo_module_0_stmt_74475;
 lo_module_0_stmt_74476;
 lo_module_0_stmt_74477;
 lo_module_0_stmt_74478;
 lo_module_0_stmt_74479;
 lo_module_0_stmt_74480;
 lo_module_0_stmt_74481;
 lo_module_0_stmt_74482;
 lo_module_0_stmt_74483;
 lo_module_0_stmt_74484;
 lo_module_0_stmt_74485;
 lo_module_0_stmt_74486;
 lo_module_0_stmt_74487;
 lo_module_0_stmt_74488;
 lo_module_0_stmt_74489;
 lo_module_0_stmt_74490;
 lo_module_0_stmt_74491;
 lo_module_0_stmt_74492;
 lo_module_0_stmt_74493;
 lo_module_0_stmt_74494;
 lo_module_0_stmt_74495;
 lo_module_0_stmt_74496;
 lo_module_0_stmt_74497;
 lo_module_0_stmt_74498;
 lo_module_0_stmt_74499;
 lo_module_0_stmt_74500;
 lo_module_0_stmt_88768;
 lo_module_0_stmt_90719;
 lo_module_0_stmt_91961;
 lo_module_0_stmt_90085;
 lo_module_0_stmt_90086;
 lo_module_0_stmt_90087;
 lo_module_0_stmt_92325;
 lo_module_0_stmt_89366;
 lo_module_0_stmt_20239;
 lo_module_0_stmt_20240].
Definition scounteren_widths : seq (VarOrder.T * nat) := [::
 ((9679%num), 64);
 ((9086%num), 64);
 ((7720%num), 64);
 ((8627%num), 64);
 ((76121%num), 64);
 ((10514%num), 64);
 ((12165%num), 64);
 ((31414%num), 64);
 ((31420%num), 64);
 ((31425%num), 64);
 ((31431%num), 64);
 ((31437%num), 64);
 ((31468%num), 64);
 ((11084%num), 64);
 ((10169%num), 64);
 ((79015%num), 64)].
End CSRPortConfigWriteCones.

Module CSRPortConfigWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (7720%num); (7722%num); (8118%num); (8120%num); (8627%num); (8628%num); (8826%num); (8827%num);
 (9086%num); (9088%num); (9484%num); (9486%num); (9679%num); (9680%num); (9878%num); (9879%num);
 (10169%num); (10170%num); (10368%num); (10369%num); (10475%num); (10478%num); (10508%num); (10514%num);
 (11083%num); (11084%num); (11085%num); (11086%num); (11481%num); (11482%num); (11483%num); (11484%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (12165%num); (12166%num); (12557%num); (12558%num); (76027%num); (76121%num); (76122%num); (76320%num);
 (76321%num); (76537%num); (76539%num); (76541%num); (76543%num); (76545%num); (76546%num); (76547%num);
 (76548%num); (76549%num); (76551%num); (76553%num); (76555%num); (76557%num); (76559%num); (76561%num);
 (76562%num); (76563%num); (76565%num); (76566%num); (76567%num); (76569%num); (76571%num); (76573%num);
 (76577%num); (76579%num); (76581%num); (76583%num); (76585%num); (76587%num); (76589%num); (76591%num);
 (76593%num); (76595%num); (76597%num); (76640%num); (76642%num); (76644%num)].
Definition regs : seq VarOrder.T := [::
 (76545%num); (76546%num); (76547%num); (76548%num); (76561%num); (76562%num); (76565%num); (76566%num);
 (11481%num); (11483%num); (11085%num); (11083%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_54965; lo_module_0_stmt_68264; lo_module_0_stmt_68265; lo_module_0_stmt_68266; lo_module_0_stmt_55775; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320;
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
 lo_module_0_stmt_68267; lo_module_0_stmt_68268; lo_module_0_stmt_68269; lo_module_0_stmt_68271; lo_module_0_stmt_68272; lo_module_0_stmt_68273; lo_module_0_stmt_56986; lo_module_0_stmt_56987;
 lo_module_0_stmt_56988; lo_module_0_stmt_68274; lo_module_0_stmt_68275; lo_module_0_stmt_68276; lo_module_0_stmt_68278; lo_module_0_stmt_68279; lo_module_0_stmt_68280; lo_module_0_stmt_56996;
 lo_module_0_stmt_68281; lo_module_0_stmt_68282; lo_module_0_stmt_68283; lo_module_0_stmt_68285; lo_module_0_stmt_68286; lo_module_0_stmt_68287; lo_module_0_stmt_58204; lo_module_0_stmt_26409;
 lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417;
 lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425;
 lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433;
 lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_28721;
 lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729;
 lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737;
 lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745;
 lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_58205;
 lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_68288; lo_module_0_stmt_68289; lo_module_0_stmt_68290; lo_module_0_stmt_68292; lo_module_0_stmt_68293; lo_module_0_stmt_68294;
 lo_module_0_stmt_59415; lo_module_0_stmt_59416; lo_module_0_stmt_59417; lo_module_0_stmt_68295; lo_module_0_stmt_68296; lo_module_0_stmt_68297; lo_module_0_stmt_68253; lo_module_0_stmt_68254;
 lo_module_0_stmt_68255; lo_module_0_stmt_68257; lo_module_0_stmt_68256; lo_module_0_stmt_68258; lo_module_0_stmt_68259; lo_module_0_stmt_19931; lo_module_0_stmt_19717; lo_module_0_stmt_19771;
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
 lo_module_0_stmt_19941; lo_module_0_stmt_19942; lo_module_0_stmt_19757; lo_module_0_stmt_20187; lo_module_0_stmt_20188; lo_module_0_stmt_20189; lo_module_0_stmt_20190; lo_module_0_stmt_54967;
 lo_module_0_stmt_68187; lo_module_0_stmt_68188; lo_module_0_stmt_68189; lo_module_0_stmt_68190; lo_module_0_stmt_68191; lo_module_0_stmt_68192; lo_module_0_stmt_68194; lo_module_0_stmt_68195;
 lo_module_0_stmt_68196; lo_module_0_stmt_68197; lo_module_0_stmt_68198; lo_module_0_stmt_68199; lo_module_0_stmt_68201; lo_module_0_stmt_68202; lo_module_0_stmt_68203; lo_module_0_stmt_68204;
 lo_module_0_stmt_68205; lo_module_0_stmt_68206; lo_module_0_stmt_68208; lo_module_0_stmt_68209; lo_module_0_stmt_68210; lo_module_0_stmt_68211; lo_module_0_stmt_68212; lo_module_0_stmt_68213;
 lo_module_0_stmt_68215; lo_module_0_stmt_68216; lo_module_0_stmt_68217; lo_module_0_stmt_68218; lo_module_0_stmt_68219; lo_module_0_stmt_68220; lo_module_0_stmt_68176; lo_module_0_stmt_68177;
 lo_module_0_stmt_68178; lo_module_0_stmt_68180; lo_module_0_stmt_68179; lo_module_0_stmt_68181; lo_module_0_stmt_68182; lo_module_0_stmt_19755; lo_module_0_stmt_19994; lo_module_0_stmt_19995;
 lo_module_0_stmt_19996; lo_module_0_stmt_19997; lo_module_0_stmt_54800; lo_module_0_stmt_74361; lo_module_0_stmt_74362; lo_module_0_stmt_74363; lo_module_0_stmt_74364; lo_module_0_stmt_74365;
 lo_module_0_stmt_74366; lo_module_0_stmt_74368; lo_module_0_stmt_74369; lo_module_0_stmt_74370; lo_module_0_stmt_74371; lo_module_0_stmt_74372; lo_module_0_stmt_74373; lo_module_0_stmt_74375;
 lo_module_0_stmt_74376; lo_module_0_stmt_74377; lo_module_0_stmt_74378; lo_module_0_stmt_74379; lo_module_0_stmt_74380; lo_module_0_stmt_74382; lo_module_0_stmt_74383; lo_module_0_stmt_74384;
 lo_module_0_stmt_74385; lo_module_0_stmt_74386; lo_module_0_stmt_74387; lo_module_0_stmt_74389; lo_module_0_stmt_74390; lo_module_0_stmt_74391; lo_module_0_stmt_74392; lo_module_0_stmt_74393;
 lo_module_0_stmt_74394; lo_module_0_stmt_74350; lo_module_0_stmt_74351; lo_module_0_stmt_74352; lo_module_0_stmt_74354; lo_module_0_stmt_74353; lo_module_0_stmt_74355; lo_module_0_stmt_74356;
 lo_module_0_stmt_19679; lo_module_0_stmt_20015; lo_module_0_stmt_20016; lo_module_0_stmt_20017; lo_module_0_stmt_20018; lo_module_0_stmt_54798; lo_module_0_stmt_74438; lo_module_0_stmt_74439;
 lo_module_0_stmt_74440; lo_module_0_stmt_74441; lo_module_0_stmt_74442; lo_module_0_stmt_74443; lo_module_0_stmt_74445; lo_module_0_stmt_74446; lo_module_0_stmt_74447; lo_module_0_stmt_74448;
 lo_module_0_stmt_74449; lo_module_0_stmt_74450; lo_module_0_stmt_74452; lo_module_0_stmt_74453; lo_module_0_stmt_74454; lo_module_0_stmt_74455; lo_module_0_stmt_74456; lo_module_0_stmt_74457;
 lo_module_0_stmt_74459; lo_module_0_stmt_74460; lo_module_0_stmt_74461; lo_module_0_stmt_74462; lo_module_0_stmt_74463; lo_module_0_stmt_74464; lo_module_0_stmt_74466; lo_module_0_stmt_74467;
 lo_module_0_stmt_74468; lo_module_0_stmt_74469; lo_module_0_stmt_74470; lo_module_0_stmt_74471; lo_module_0_stmt_74427; lo_module_0_stmt_74428; lo_module_0_stmt_74429; lo_module_0_stmt_74431;
 lo_module_0_stmt_74430; lo_module_0_stmt_74432; lo_module_0_stmt_74433; lo_module_0_stmt_19681; lo_module_0_stmt_20236; lo_module_0_stmt_20237; lo_module_0_stmt_20238; lo_module_0_stmt_20239].
Definition positions : seq nat := [::
 54965; 68264; 68265; 68266; 55775; 28316; 28318; 28320;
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
 68267; 68268; 68269; 68271; 68272; 68273; 56986; 56987;
 56988; 68274; 68275; 68276; 68278; 68279; 68280; 56996;
 68281; 68282; 68283; 68285; 68286; 68287; 58204; 26409;
 26410; 26411; 26412; 26413; 26414; 26415; 26416; 26417;
 26418; 26419; 26420; 26421; 26422; 26423; 26424; 26425;
 26426; 26427; 26428; 26429; 26430; 26431; 26432; 26433;
 26434; 26435; 26436; 26437; 26438; 26439; 26440; 28721;
 28722; 28723; 28724; 28725; 28726; 28727; 28728; 28729;
 28730; 28731; 28732; 28733; 28734; 28735; 28736; 28737;
 28738; 28739; 28740; 28741; 28742; 28743; 28744; 28745;
 28746; 28747; 28748; 28749; 28750; 28751; 28752; 58205;
 58206; 58207; 68288; 68289; 68290; 68292; 68293; 68294;
 59415; 59416; 59417; 68295; 68296; 68297; 68253; 68254;
 68255; 68257; 68256; 68258; 68259; 19931; 19717; 19771;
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
 19941; 19942; 19757; 20187; 20188; 20189; 20190; 54967;
 68187; 68188; 68189; 68190; 68191; 68192; 68194; 68195;
 68196; 68197; 68198; 68199; 68201; 68202; 68203; 68204;
 68205; 68206; 68208; 68209; 68210; 68211; 68212; 68213;
 68215; 68216; 68217; 68218; 68219; 68220; 68176; 68177;
 68178; 68180; 68179; 68181; 68182; 19755; 19994; 19995;
 19996; 19997; 54800; 74361; 74362; 74363; 74364; 74365;
 74366; 74368; 74369; 74370; 74371; 74372; 74373; 74375;
 74376; 74377; 74378; 74379; 74380; 74382; 74383; 74384;
 74385; 74386; 74387; 74389; 74390; 74391; 74392; 74393;
 74394; 74350; 74351; 74352; 74354; 74353; 74355; 74356;
 19679; 20015; 20016; 20017; 20018; 54798; 74438; 74439;
 74440; 74441; 74442; 74443; 74445; 74446; 74447; 74448;
 74449; 74450; 74452; 74453; 74454; 74455; 74456; 74457;
 74459; 74460; 74461; 74462; 74463; 74464; 74466; 74467;
 74468; 74469; 74470; 74471; 74427; 74428; 74429; 74431;
 74430; 74432; 74433; 19681; 20236; 20237; 20238; 20239;
 22079; 22601; 23247; 93624; 94251; 92773; 93094; 92437;
 68269; 68276; 68283; 68290; 68297; 68259; 91069; 54965;
 68260; 68298; 68299; 68300; 68301; 68302; 68303; 68304;
 68305; 68306; 68307; 68308; 68309; 68310; 68311; 68312;
 68313; 68314; 68315; 68316; 68317; 68318; 68319; 68320;
 68321; 68322; 68323; 68324; 68325; 68326; 88569; 90520;
 92013; 89488; 89489; 89490; 92126; 89167; 20190; 20191;
 22078; 22600; 23246; 93623; 94250; 92772; 93093; 92436;
 68192; 68199; 68206; 68213; 68220; 68182; 91068; 54967;
 68183; 68221; 68222; 68223; 68224; 68225; 68226; 68227;
 68228; 68229; 68230; 68231; 68232; 68233; 68234; 68235;
 68236; 68237; 68238; 68239; 68240; 68241; 68242; 68243;
 68244; 68245; 68246; 68247; 68248; 68249; 88568; 90519;
 92009; 89485; 89486; 89487; 92125; 89166; 19997; 19998;
 22470; 22799; 23445; 93822; 94449; 92971; 93292; 92635;
 74366; 74373; 74380; 74387; 74394; 74356; 91267; 54800;
 74357; 74395; 74396; 74397; 74398; 74399; 74400; 74401;
 74402; 74403; 74404; 74405; 74406; 74407; 74408; 74409;
 74410; 74411; 74412; 74413; 74414; 74415; 74416; 74417;
 74418; 74419; 74420; 74421; 74422; 74423; 88767; 90718;
 91969; 90082; 90083; 90084; 92324; 89365; 20018; 20019;
 22471; 22800; 23446; 93823; 94450; 92972; 93293; 92636;
 74443; 74450; 74457; 74464; 74471; 74433; 91268; 54798;
 74434; 74472; 74473; 74474; 74475; 74476; 74477; 74478;
 74479; 74480; 74481; 74482; 74483; 74484; 74485; 74486;
 74487; 74488; 74489; 74490; 74491; 74492; 74493; 74494;
 74495; 74496; 74497; 74498; 74499; 74500; 88768; 90719;
 91961; 90085; 90086; 90087; 92325; 89366; 20239; 20240].
Definition statements := type_slice ++ CSRPortConfigWriteCones.pmpcfg3_slice ++ CSRPortConfigWriteCones.pmpcfg2_slice ++ CSRPortConfigWriteCones.stvec_slice ++ CSRPortConfigWriteCones.scounteren_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortConfigWriteCones.pmpcfg3_widths ++ CSRPortConfigWriteCones.pmpcfg2_widths ++ CSRPortConfigWriteCones.stvec_widths ++ CSRPortConfigWriteCones.scounteren_widths.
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
End CSRPortConfigWriteCertificate.

Module CSRPortConfigWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortConfigWriteCertificate.type_slice CSRPortConfigWriteCertificate.leaves CSRPortConfigWriteCertificate.required CSRPortConfigWriteCertificate.positions CSRPortConfigWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortConfigWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortConfigWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortConfigWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortConfigWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortConfigWriteCertificate.leaves te CSRPortConfigWriteCertificate.initial ->
 CSRPortConfigWriteCones.widths te CSRPortConfigWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortConfigWriteCertificate.type_slice CSRPortConfigWriteCertificate.leaves CSRPortConfigWriteCertificate.initial Nodes CSRPortConfigWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortConfigWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortConfigWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortConfigWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortConfigWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortConfigWriteCones.widths te CSRPortConfigWriteCertificate.required /\
 CSRPortConfigWriteCones.equations choices phase te s CSRPortConfigWriteCones.pmpcfg3_slice /\
 CSRPortConfigWriteCones.equations choices phase te s CSRPortConfigWriteCones.pmpcfg2_slice /\
 CSRPortConfigWriteCones.equations choices phase te s CSRPortConfigWriteCones.stvec_slice /\
 CSRPortConfigWriteCones.equations choices phase te s CSRPortConfigWriteCones.scounteren_slice.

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
 have All st : List.In st CSRPortConfigWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortConfigWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortConfigWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortConfigWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortConfigWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortConfigWriteCertificate.initial Frame).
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
End CSRPortConfigWriteEvaluation.

Module CSRPortConfigBindings.

Definition pmpcfg3_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76663%num))).
Lemma pmpcfg3_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76545%num) 64 (76031%num) 19639 22832 pmpcfg3_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg3_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76545%num)).
Lemma pmpcfg3_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76546%num) 64 (76031%num) 21606 22900 pmpcfg3_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg3_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12031%num)) (@Eref VarOrder.T (12030%num))).
Lemma pmpcfg3_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11481%num) 64 (10445%num) 88898 90789 pmpcfg3_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg2_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76664%num))).
Lemma pmpcfg2_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76547%num) 64 (76031%num) 19638 22831 pmpcfg2_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg2_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76547%num)).
Lemma pmpcfg2_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76548%num) 64 (76031%num) 21605 22899 pmpcfg2_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpcfg2_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12033%num)) (@Eref VarOrder.T (12032%num))).
Lemma pmpcfg2_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11483%num) 64 (10445%num) 88897 90788 pmpcfg2_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stvec_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76658%num))).
Lemma stvec_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76561%num) 64 (76031%num) 19645 22837 stvec_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stvec_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76561%num)).
Lemma stvec_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76562%num) 64 (76031%num) 21598 22892 stvec_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition stvec_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11635%num)) (@Eref VarOrder.T (11634%num))).
Lemma stvec_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11085%num) 64 (10445%num) 89096 90987 stvec_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition scounteren_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76030%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76652%num))).
Lemma scounteren_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76565%num) 64 (76031%num) 19651 22843 scounteren_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition scounteren_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76565%num)).
Lemma scounteren_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76566%num) 64 (76031%num) 21596 22890 scounteren_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition scounteren_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11633%num)) (@Eref VarOrder.T (11632%num))).
Lemma scounteren_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11083%num) 64 (10445%num) 89097 90988 scounteren_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortConfigBindings.

Module GroupWrites.
Import CSRPortData.CSRPortData CSRPortConfigWriteCones CSRPortWrites.CSRPortWrites.
(* The reference effect is selected from six masked write ports by the
   generated decode tree. None means the old register value is selected. *)
Definition pmpcfg3_write (s : Store.t) : option bits :=
 let e37138 := choose s (37104%num) (Some (Store.acc (37166%num) s)) None in
 let e37137 := choose s (30706%num) e37138 None in
 let e37136 := choose s (30666%num) e37137 None in
 let e37130 := choose s (30588%num) e37136 None in
 let e37134 := choose s (29019%num) (Some (Store.acc (37135%num) s)) e37130 in
 let e37133 := choose s (28545%num) e37134 e37130 in
 let e37132 := choose s (28538%num) e37133 e37130 in
 let e37131 := choose s (28500%num) e37132 e37130 in
 let e37124 := choose s (28418%num) e37131 e37130 in
 let e37128 := choose s (26849%num) (Some (Store.acc (37129%num) s)) e37124 in
 let e37127 := choose s (26375%num) e37128 e37124 in
 let e37126 := choose s (26368%num) e37127 e37124 in
 let e37125 := choose s (26329%num) e37126 e37124 in
 let e37119 := choose s (26247%num) e37125 e37124 in
 let e37122 := choose s (24644%num) (Some (Store.acc (37123%num) s)) e37119 in
 let e37121 := choose s (24168%num) e37122 e37119 in
 let e37120 := choose s (24129%num) e37121 e37119 in
 let e37113 := choose s (24051%num) e37120 e37119 in
 let e37117 := choose s (22482%num) (Some (Store.acc (37118%num) s)) e37113 in
 let e37116 := choose s (22008%num) e37117 e37113 in
 let e37115 := choose s (22003%num) e37116 e37113 in
 let e37114 := choose s (21965%num) e37115 e37113 in
 let e37107 := choose s (21887%num) e37114 e37113 in
 let e37111 := choose s (20150%num) (Some (Store.acc (37112%num) s)) e37107 in
 let e37110 := choose s (19676%num) e37111 e37107 in
 let e37109 := choose s (19670%num) e37110 e37107 in
 let e37108 := choose s (19631%num) e37109 e37107 in
 let e37106 := choose s (19553%num) e37108 e37107 in
 let e37105 := choose s (11610%num) e37106 None in
 e37105.
Lemma pmpcfg3_paths choices phase te s prior recent :
 equations choices phase te s pmpcfg3_slice -> widths te pmpcfg3_widths ->
 TE.vtyp (76545%num) te = Fuint 64 -> TE.vtyp (76546%num) te = Fuint 64 ->
 TE.vtyp (11481%num) te = Fuint 64 ->
 related prior recent s (76545%num) (76546%num) (11481%num) (79064%num) (79063%num) ->
 aligns prior s (79064%num) (79063%num) (pmpcfg3_write s) ->
 Store.acc (9966%num) s = [::true] /\
 wire te s (12031%num) (zeros 64) /\
 wire te s (12030%num) (Store.acc (76546%num) s) /\
 wire te s (76663%num) (choose s (79064%num) (Store.acc (79063%num) s) (Store.acc (76545%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76545 : wire te s (76545%num) (Store.acc (76545%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76546 : wire te s (76546%num) (resolve (pending prior (79064%num) (79063%num)) old) := conj Td Delay.
 have H11481 : wire te s (11481%num) old := conj Tr Ref.
 destruct T as [T9878 T].
 destruct T as [T9484 T].
 destruct T as [T8118 T].
 destruct T as [T8826 T].
 destruct T as [T76320 T].
 destruct T as [T10475 T].
 destruct T as [T12557 T].
 destruct T as [T37112 T].
 destruct T as [T37118 T].
 destruct T as [T37123 T].
 destruct T as [T37129 T].
 destruct T as [T37135 T].
 destruct T as [T37166 T].
 destruct T as [T11482 T].
 destruct T as [T10368 T].
 destruct T as [T79063 T].
 destruct E as [E76891 E].
 destruct E as [E76320 E].
 destruct E as [E8826 E].
 destruct E as [E8117 E].
 destruct E as [E8118 E].
 destruct E as [E9483 E].
 destruct E as [E9484 E].
 destruct E as [E9878 E].
 destruct E as [E37112 E].
 destruct E as [E37118 E].
 destruct E as [E37123 E].
 destruct E as [E37129 E].
 destruct E as [E37135 E].
 destruct E as [E37166 E].
 destruct E as [E11482 E].
 destruct E as [E21304 E].
 destruct E as [E37138 E].
 destruct E as [E37137 E].
 destruct E as [E37136 E].
 destruct E as [E37130 E].
 destruct E as [E37134 E].
 destruct E as [E37133 E].
 destruct E as [E37132 E].
 destruct E as [E37131 E].
 destruct E as [E37124 E].
 destruct E as [E37128 E].
 destruct E as [E37127 E].
 destruct E as [E37126 E].
 destruct E as [E37125 E].
 destruct E as [E37119 E].
 destruct E as [E37122 E].
 destruct E as [E37121 E].
 destruct E as [E37120 E].
 destruct E as [E37113 E].
 destruct E as [E37117 E].
 destruct E as [E37116 E].
 destruct E as [E37115 E].
 destruct E as [E37114 E].
 destruct E as [E37107 E].
 destruct E as [E37111 E].
 destruct E as [E37110 E].
 destruct E as [E37109 E].
 destruct E as [E37108 E].
 destruct E as [E37106 E].
 destruct E as [E37105 E].
 destruct E as [E13744 E].
 destruct E as [E12557 E].
 destruct E as [E10475 E].
 destruct E as [E9966 E].
 destruct E as [E13446 E].
 destruct E as [E13445 E].
 destruct E as [E12031 E].
 destruct E as [E10368 E].
 destruct E as [E12030 E].
 destruct E as [E79063 E].
 destruct E as [E76663 E].
 have H76891 := alias choices phase te s (76891%num) (76546%num) _ E76891 H76546.
 have H76320 := connect choices phase te s (76320%num) (76891%num) _ E76320 T76320 H76891.
 have H8826 := connect choices phase te s (8826%num) (76320%num) _ E8826 T8826 H76320.
 have H8117 := alias choices phase te s (8117%num) (8826%num) _ E8117 H8826.
 have H8118 := connect choices phase te s (8118%num) (8117%num) _ E8118 T8118 H8117.
 have H9483 := alias choices phase te s (9483%num) (8118%num) _ E9483 H8118.
 have H9484 := connect choices phase te s (9484%num) (9483%num) _ E9484 T9484 H9483.
 have H9878 := connect choices phase te s (9878%num) (9484%num) _ E9878 T9878 H9484.
 have H37112 := leaf choices phase te s (37112%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37160%num)) (@Eref VarOrder.T (37159%num))) E37112 T37112.
 have H37118 := leaf choices phase te s (37118%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37155%num)) (@Eref VarOrder.T (37154%num))) E37118 T37118.
 have H37123 := leaf choices phase te s (37123%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37150%num)) (@Eref VarOrder.T (37149%num))) E37123 T37123.
 have H37129 := leaf choices phase te s (37129%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37145%num)) (@Eref VarOrder.T (37144%num))) E37129 T37129.
 have H37135 := leaf choices phase te s (37135%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37140%num)) (@Eref VarOrder.T (37139%num))) E37135 T37135.
 have H37166 := leaf choices phase te s (37166%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37168%num)) (@Eref VarOrder.T (37167%num))) E37166 T37166.
 have H11482 := connect choices phase te s (11482%num) (11481%num) _ E11482 T11482 H11481.
 have H21304 := alias choices phase te s (21304%num) (11482%num) _ E21304 H11482.
 pose e37138 := choose s (37104%num) (Some (Store.acc (37166%num) s)) None.
 have H37138 := branch choices phase te s (37138%num) (37104%num) (37166%num) (21304%num) (Some (Store.acc (37166%num) s)) None old E37138 H37166 H21304.
 pose e37137 := choose s (30706%num) e37138 None.
 have H37137 := branch choices phase te s (37137%num) (30706%num) (37138%num) (21304%num) e37138 None old E37137 H37138 H21304.
 pose e37136 := choose s (30666%num) e37137 None.
 have H37136 := branch choices phase te s (37136%num) (30666%num) (37137%num) (21304%num) e37137 None old E37136 H37137 H21304.
 pose e37130 := choose s (30588%num) e37136 None.
 have H37130 := branch choices phase te s (37130%num) (30588%num) (37136%num) (21304%num) e37136 None old E37130 H37136 H21304.
 pose e37134 := choose s (29019%num) (Some (Store.acc (37135%num) s)) e37130.
 have H37134 := branch choices phase te s (37134%num) (29019%num) (37135%num) (37130%num) (Some (Store.acc (37135%num) s)) e37130 old E37134 H37135 H37130.
 pose e37133 := choose s (28545%num) e37134 e37130.
 have H37133 := branch choices phase te s (37133%num) (28545%num) (37134%num) (37130%num) e37134 e37130 old E37133 H37134 H37130.
 pose e37132 := choose s (28538%num) e37133 e37130.
 have H37132 := branch choices phase te s (37132%num) (28538%num) (37133%num) (37130%num) e37133 e37130 old E37132 H37133 H37130.
 pose e37131 := choose s (28500%num) e37132 e37130.
 have H37131 := branch choices phase te s (37131%num) (28500%num) (37132%num) (37130%num) e37132 e37130 old E37131 H37132 H37130.
 pose e37124 := choose s (28418%num) e37131 e37130.
 have H37124 := branch choices phase te s (37124%num) (28418%num) (37131%num) (37130%num) e37131 e37130 old E37124 H37131 H37130.
 pose e37128 := choose s (26849%num) (Some (Store.acc (37129%num) s)) e37124.
 have H37128 := branch choices phase te s (37128%num) (26849%num) (37129%num) (37124%num) (Some (Store.acc (37129%num) s)) e37124 old E37128 H37129 H37124.
 pose e37127 := choose s (26375%num) e37128 e37124.
 have H37127 := branch choices phase te s (37127%num) (26375%num) (37128%num) (37124%num) e37128 e37124 old E37127 H37128 H37124.
 pose e37126 := choose s (26368%num) e37127 e37124.
 have H37126 := branch choices phase te s (37126%num) (26368%num) (37127%num) (37124%num) e37127 e37124 old E37126 H37127 H37124.
 pose e37125 := choose s (26329%num) e37126 e37124.
 have H37125 := branch choices phase te s (37125%num) (26329%num) (37126%num) (37124%num) e37126 e37124 old E37125 H37126 H37124.
 pose e37119 := choose s (26247%num) e37125 e37124.
 have H37119 := branch choices phase te s (37119%num) (26247%num) (37125%num) (37124%num) e37125 e37124 old E37119 H37125 H37124.
 pose e37122 := choose s (24644%num) (Some (Store.acc (37123%num) s)) e37119.
 have H37122 := branch choices phase te s (37122%num) (24644%num) (37123%num) (37119%num) (Some (Store.acc (37123%num) s)) e37119 old E37122 H37123 H37119.
 pose e37121 := choose s (24168%num) e37122 e37119.
 have H37121 := branch choices phase te s (37121%num) (24168%num) (37122%num) (37119%num) e37122 e37119 old E37121 H37122 H37119.
 pose e37120 := choose s (24129%num) e37121 e37119.
 have H37120 := branch choices phase te s (37120%num) (24129%num) (37121%num) (37119%num) e37121 e37119 old E37120 H37121 H37119.
 pose e37113 := choose s (24051%num) e37120 e37119.
 have H37113 := branch choices phase te s (37113%num) (24051%num) (37120%num) (37119%num) e37120 e37119 old E37113 H37120 H37119.
 pose e37117 := choose s (22482%num) (Some (Store.acc (37118%num) s)) e37113.
 have H37117 := branch choices phase te s (37117%num) (22482%num) (37118%num) (37113%num) (Some (Store.acc (37118%num) s)) e37113 old E37117 H37118 H37113.
 pose e37116 := choose s (22008%num) e37117 e37113.
 have H37116 := branch choices phase te s (37116%num) (22008%num) (37117%num) (37113%num) e37117 e37113 old E37116 H37117 H37113.
 pose e37115 := choose s (22003%num) e37116 e37113.
 have H37115 := branch choices phase te s (37115%num) (22003%num) (37116%num) (37113%num) e37116 e37113 old E37115 H37116 H37113.
 pose e37114 := choose s (21965%num) e37115 e37113.
 have H37114 := branch choices phase te s (37114%num) (21965%num) (37115%num) (37113%num) e37115 e37113 old E37114 H37115 H37113.
 pose e37107 := choose s (21887%num) e37114 e37113.
 have H37107 := branch choices phase te s (37107%num) (21887%num) (37114%num) (37113%num) e37114 e37113 old E37107 H37114 H37113.
 pose e37111 := choose s (20150%num) (Some (Store.acc (37112%num) s)) e37107.
 have H37111 := branch choices phase te s (37111%num) (20150%num) (37112%num) (37107%num) (Some (Store.acc (37112%num) s)) e37107 old E37111 H37112 H37107.
 pose e37110 := choose s (19676%num) e37111 e37107.
 have H37110 := branch choices phase te s (37110%num) (19676%num) (37111%num) (37107%num) e37111 e37107 old E37110 H37111 H37107.
 pose e37109 := choose s (19670%num) e37110 e37107.
 have H37109 := branch choices phase te s (37109%num) (19670%num) (37110%num) (37107%num) e37110 e37107 old E37109 H37110 H37107.
 pose e37108 := choose s (19631%num) e37109 e37107.
 have H37108 := branch choices phase te s (37108%num) (19631%num) (37109%num) (37107%num) e37109 e37107 old E37108 H37109 H37107.
 pose e37106 := choose s (19553%num) e37108 e37107.
 have H37106 := branch choices phase te s (37106%num) (19553%num) (37108%num) (37107%num) e37108 e37107 old E37106 H37108 H37107.
 pose e37105 := choose s (11610%num) e37106 None.
 have H37105 := branch choices phase te s (37105%num) (11610%num) (37106%num) (21304%num) e37106 None old E37105 H37106 H21304.
 change (wire te s (37105%num) (resolve (pmpcfg3_write s) old)) in H37105.
 rewrite -Match in H37105.
 have H13744 := alias choices phase te s (13744%num) (37105%num) _ E13744 H37105.
 have H12557 := connect choices phase te s (12557%num) (13744%num) _ E12557 T12557 H13744.
 have H10475 := connect choices phase te s (10475%num) (12557%num) _ E10475 T10475 H12557.
 have H9966 := compare choices phase te s (9966%num) (9878%num) (10475%num) _ _ E9966 H9878 H10475 Logic.eq_refl.
 have H13446 : wire te s (13446%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13446%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13446 Logic.eq_refl.
 have H13445 := alias choices phase te s (13445%num) (13446%num) _ E13445 H13446.
 have H12031 := alias choices phase te s (12031%num) (13445%num) _ E12031 H13445.
 have H10368 := connect choices phase te s (10368%num) (9878%num) _ E10368 T10368 H9878.
 have H12030 := select choices phase te s (12030%num) (10430%num) (10368%num) (12557%num) _ _ E12030 H10368 H12557.
 have H79063 := leaf choices phase te s (79063%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79066%num)) (@Eref VarOrder.T (79065%num))) E79063 T79063.
 have H76663 := select choices phase te s (76663%num) (79064%num) (79063%num) (76545%num) _ _ E76663 H79063 H76545.
 split; first exact H9966. split; first exact H12031. split; last exact H76663.
 destruct H12030 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition pmpcfg2_write (s : Store.t) : option bits :=
 let e37209 := choose s (37175%num) (Some (Store.acc (37237%num) s)) None in
 let e37208 := choose s (30706%num) e37209 None in
 let e37207 := choose s (30666%num) e37208 None in
 let e37201 := choose s (30588%num) e37207 None in
 let e37205 := choose s (29024%num) (Some (Store.acc (37206%num) s)) e37201 in
 let e37204 := choose s (28545%num) e37205 e37201 in
 let e37203 := choose s (28538%num) e37204 e37201 in
 let e37202 := choose s (28500%num) e37203 e37201 in
 let e37195 := choose s (28418%num) e37202 e37201 in
 let e37199 := choose s (26854%num) (Some (Store.acc (37200%num) s)) e37195 in
 let e37198 := choose s (26375%num) e37199 e37195 in
 let e37197 := choose s (26368%num) e37198 e37195 in
 let e37196 := choose s (26329%num) e37197 e37195 in
 let e37190 := choose s (26247%num) e37196 e37195 in
 let e37193 := choose s (24649%num) (Some (Store.acc (37194%num) s)) e37190 in
 let e37192 := choose s (24168%num) e37193 e37190 in
 let e37191 := choose s (24129%num) e37192 e37190 in
 let e37184 := choose s (24051%num) e37191 e37190 in
 let e37188 := choose s (22487%num) (Some (Store.acc (37189%num) s)) e37184 in
 let e37187 := choose s (22008%num) e37188 e37184 in
 let e37186 := choose s (22003%num) e37187 e37184 in
 let e37185 := choose s (21965%num) e37186 e37184 in
 let e37178 := choose s (21887%num) e37185 e37184 in
 let e37182 := choose s (20155%num) (Some (Store.acc (37183%num) s)) e37178 in
 let e37181 := choose s (19676%num) e37182 e37178 in
 let e37180 := choose s (19670%num) e37181 e37178 in
 let e37179 := choose s (19631%num) e37180 e37178 in
 let e37177 := choose s (19553%num) e37179 e37178 in
 let e37176 := choose s (11610%num) e37177 None in
 e37176.
Lemma pmpcfg2_paths choices phase te s prior recent :
 equations choices phase te s pmpcfg2_slice -> widths te pmpcfg2_widths ->
 TE.vtyp (76547%num) te = Fuint 64 -> TE.vtyp (76548%num) te = Fuint 64 ->
 TE.vtyp (11483%num) te = Fuint 64 ->
 related prior recent s (76547%num) (76548%num) (11483%num) (79209%num) (79208%num) ->
 aligns prior s (79209%num) (79208%num) (pmpcfg2_write s) ->
 Store.acc (9968%num) s = [::true] /\
 wire te s (12033%num) (zeros 64) /\
 wire te s (12032%num) (Store.acc (76548%num) s) /\
 wire te s (76664%num) (choose s (79209%num) (Store.acc (79208%num) s) (Store.acc (76547%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76547 : wire te s (76547%num) (Store.acc (76547%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76548 : wire te s (76548%num) (resolve (pending prior (79209%num) (79208%num)) old) := conj Td Delay.
 have H11483 : wire te s (11483%num) old := conj Tr Ref.
 destruct T as [T9879 T].
 destruct T as [T9486 T].
 destruct T as [T8120 T].
 destruct T as [T8827 T].
 destruct T as [T76321 T].
 destruct T as [T10478 T].
 destruct T as [T12558 T].
 destruct T as [T37183 T].
 destruct T as [T37189 T].
 destruct T as [T37194 T].
 destruct T as [T37200 T].
 destruct T as [T37206 T].
 destruct T as [T37237 T].
 destruct T as [T11484 T].
 destruct T as [T10369 T].
 destruct T as [T79208 T].
 destruct E as [E76892 E].
 destruct E as [E76321 E].
 destruct E as [E8827 E].
 destruct E as [E8119 E].
 destruct E as [E8120 E].
 destruct E as [E9485 E].
 destruct E as [E9486 E].
 destruct E as [E9879 E].
 destruct E as [E37183 E].
 destruct E as [E37189 E].
 destruct E as [E37194 E].
 destruct E as [E37200 E].
 destruct E as [E37206 E].
 destruct E as [E37237 E].
 destruct E as [E11484 E].
 destruct E as [E21307 E].
 destruct E as [E37209 E].
 destruct E as [E37208 E].
 destruct E as [E37207 E].
 destruct E as [E37201 E].
 destruct E as [E37205 E].
 destruct E as [E37204 E].
 destruct E as [E37203 E].
 destruct E as [E37202 E].
 destruct E as [E37195 E].
 destruct E as [E37199 E].
 destruct E as [E37198 E].
 destruct E as [E37197 E].
 destruct E as [E37196 E].
 destruct E as [E37190 E].
 destruct E as [E37193 E].
 destruct E as [E37192 E].
 destruct E as [E37191 E].
 destruct E as [E37184 E].
 destruct E as [E37188 E].
 destruct E as [E37187 E].
 destruct E as [E37186 E].
 destruct E as [E37185 E].
 destruct E as [E37178 E].
 destruct E as [E37182 E].
 destruct E as [E37181 E].
 destruct E as [E37180 E].
 destruct E as [E37179 E].
 destruct E as [E37177 E].
 destruct E as [E37176 E].
 destruct E as [E13745 E].
 destruct E as [E12558 E].
 destruct E as [E10478 E].
 destruct E as [E9968 E].
 destruct E as [E13448 E].
 destruct E as [E13447 E].
 destruct E as [E12033 E].
 destruct E as [E10369 E].
 destruct E as [E12032 E].
 destruct E as [E79208 E].
 destruct E as [E76664 E].
 have H76892 := alias choices phase te s (76892%num) (76548%num) _ E76892 H76548.
 have H76321 := connect choices phase te s (76321%num) (76892%num) _ E76321 T76321 H76892.
 have H8827 := connect choices phase te s (8827%num) (76321%num) _ E8827 T8827 H76321.
 have H8119 := alias choices phase te s (8119%num) (8827%num) _ E8119 H8827.
 have H8120 := connect choices phase te s (8120%num) (8119%num) _ E8120 T8120 H8119.
 have H9485 := alias choices phase te s (9485%num) (8120%num) _ E9485 H8120.
 have H9486 := connect choices phase te s (9486%num) (9485%num) _ E9486 T9486 H9485.
 have H9879 := connect choices phase te s (9879%num) (9486%num) _ E9879 T9879 H9486.
 have H37183 := leaf choices phase te s (37183%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37231%num)) (@Eref VarOrder.T (37230%num))) E37183 T37183.
 have H37189 := leaf choices phase te s (37189%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37226%num)) (@Eref VarOrder.T (37225%num))) E37189 T37189.
 have H37194 := leaf choices phase te s (37194%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37221%num)) (@Eref VarOrder.T (37220%num))) E37194 T37194.
 have H37200 := leaf choices phase te s (37200%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37216%num)) (@Eref VarOrder.T (37215%num))) E37200 T37200.
 have H37206 := leaf choices phase te s (37206%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37211%num)) (@Eref VarOrder.T (37210%num))) E37206 T37206.
 have H37237 := leaf choices phase te s (37237%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (37239%num)) (@Eref VarOrder.T (37238%num))) E37237 T37237.
 have H11484 := connect choices phase te s (11484%num) (11483%num) _ E11484 T11484 H11483.
 have H21307 := alias choices phase te s (21307%num) (11484%num) _ E21307 H11484.
 pose e37209 := choose s (37175%num) (Some (Store.acc (37237%num) s)) None.
 have H37209 := branch choices phase te s (37209%num) (37175%num) (37237%num) (21307%num) (Some (Store.acc (37237%num) s)) None old E37209 H37237 H21307.
 pose e37208 := choose s (30706%num) e37209 None.
 have H37208 := branch choices phase te s (37208%num) (30706%num) (37209%num) (21307%num) e37209 None old E37208 H37209 H21307.
 pose e37207 := choose s (30666%num) e37208 None.
 have H37207 := branch choices phase te s (37207%num) (30666%num) (37208%num) (21307%num) e37208 None old E37207 H37208 H21307.
 pose e37201 := choose s (30588%num) e37207 None.
 have H37201 := branch choices phase te s (37201%num) (30588%num) (37207%num) (21307%num) e37207 None old E37201 H37207 H21307.
 pose e37205 := choose s (29024%num) (Some (Store.acc (37206%num) s)) e37201.
 have H37205 := branch choices phase te s (37205%num) (29024%num) (37206%num) (37201%num) (Some (Store.acc (37206%num) s)) e37201 old E37205 H37206 H37201.
 pose e37204 := choose s (28545%num) e37205 e37201.
 have H37204 := branch choices phase te s (37204%num) (28545%num) (37205%num) (37201%num) e37205 e37201 old E37204 H37205 H37201.
 pose e37203 := choose s (28538%num) e37204 e37201.
 have H37203 := branch choices phase te s (37203%num) (28538%num) (37204%num) (37201%num) e37204 e37201 old E37203 H37204 H37201.
 pose e37202 := choose s (28500%num) e37203 e37201.
 have H37202 := branch choices phase te s (37202%num) (28500%num) (37203%num) (37201%num) e37203 e37201 old E37202 H37203 H37201.
 pose e37195 := choose s (28418%num) e37202 e37201.
 have H37195 := branch choices phase te s (37195%num) (28418%num) (37202%num) (37201%num) e37202 e37201 old E37195 H37202 H37201.
 pose e37199 := choose s (26854%num) (Some (Store.acc (37200%num) s)) e37195.
 have H37199 := branch choices phase te s (37199%num) (26854%num) (37200%num) (37195%num) (Some (Store.acc (37200%num) s)) e37195 old E37199 H37200 H37195.
 pose e37198 := choose s (26375%num) e37199 e37195.
 have H37198 := branch choices phase te s (37198%num) (26375%num) (37199%num) (37195%num) e37199 e37195 old E37198 H37199 H37195.
 pose e37197 := choose s (26368%num) e37198 e37195.
 have H37197 := branch choices phase te s (37197%num) (26368%num) (37198%num) (37195%num) e37198 e37195 old E37197 H37198 H37195.
 pose e37196 := choose s (26329%num) e37197 e37195.
 have H37196 := branch choices phase te s (37196%num) (26329%num) (37197%num) (37195%num) e37197 e37195 old E37196 H37197 H37195.
 pose e37190 := choose s (26247%num) e37196 e37195.
 have H37190 := branch choices phase te s (37190%num) (26247%num) (37196%num) (37195%num) e37196 e37195 old E37190 H37196 H37195.
 pose e37193 := choose s (24649%num) (Some (Store.acc (37194%num) s)) e37190.
 have H37193 := branch choices phase te s (37193%num) (24649%num) (37194%num) (37190%num) (Some (Store.acc (37194%num) s)) e37190 old E37193 H37194 H37190.
 pose e37192 := choose s (24168%num) e37193 e37190.
 have H37192 := branch choices phase te s (37192%num) (24168%num) (37193%num) (37190%num) e37193 e37190 old E37192 H37193 H37190.
 pose e37191 := choose s (24129%num) e37192 e37190.
 have H37191 := branch choices phase te s (37191%num) (24129%num) (37192%num) (37190%num) e37192 e37190 old E37191 H37192 H37190.
 pose e37184 := choose s (24051%num) e37191 e37190.
 have H37184 := branch choices phase te s (37184%num) (24051%num) (37191%num) (37190%num) e37191 e37190 old E37184 H37191 H37190.
 pose e37188 := choose s (22487%num) (Some (Store.acc (37189%num) s)) e37184.
 have H37188 := branch choices phase te s (37188%num) (22487%num) (37189%num) (37184%num) (Some (Store.acc (37189%num) s)) e37184 old E37188 H37189 H37184.
 pose e37187 := choose s (22008%num) e37188 e37184.
 have H37187 := branch choices phase te s (37187%num) (22008%num) (37188%num) (37184%num) e37188 e37184 old E37187 H37188 H37184.
 pose e37186 := choose s (22003%num) e37187 e37184.
 have H37186 := branch choices phase te s (37186%num) (22003%num) (37187%num) (37184%num) e37187 e37184 old E37186 H37187 H37184.
 pose e37185 := choose s (21965%num) e37186 e37184.
 have H37185 := branch choices phase te s (37185%num) (21965%num) (37186%num) (37184%num) e37186 e37184 old E37185 H37186 H37184.
 pose e37178 := choose s (21887%num) e37185 e37184.
 have H37178 := branch choices phase te s (37178%num) (21887%num) (37185%num) (37184%num) e37185 e37184 old E37178 H37185 H37184.
 pose e37182 := choose s (20155%num) (Some (Store.acc (37183%num) s)) e37178.
 have H37182 := branch choices phase te s (37182%num) (20155%num) (37183%num) (37178%num) (Some (Store.acc (37183%num) s)) e37178 old E37182 H37183 H37178.
 pose e37181 := choose s (19676%num) e37182 e37178.
 have H37181 := branch choices phase te s (37181%num) (19676%num) (37182%num) (37178%num) e37182 e37178 old E37181 H37182 H37178.
 pose e37180 := choose s (19670%num) e37181 e37178.
 have H37180 := branch choices phase te s (37180%num) (19670%num) (37181%num) (37178%num) e37181 e37178 old E37180 H37181 H37178.
 pose e37179 := choose s (19631%num) e37180 e37178.
 have H37179 := branch choices phase te s (37179%num) (19631%num) (37180%num) (37178%num) e37180 e37178 old E37179 H37180 H37178.
 pose e37177 := choose s (19553%num) e37179 e37178.
 have H37177 := branch choices phase te s (37177%num) (19553%num) (37179%num) (37178%num) e37179 e37178 old E37177 H37179 H37178.
 pose e37176 := choose s (11610%num) e37177 None.
 have H37176 := branch choices phase te s (37176%num) (11610%num) (37177%num) (21307%num) e37177 None old E37176 H37177 H21307.
 change (wire te s (37176%num) (resolve (pmpcfg2_write s) old)) in H37176.
 rewrite -Match in H37176.
 have H13745 := alias choices phase te s (13745%num) (37176%num) _ E13745 H37176.
 have H12558 := connect choices phase te s (12558%num) (13745%num) _ E12558 T12558 H13745.
 have H10478 := connect choices phase te s (10478%num) (12558%num) _ E10478 T10478 H12558.
 have H9968 := compare choices phase te s (9968%num) (9879%num) (10478%num) _ _ E9968 H9879 H10478 Logic.eq_refl.
 have H13448 : wire te s (13448%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13448%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13448 Logic.eq_refl.
 have H13447 := alias choices phase te s (13447%num) (13448%num) _ E13447 H13448.
 have H12033 := alias choices phase te s (12033%num) (13447%num) _ E12033 H13447.
 have H10369 := connect choices phase te s (10369%num) (9879%num) _ E10369 T10369 H9879.
 have H12032 := select choices phase te s (12032%num) (10430%num) (10369%num) (12558%num) _ _ E12032 H10369 H12558.
 have H79208 := leaf choices phase te s (79208%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79211%num)) (@Eref VarOrder.T (79210%num))) E79208 T79208.
 have H76664 := select choices phase te s (76664%num) (79209%num) (79208%num) (76547%num) _ _ E76664 H79208 H76547.
 split; first exact H9968. split; first exact H12033. split; last exact H76664.
 destruct H12032 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition stvec_write (s : Store.t) : option bits :=
 let e31511 := choose s (31477%num) (Some (Store.acc (31539%num) s)) None in
 let e31510 := choose s (30706%num) e31511 None in
 let e31509 := choose s (30666%num) e31510 None in
 let e31503 := choose s (30588%num) e31509 None in
 let e31507 := choose s (28606%num) (Some (Store.acc (31508%num) s)) e31503 in
 let e31506 := choose s (28545%num) e31507 e31503 in
 let e31505 := choose s (28538%num) e31506 e31503 in
 let e31504 := choose s (28500%num) e31505 e31503 in
 let e31497 := choose s (28418%num) e31504 e31503 in
 let e31501 := choose s (26436%num) (Some (Store.acc (31502%num) s)) e31497 in
 let e31500 := choose s (26375%num) e31501 e31497 in
 let e31499 := choose s (26368%num) e31500 e31497 in
 let e31498 := choose s (26329%num) e31499 e31497 in
 let e31492 := choose s (26247%num) e31498 e31497 in
 let e31495 := choose s (24231%num) (Some (Store.acc (31496%num) s)) e31492 in
 let e31494 := choose s (24168%num) e31495 e31492 in
 let e31493 := choose s (24129%num) e31494 e31492 in
 let e31486 := choose s (24051%num) e31493 e31492 in
 let e31490 := choose s (22069%num) (Some (Store.acc (31491%num) s)) e31486 in
 let e31489 := choose s (22008%num) e31490 e31486 in
 let e31488 := choose s (22003%num) e31489 e31486 in
 let e31487 := choose s (21965%num) e31488 e31486 in
 let e31480 := choose s (21887%num) e31487 e31486 in
 let e31484 := choose s (19737%num) (Some (Store.acc (31485%num) s)) e31480 in
 let e31483 := choose s (19676%num) e31484 e31480 in
 let e31482 := choose s (19670%num) e31483 e31480 in
 let e31481 := choose s (19631%num) e31482 e31480 in
 let e31479 := choose s (19553%num) e31481 e31480 in
 let e31478 := choose s (11610%num) e31479 None in
 e31478.
Lemma stvec_paths choices phase te s prior recent :
 equations choices phase te s stvec_slice -> widths te stvec_widths ->
 TE.vtyp (76561%num) te = Fuint 64 -> TE.vtyp (76562%num) te = Fuint 64 ->
 TE.vtyp (11085%num) te = Fuint 64 ->
 related prior recent s (76561%num) (76562%num) (11085%num) (79189%num) (79188%num) ->
 aligns prior s (79189%num) (79188%num) (stvec_write s) ->
 Store.acc (9988%num) s = [::true] /\
 wire te s (11635%num) (zeros 64) /\
 wire te s (11634%num) (Store.acc (76562%num) s) /\
 wire te s (76658%num) (choose s (79189%num) (Store.acc (79188%num) s) (Store.acc (76561%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76561 : wire te s (76561%num) (Store.acc (76561%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76562 : wire te s (76562%num) (resolve (pending prior (79189%num) (79188%num)) old) := conj Td Delay.
 have H11085 : wire te s (11085%num) old := conj Tr Ref.
 destruct T as [T9680 T].
 destruct T as [T9088 T].
 destruct T as [T7722 T].
 destruct T as [T8628 T].
 destruct T as [T76122 T].
 destruct T as [T10508 T].
 destruct T as [T12166 T].
 destruct T as [T31485 T].
 destruct T as [T31491 T].
 destruct T as [T31496 T].
 destruct T as [T31502 T].
 destruct T as [T31508 T].
 destruct T as [T31539 T].
 destruct T as [T11086 T].
 destruct T as [T10170 T].
 destruct T as [T79188 T].
 destruct E as [E76693 E].
 destruct E as [E76122 E].
 destruct E as [E8628 E].
 destruct E as [E7721 E].
 destruct E as [E7722 E].
 destruct E as [E9087 E].
 destruct E as [E9088 E].
 destruct E as [E9680 E].
 destruct E as [E31485 E].
 destruct E as [E31491 E].
 destruct E as [E31496 E].
 destruct E as [E31502 E].
 destruct E as [E31508 E].
 destruct E as [E31539 E].
 destruct E as [E11086 E].
 destruct E as [E19460 E].
 destruct E as [E31511 E].
 destruct E as [E31510 E].
 destruct E as [E31509 E].
 destruct E as [E31503 E].
 destruct E as [E31507 E].
 destruct E as [E31506 E].
 destruct E as [E31505 E].
 destruct E as [E31504 E].
 destruct E as [E31497 E].
 destruct E as [E31501 E].
 destruct E as [E31500 E].
 destruct E as [E31499 E].
 destruct E as [E31498 E].
 destruct E as [E31492 E].
 destruct E as [E31495 E].
 destruct E as [E31494 E].
 destruct E as [E31493 E].
 destruct E as [E31486 E].
 destruct E as [E31490 E].
 destruct E as [E31489 E].
 destruct E as [E31488 E].
 destruct E as [E31487 E].
 destruct E as [E31480 E].
 destruct E as [E31484 E].
 destruct E as [E31483 E].
 destruct E as [E31482 E].
 destruct E as [E31481 E].
 destruct E as [E31479 E].
 destruct E as [E31478 E].
 destruct E as [E13546 E].
 destruct E as [E12166 E].
 destruct E as [E10508 E].
 destruct E as [E9988 E].
 destruct E as [E13050 E].
 destruct E as [E13049 E].
 destruct E as [E11635 E].
 destruct E as [E10170 E].
 destruct E as [E11634 E].
 destruct E as [E79188 E].
 destruct E as [E76658 E].
 have H76693 := alias choices phase te s (76693%num) (76562%num) _ E76693 H76562.
 have H76122 := connect choices phase te s (76122%num) (76693%num) _ E76122 T76122 H76693.
 have H8628 := connect choices phase te s (8628%num) (76122%num) _ E8628 T8628 H76122.
 have H7721 := alias choices phase te s (7721%num) (8628%num) _ E7721 H8628.
 have H7722 := connect choices phase te s (7722%num) (7721%num) _ E7722 T7722 H7721.
 have H9087 := alias choices phase te s (9087%num) (7722%num) _ E9087 H7722.
 have H9088 := connect choices phase te s (9088%num) (9087%num) _ E9088 T9088 H9087.
 have H9680 := connect choices phase te s (9680%num) (9088%num) _ E9680 T9680 H9088.
 have H31485 := leaf choices phase te s (31485%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31533%num)) (@Eref VarOrder.T (31532%num))) E31485 T31485.
 have H31491 := leaf choices phase te s (31491%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31528%num)) (@Eref VarOrder.T (31527%num))) E31491 T31491.
 have H31496 := leaf choices phase te s (31496%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31523%num)) (@Eref VarOrder.T (31522%num))) E31496 T31496.
 have H31502 := leaf choices phase te s (31502%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31518%num)) (@Eref VarOrder.T (31517%num))) E31502 T31502.
 have H31508 := leaf choices phase te s (31508%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31513%num)) (@Eref VarOrder.T (31512%num))) E31508 T31508.
 have H31539 := leaf choices phase te s (31539%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31541%num)) (@Eref VarOrder.T (31540%num))) E31539 T31539.
 have H11086 := connect choices phase te s (11086%num) (11085%num) _ E11086 T11086 H11085.
 have H19460 := alias choices phase te s (19460%num) (11086%num) _ E19460 H11086.
 pose e31511 := choose s (31477%num) (Some (Store.acc (31539%num) s)) None.
 have H31511 := branch choices phase te s (31511%num) (31477%num) (31539%num) (19460%num) (Some (Store.acc (31539%num) s)) None old E31511 H31539 H19460.
 pose e31510 := choose s (30706%num) e31511 None.
 have H31510 := branch choices phase te s (31510%num) (30706%num) (31511%num) (19460%num) e31511 None old E31510 H31511 H19460.
 pose e31509 := choose s (30666%num) e31510 None.
 have H31509 := branch choices phase te s (31509%num) (30666%num) (31510%num) (19460%num) e31510 None old E31509 H31510 H19460.
 pose e31503 := choose s (30588%num) e31509 None.
 have H31503 := branch choices phase te s (31503%num) (30588%num) (31509%num) (19460%num) e31509 None old E31503 H31509 H19460.
 pose e31507 := choose s (28606%num) (Some (Store.acc (31508%num) s)) e31503.
 have H31507 := branch choices phase te s (31507%num) (28606%num) (31508%num) (31503%num) (Some (Store.acc (31508%num) s)) e31503 old E31507 H31508 H31503.
 pose e31506 := choose s (28545%num) e31507 e31503.
 have H31506 := branch choices phase te s (31506%num) (28545%num) (31507%num) (31503%num) e31507 e31503 old E31506 H31507 H31503.
 pose e31505 := choose s (28538%num) e31506 e31503.
 have H31505 := branch choices phase te s (31505%num) (28538%num) (31506%num) (31503%num) e31506 e31503 old E31505 H31506 H31503.
 pose e31504 := choose s (28500%num) e31505 e31503.
 have H31504 := branch choices phase te s (31504%num) (28500%num) (31505%num) (31503%num) e31505 e31503 old E31504 H31505 H31503.
 pose e31497 := choose s (28418%num) e31504 e31503.
 have H31497 := branch choices phase te s (31497%num) (28418%num) (31504%num) (31503%num) e31504 e31503 old E31497 H31504 H31503.
 pose e31501 := choose s (26436%num) (Some (Store.acc (31502%num) s)) e31497.
 have H31501 := branch choices phase te s (31501%num) (26436%num) (31502%num) (31497%num) (Some (Store.acc (31502%num) s)) e31497 old E31501 H31502 H31497.
 pose e31500 := choose s (26375%num) e31501 e31497.
 have H31500 := branch choices phase te s (31500%num) (26375%num) (31501%num) (31497%num) e31501 e31497 old E31500 H31501 H31497.
 pose e31499 := choose s (26368%num) e31500 e31497.
 have H31499 := branch choices phase te s (31499%num) (26368%num) (31500%num) (31497%num) e31500 e31497 old E31499 H31500 H31497.
 pose e31498 := choose s (26329%num) e31499 e31497.
 have H31498 := branch choices phase te s (31498%num) (26329%num) (31499%num) (31497%num) e31499 e31497 old E31498 H31499 H31497.
 pose e31492 := choose s (26247%num) e31498 e31497.
 have H31492 := branch choices phase te s (31492%num) (26247%num) (31498%num) (31497%num) e31498 e31497 old E31492 H31498 H31497.
 pose e31495 := choose s (24231%num) (Some (Store.acc (31496%num) s)) e31492.
 have H31495 := branch choices phase te s (31495%num) (24231%num) (31496%num) (31492%num) (Some (Store.acc (31496%num) s)) e31492 old E31495 H31496 H31492.
 pose e31494 := choose s (24168%num) e31495 e31492.
 have H31494 := branch choices phase te s (31494%num) (24168%num) (31495%num) (31492%num) e31495 e31492 old E31494 H31495 H31492.
 pose e31493 := choose s (24129%num) e31494 e31492.
 have H31493 := branch choices phase te s (31493%num) (24129%num) (31494%num) (31492%num) e31494 e31492 old E31493 H31494 H31492.
 pose e31486 := choose s (24051%num) e31493 e31492.
 have H31486 := branch choices phase te s (31486%num) (24051%num) (31493%num) (31492%num) e31493 e31492 old E31486 H31493 H31492.
 pose e31490 := choose s (22069%num) (Some (Store.acc (31491%num) s)) e31486.
 have H31490 := branch choices phase te s (31490%num) (22069%num) (31491%num) (31486%num) (Some (Store.acc (31491%num) s)) e31486 old E31490 H31491 H31486.
 pose e31489 := choose s (22008%num) e31490 e31486.
 have H31489 := branch choices phase te s (31489%num) (22008%num) (31490%num) (31486%num) e31490 e31486 old E31489 H31490 H31486.
 pose e31488 := choose s (22003%num) e31489 e31486.
 have H31488 := branch choices phase te s (31488%num) (22003%num) (31489%num) (31486%num) e31489 e31486 old E31488 H31489 H31486.
 pose e31487 := choose s (21965%num) e31488 e31486.
 have H31487 := branch choices phase te s (31487%num) (21965%num) (31488%num) (31486%num) e31488 e31486 old E31487 H31488 H31486.
 pose e31480 := choose s (21887%num) e31487 e31486.
 have H31480 := branch choices phase te s (31480%num) (21887%num) (31487%num) (31486%num) e31487 e31486 old E31480 H31487 H31486.
 pose e31484 := choose s (19737%num) (Some (Store.acc (31485%num) s)) e31480.
 have H31484 := branch choices phase te s (31484%num) (19737%num) (31485%num) (31480%num) (Some (Store.acc (31485%num) s)) e31480 old E31484 H31485 H31480.
 pose e31483 := choose s (19676%num) e31484 e31480.
 have H31483 := branch choices phase te s (31483%num) (19676%num) (31484%num) (31480%num) e31484 e31480 old E31483 H31484 H31480.
 pose e31482 := choose s (19670%num) e31483 e31480.
 have H31482 := branch choices phase te s (31482%num) (19670%num) (31483%num) (31480%num) e31483 e31480 old E31482 H31483 H31480.
 pose e31481 := choose s (19631%num) e31482 e31480.
 have H31481 := branch choices phase te s (31481%num) (19631%num) (31482%num) (31480%num) e31482 e31480 old E31481 H31482 H31480.
 pose e31479 := choose s (19553%num) e31481 e31480.
 have H31479 := branch choices phase te s (31479%num) (19553%num) (31481%num) (31480%num) e31481 e31480 old E31479 H31481 H31480.
 pose e31478 := choose s (11610%num) e31479 None.
 have H31478 := branch choices phase te s (31478%num) (11610%num) (31479%num) (19460%num) e31479 None old E31478 H31479 H19460.
 change (wire te s (31478%num) (resolve (stvec_write s) old)) in H31478.
 rewrite -Match in H31478.
 have H13546 := alias choices phase te s (13546%num) (31478%num) _ E13546 H31478.
 have H12166 := connect choices phase te s (12166%num) (13546%num) _ E12166 T12166 H13546.
 have H10508 := connect choices phase te s (10508%num) (12166%num) _ E10508 T10508 H12166.
 have H9988 := compare choices phase te s (9988%num) (9680%num) (10508%num) _ _ E9988 H9680 H10508 Logic.eq_refl.
 have H13050 : wire te s (13050%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13050%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13050 Logic.eq_refl.
 have H13049 := alias choices phase te s (13049%num) (13050%num) _ E13049 H13050.
 have H11635 := alias choices phase te s (11635%num) (13049%num) _ E11635 H13049.
 have H10170 := connect choices phase te s (10170%num) (9680%num) _ E10170 T10170 H9680.
 have H11634 := select choices phase te s (11634%num) (10430%num) (10170%num) (12166%num) _ _ E11634 H10170 H12166.
 have H79188 := leaf choices phase te s (79188%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79191%num)) (@Eref VarOrder.T (79190%num))) E79188 T79188.
 have H76658 := select choices phase te s (76658%num) (79189%num) (79188%num) (76561%num) _ _ E76658 H79188 H76561.
 split; first exact H9988. split; first exact H11635. split; last exact H76658.
 destruct H11634 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition scounteren_write (s : Store.t) : option bits :=
 let e31440 := choose s (31406%num) (Some (Store.acc (31468%num) s)) None in
 let e31439 := choose s (30706%num) e31440 None in
 let e31438 := choose s (30666%num) e31439 None in
 let e31432 := choose s (30588%num) e31438 None in
 let e31436 := choose s (28601%num) (Some (Store.acc (31437%num) s)) e31432 in
 let e31435 := choose s (28545%num) e31436 e31432 in
 let e31434 := choose s (28538%num) e31435 e31432 in
 let e31433 := choose s (28500%num) e31434 e31432 in
 let e31426 := choose s (28418%num) e31433 e31432 in
 let e31430 := choose s (26431%num) (Some (Store.acc (31431%num) s)) e31426 in
 let e31429 := choose s (26375%num) e31430 e31426 in
 let e31428 := choose s (26368%num) e31429 e31426 in
 let e31427 := choose s (26329%num) e31428 e31426 in
 let e31421 := choose s (26247%num) e31427 e31426 in
 let e31424 := choose s (24226%num) (Some (Store.acc (31425%num) s)) e31421 in
 let e31423 := choose s (24168%num) e31424 e31421 in
 let e31422 := choose s (24129%num) e31423 e31421 in
 let e31415 := choose s (24051%num) e31422 e31421 in
 let e31419 := choose s (22064%num) (Some (Store.acc (31420%num) s)) e31415 in
 let e31418 := choose s (22008%num) e31419 e31415 in
 let e31417 := choose s (22003%num) e31418 e31415 in
 let e31416 := choose s (21965%num) e31417 e31415 in
 let e31409 := choose s (21887%num) e31416 e31415 in
 let e31413 := choose s (19732%num) (Some (Store.acc (31414%num) s)) e31409 in
 let e31412 := choose s (19676%num) e31413 e31409 in
 let e31411 := choose s (19670%num) e31412 e31409 in
 let e31410 := choose s (19631%num) e31411 e31409 in
 let e31408 := choose s (19553%num) e31410 e31409 in
 let e31407 := choose s (11610%num) e31408 None in
 e31407.
Lemma scounteren_paths choices phase te s prior recent :
 equations choices phase te s scounteren_slice -> widths te scounteren_widths ->
 TE.vtyp (76565%num) te = Fuint 64 -> TE.vtyp (76566%num) te = Fuint 64 ->
 TE.vtyp (11083%num) te = Fuint 64 ->
 related prior recent s (76565%num) (76566%num) (11083%num) (79016%num) (79015%num) ->
 aligns prior s (79016%num) (79015%num) (scounteren_write s) ->
 Store.acc (9992%num) s = [::true] /\
 wire te s (11633%num) (zeros 64) /\
 wire te s (11632%num) (Store.acc (76566%num) s) /\
 wire te s (76652%num) (choose s (79016%num) (Store.acc (79015%num) s) (Store.acc (76565%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76565 : wire te s (76565%num) (Store.acc (76565%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76566 : wire te s (76566%num) (resolve (pending prior (79016%num) (79015%num)) old) := conj Td Delay.
 have H11083 : wire te s (11083%num) old := conj Tr Ref.
 destruct T as [T9679 T].
 destruct T as [T9086 T].
 destruct T as [T7720 T].
 destruct T as [T8627 T].
 destruct T as [T76121 T].
 destruct T as [T10514 T].
 destruct T as [T12165 T].
 destruct T as [T31414 T].
 destruct T as [T31420 T].
 destruct T as [T31425 T].
 destruct T as [T31431 T].
 destruct T as [T31437 T].
 destruct T as [T31468 T].
 destruct T as [T11084 T].
 destruct T as [T10169 T].
 destruct T as [T79015 T].
 destruct E as [E76692 E].
 destruct E as [E76121 E].
 destruct E as [E8627 E].
 destruct E as [E7719 E].
 destruct E as [E7720 E].
 destruct E as [E9085 E].
 destruct E as [E9086 E].
 destruct E as [E9679 E].
 destruct E as [E31414 E].
 destruct E as [E31420 E].
 destruct E as [E31425 E].
 destruct E as [E31431 E].
 destruct E as [E31437 E].
 destruct E as [E31468 E].
 destruct E as [E11084 E].
 destruct E as [E21053 E].
 destruct E as [E31440 E].
 destruct E as [E31439 E].
 destruct E as [E31438 E].
 destruct E as [E31432 E].
 destruct E as [E31436 E].
 destruct E as [E31435 E].
 destruct E as [E31434 E].
 destruct E as [E31433 E].
 destruct E as [E31426 E].
 destruct E as [E31430 E].
 destruct E as [E31429 E].
 destruct E as [E31428 E].
 destruct E as [E31427 E].
 destruct E as [E31421 E].
 destruct E as [E31424 E].
 destruct E as [E31423 E].
 destruct E as [E31422 E].
 destruct E as [E31415 E].
 destruct E as [E31419 E].
 destruct E as [E31418 E].
 destruct E as [E31417 E].
 destruct E as [E31416 E].
 destruct E as [E31409 E].
 destruct E as [E31413 E].
 destruct E as [E31412 E].
 destruct E as [E31411 E].
 destruct E as [E31410 E].
 destruct E as [E31408 E].
 destruct E as [E31407 E].
 destruct E as [E13545 E].
 destruct E as [E12165 E].
 destruct E as [E10514 E].
 destruct E as [E9992 E].
 destruct E as [E13048 E].
 destruct E as [E13047 E].
 destruct E as [E11633 E].
 destruct E as [E10169 E].
 destruct E as [E11632 E].
 destruct E as [E79015 E].
 destruct E as [E76652 E].
 have H76692 := alias choices phase te s (76692%num) (76566%num) _ E76692 H76566.
 have H76121 := connect choices phase te s (76121%num) (76692%num) _ E76121 T76121 H76692.
 have H8627 := connect choices phase te s (8627%num) (76121%num) _ E8627 T8627 H76121.
 have H7719 := alias choices phase te s (7719%num) (8627%num) _ E7719 H8627.
 have H7720 := connect choices phase te s (7720%num) (7719%num) _ E7720 T7720 H7719.
 have H9085 := alias choices phase te s (9085%num) (7720%num) _ E9085 H7720.
 have H9086 := connect choices phase te s (9086%num) (9085%num) _ E9086 T9086 H9085.
 have H9679 := connect choices phase te s (9679%num) (9086%num) _ E9679 T9679 H9086.
 have H31414 := leaf choices phase te s (31414%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31462%num)) (@Eref VarOrder.T (31461%num))) E31414 T31414.
 have H31420 := leaf choices phase te s (31420%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31457%num)) (@Eref VarOrder.T (31456%num))) E31420 T31420.
 have H31425 := leaf choices phase te s (31425%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31452%num)) (@Eref VarOrder.T (31451%num))) E31425 T31425.
 have H31431 := leaf choices phase te s (31431%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31447%num)) (@Eref VarOrder.T (31446%num))) E31431 T31431.
 have H31437 := leaf choices phase te s (31437%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31442%num)) (@Eref VarOrder.T (31441%num))) E31437 T31437.
 have H31468 := leaf choices phase te s (31468%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31470%num)) (@Eref VarOrder.T (31469%num))) E31468 T31468.
 have H11084 := connect choices phase te s (11084%num) (11083%num) _ E11084 T11084 H11083.
 have H21053 := alias choices phase te s (21053%num) (11084%num) _ E21053 H11084.
 pose e31440 := choose s (31406%num) (Some (Store.acc (31468%num) s)) None.
 have H31440 := branch choices phase te s (31440%num) (31406%num) (31468%num) (21053%num) (Some (Store.acc (31468%num) s)) None old E31440 H31468 H21053.
 pose e31439 := choose s (30706%num) e31440 None.
 have H31439 := branch choices phase te s (31439%num) (30706%num) (31440%num) (21053%num) e31440 None old E31439 H31440 H21053.
 pose e31438 := choose s (30666%num) e31439 None.
 have H31438 := branch choices phase te s (31438%num) (30666%num) (31439%num) (21053%num) e31439 None old E31438 H31439 H21053.
 pose e31432 := choose s (30588%num) e31438 None.
 have H31432 := branch choices phase te s (31432%num) (30588%num) (31438%num) (21053%num) e31438 None old E31432 H31438 H21053.
 pose e31436 := choose s (28601%num) (Some (Store.acc (31437%num) s)) e31432.
 have H31436 := branch choices phase te s (31436%num) (28601%num) (31437%num) (31432%num) (Some (Store.acc (31437%num) s)) e31432 old E31436 H31437 H31432.
 pose e31435 := choose s (28545%num) e31436 e31432.
 have H31435 := branch choices phase te s (31435%num) (28545%num) (31436%num) (31432%num) e31436 e31432 old E31435 H31436 H31432.
 pose e31434 := choose s (28538%num) e31435 e31432.
 have H31434 := branch choices phase te s (31434%num) (28538%num) (31435%num) (31432%num) e31435 e31432 old E31434 H31435 H31432.
 pose e31433 := choose s (28500%num) e31434 e31432.
 have H31433 := branch choices phase te s (31433%num) (28500%num) (31434%num) (31432%num) e31434 e31432 old E31433 H31434 H31432.
 pose e31426 := choose s (28418%num) e31433 e31432.
 have H31426 := branch choices phase te s (31426%num) (28418%num) (31433%num) (31432%num) e31433 e31432 old E31426 H31433 H31432.
 pose e31430 := choose s (26431%num) (Some (Store.acc (31431%num) s)) e31426.
 have H31430 := branch choices phase te s (31430%num) (26431%num) (31431%num) (31426%num) (Some (Store.acc (31431%num) s)) e31426 old E31430 H31431 H31426.
 pose e31429 := choose s (26375%num) e31430 e31426.
 have H31429 := branch choices phase te s (31429%num) (26375%num) (31430%num) (31426%num) e31430 e31426 old E31429 H31430 H31426.
 pose e31428 := choose s (26368%num) e31429 e31426.
 have H31428 := branch choices phase te s (31428%num) (26368%num) (31429%num) (31426%num) e31429 e31426 old E31428 H31429 H31426.
 pose e31427 := choose s (26329%num) e31428 e31426.
 have H31427 := branch choices phase te s (31427%num) (26329%num) (31428%num) (31426%num) e31428 e31426 old E31427 H31428 H31426.
 pose e31421 := choose s (26247%num) e31427 e31426.
 have H31421 := branch choices phase te s (31421%num) (26247%num) (31427%num) (31426%num) e31427 e31426 old E31421 H31427 H31426.
 pose e31424 := choose s (24226%num) (Some (Store.acc (31425%num) s)) e31421.
 have H31424 := branch choices phase te s (31424%num) (24226%num) (31425%num) (31421%num) (Some (Store.acc (31425%num) s)) e31421 old E31424 H31425 H31421.
 pose e31423 := choose s (24168%num) e31424 e31421.
 have H31423 := branch choices phase te s (31423%num) (24168%num) (31424%num) (31421%num) e31424 e31421 old E31423 H31424 H31421.
 pose e31422 := choose s (24129%num) e31423 e31421.
 have H31422 := branch choices phase te s (31422%num) (24129%num) (31423%num) (31421%num) e31423 e31421 old E31422 H31423 H31421.
 pose e31415 := choose s (24051%num) e31422 e31421.
 have H31415 := branch choices phase te s (31415%num) (24051%num) (31422%num) (31421%num) e31422 e31421 old E31415 H31422 H31421.
 pose e31419 := choose s (22064%num) (Some (Store.acc (31420%num) s)) e31415.
 have H31419 := branch choices phase te s (31419%num) (22064%num) (31420%num) (31415%num) (Some (Store.acc (31420%num) s)) e31415 old E31419 H31420 H31415.
 pose e31418 := choose s (22008%num) e31419 e31415.
 have H31418 := branch choices phase te s (31418%num) (22008%num) (31419%num) (31415%num) e31419 e31415 old E31418 H31419 H31415.
 pose e31417 := choose s (22003%num) e31418 e31415.
 have H31417 := branch choices phase te s (31417%num) (22003%num) (31418%num) (31415%num) e31418 e31415 old E31417 H31418 H31415.
 pose e31416 := choose s (21965%num) e31417 e31415.
 have H31416 := branch choices phase te s (31416%num) (21965%num) (31417%num) (31415%num) e31417 e31415 old E31416 H31417 H31415.
 pose e31409 := choose s (21887%num) e31416 e31415.
 have H31409 := branch choices phase te s (31409%num) (21887%num) (31416%num) (31415%num) e31416 e31415 old E31409 H31416 H31415.
 pose e31413 := choose s (19732%num) (Some (Store.acc (31414%num) s)) e31409.
 have H31413 := branch choices phase te s (31413%num) (19732%num) (31414%num) (31409%num) (Some (Store.acc (31414%num) s)) e31409 old E31413 H31414 H31409.
 pose e31412 := choose s (19676%num) e31413 e31409.
 have H31412 := branch choices phase te s (31412%num) (19676%num) (31413%num) (31409%num) e31413 e31409 old E31412 H31413 H31409.
 pose e31411 := choose s (19670%num) e31412 e31409.
 have H31411 := branch choices phase te s (31411%num) (19670%num) (31412%num) (31409%num) e31412 e31409 old E31411 H31412 H31409.
 pose e31410 := choose s (19631%num) e31411 e31409.
 have H31410 := branch choices phase te s (31410%num) (19631%num) (31411%num) (31409%num) e31411 e31409 old E31410 H31411 H31409.
 pose e31408 := choose s (19553%num) e31410 e31409.
 have H31408 := branch choices phase te s (31408%num) (19553%num) (31410%num) (31409%num) e31410 e31409 old E31408 H31410 H31409.
 pose e31407 := choose s (11610%num) e31408 None.
 have H31407 := branch choices phase te s (31407%num) (11610%num) (31408%num) (21053%num) e31408 None old E31407 H31408 H21053.
 change (wire te s (31407%num) (resolve (scounteren_write s) old)) in H31407.
 rewrite -Match in H31407.
 have H13545 := alias choices phase te s (13545%num) (31407%num) _ E13545 H31407.
 have H12165 := connect choices phase te s (12165%num) (13545%num) _ E12165 T12165 H13545.
 have H10514 := connect choices phase te s (10514%num) (12165%num) _ E10514 T10514 H12165.
 have H9992 := compare choices phase te s (9992%num) (9679%num) (10514%num) _ _ E9992 H9679 H10514 Logic.eq_refl.
 have H13048 : wire te s (13048%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13048%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13048 Logic.eq_refl.
 have H13047 := alias choices phase te s (13047%num) (13048%num) _ E13047 H13048.
 have H11633 := alias choices phase te s (11633%num) (13047%num) _ E11633 H13047.
 have H10169 := connect choices phase te s (10169%num) (9679%num) _ E10169 T10169 H9679.
 have H11632 := select choices phase te s (11632%num) (10430%num) (10169%num) (12165%num) _ _ E11632 H10169 H12165.
 have H79015 := leaf choices phase te s (79015%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79018%num)) (@Eref VarOrder.T (79017%num))) E79015 T79015.
 have H76652 := select choices phase te s (76652%num) (79016%num) (79015%num) (76565%num) _ _ E76652 H79015 H76565.
 split; first exact H9992. split; first exact H11633. split; last exact H76652.
 destruct H11632 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

End GroupWrites.

Module CSRPortConfigStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition pmpcfg3_zero (s : Store.t) :=
 Store.acc (76545%num) s = zeros 64 /\ Store.acc (76546%num) s = zeros 64 /\
 Store.acc (11481%num) s = zeros 64.

Theorem pmpcfg3_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpcfg3_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpcfg3_zero s' /\ pmpcfg3_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg3_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg3_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg3_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition pmpcfg2_zero (s : Store.t) :=
 Store.acc (76547%num) s = zeros 64 /\ Store.acc (76548%num) s = zeros 64 /\
 Store.acc (11483%num) s = zeros 64.

Theorem pmpcfg2_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpcfg2_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpcfg2_zero s' /\ pmpcfg2_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg2_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg2_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg2_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition stvec_zero (s : Store.t) :=
 Store.acc (76561%num) s = zeros 64 /\ Store.acc (76562%num) s = zeros 64 /\
 Store.acc (11085%num) s = zeros 64.

Theorem stvec_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => stvec_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 stvec_zero s' /\ stvec_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.stvec_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.stvec_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.stvec_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition scounteren_zero (s : Store.t) :=
 Store.acc (76565%num) s = zeros 64 /\ Store.acc (76566%num) s = zeros 64 /\
 Store.acc (11083%num) s = zeros 64.

Theorem scounteren_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => scounteren_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 scounteren_zero s' /\ scounteren_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.scounteren_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.scounteren_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortConfigBindings.scounteren_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortConfigStep.
Module CSRPortConfigHistory.
Definition ids s := CSRPortConfigStep.pmpcfg3_zero s /\ CSRPortConfigStep.pmpcfg2_zero s /\ CSRPortConfigStep.stvec_zero s /\ CSRPortConfigStep.scounteren_zero s.
Definition checks (s : Store.t) :=
 Store.acc (9966%num) s = [::true] /\ Store.acc (9968%num) s = [::true] /\
 Store.acc (9988%num) s = [::true] /\ Store.acc (9992%num) s = [::true].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortConfigStep.pmpcfg3_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortConfigStep.pmpcfg2_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRPortConfigStep.stvec_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRPortConfigStep.scounteren_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

End CSRPortConfigHistory.

Module CSRPortConfigSilentHistory.
Import CSRPortData.CSRPortData CSRPortWrites.CSRPortWrites CSRPortSilent.CSRPortSilent CSRPortConfigBindings GroupWrites.
(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76545%num) (76546%num) (11481%num) (79064%num) (79063%num) /\
 linked q p s (76547%num) (76548%num) (11483%num) (79209%num) (79208%num) /\
 linked q p s (76561%num) (76562%num) (11085%num) (79189%num) (79188%num) /\
 linked q p s (76565%num) (76566%num) (11083%num) (79016%num) (79015%num).
Definition matched q p s :=
 control q p s /\
 compatible q (76545%num) (79064%num) (79063%num) (pmpcfg3_write s) /\
 compatible q (76547%num) (79209%num) (79208%num) (pmpcfg2_write s) /\
 compatible q (76561%num) (79189%num) (79188%num) (stvec_write s) /\
 compatible q (76565%num) (79016%num) (79015%num) (scounteren_write s).

Definition gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | None => False
 | Some state => matched (values older) (values prev) (LoCircuit.LoCircuit.current_values state)
 end.
Definition protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol gates choices (0%num) [::lo_module_0] inputs.
Definition invariant (_:LoFormalExpr.LoFormalExpr.formal_phase) prev states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 relation (values prev) (Some (LoCircuit.LoCircuit.current_values state)) (LoCircuit.LoCircuit.next_registers state) /\
 CSRPortConfigHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 [A1 [A2 A3]]] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg3_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg3_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg3_spec_binding Init.
 have B0 := move_link q p _ _ (76545%num) (76546%num) (11481%num) (79064%num) (79063%num) F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg2_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg2_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg2_spec_binding Init.
 have B1 := move_link q p _ _ (76547%num) (76548%num) (11483%num) (79209%num) (79208%num) F10 F11 F12 A1.
 have F20 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ stvec_dut_binding Init.
 have F21 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ stvec_delay_binding Init.
 have F22 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ stvec_spec_binding Init.
 have B2 := move_link q p _ _ (76561%num) (76562%num) (11085%num) (79189%num) (79188%num) F20 F21 F22 A2.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ scounteren_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ scounteren_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ scounteren_spec_binding Init.
 have B3 := move_link q p _ _ (76565%num) (76566%num) (11083%num) (79016%num) (79015%num) F30 F31 F32 A3.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Lemma base s : CSRPortConfigHistory.ids s -> relation None None s.
Proof.
 move=> [A [B [D E]]].
 split; first exact (start_link _ _ _ _ _ _ A).
 split; first exact (start_link _ _ _ _ _ _ B).
 split; [exact (start_link _ _ _ _ _ _ D)|exact (start_link _ _ _ _ _ _ E)].
Qed.
Lemma widths_cat te xs ys :
 CSRPortConfigWriteCones.widths te (xs ++ ys) -> CSRPortConfigWriteCones.widths te xs /\ CSRPortConfigWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortConfigWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortConfigHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortConfigHistory.checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] [Control [G0 [G1 [G2 G3]]]] Run.
 have [Types Ws] := widths_cat te CSRPortConfigWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortConfigWriteCones.pmpcfg3_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortConfigWriteCones.pmpcfg2_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortConfigWriteCones.stvec_widths _ Last.

 destruct Types as [T76545 Types].
 destruct Types as [T76546 Types].
 destruct Types as [T76547 Types].
 destruct Types as [T76548 Types].
 destruct Types as [T76561 Types].
 destruct Types as [T76562 Types].
 destruct Types as [T76565 Types].
 destruct Types as [T76566 Types].
 destruct Types as [T11481 Types].
 destruct Types as [T11483 Types].
 destruct Types as [T11085 Types].
 destruct Types as [T11083 Types].
 have A0x := move_link q p start s (76545%num) (76546%num) (11481%num) (79064%num) (79063%num)
  (Frame (76545%num) ltac:(by left))
  (Frame (76546%num) ltac:(do 1 right; by left))
  (Frame (11481%num) ltac:(do 8 right; by left))
  A0.
 have [q0 [Rel0 Eff0]] := effective q p s (76545%num) (76546%num) (11481%num) (79064%num) (79063%num) _ A0x G0.
 have [Check0 [Z0 [Sync0 Gen0]]] := pmpcfg3_paths choices phase te s q0 p E0 W0
   T76545 T76546 T11481 Rel0 Eff0.
 have A1x := move_link q p start s (76547%num) (76548%num) (11483%num) (79209%num) (79208%num)
  (Frame (76547%num) ltac:(do 2 right; by left))
  (Frame (76548%num) ltac:(do 3 right; by left))
  (Frame (11483%num) ltac:(do 9 right; by left))
  A1.
 have [q1 [Rel1 Eff1]] := effective q p s (76547%num) (76548%num) (11483%num) (79209%num) (79208%num) _ A1x G1.
 have [Check1 [Z1 [Sync1 Gen1]]] := pmpcfg2_paths choices phase te s q1 p E1 W1
   T76547 T76548 T11483 Rel1 Eff1.
 have A2x := move_link q p start s (76561%num) (76562%num) (11085%num) (79189%num) (79188%num)
  (Frame (76561%num) ltac:(do 4 right; by left))
  (Frame (76562%num) ltac:(do 5 right; by left))
  (Frame (11085%num) ltac:(do 10 right; by left))
  A2.
 have [q2 [Rel2 Eff2]] := effective q p s (76561%num) (76562%num) (11085%num) (79189%num) (79188%num) _ A2x G2.
 have [Check2 [Z2 [Sync2 Gen2]]] := stvec_paths choices phase te s q2 p E2 W2
   T76561 T76562 T11085 Rel2 Eff2.
 have A3x := move_link q p start s (76565%num) (76566%num) (11083%num) (79016%num) (79015%num)
  (Frame (76565%num) ltac:(do 6 right; by left))
  (Frame (76566%num) ltac:(do 7 right; by left))
  (Frame (11083%num) ltac:(do 11 right; by left))
  A3.
 have [q3 [Rel3 Eff3]] := effective q p s (76565%num) (76566%num) (11083%num) (79016%num) (79015%num) _ A3x G3.
 have [Check3 [Z3 [Sync3 Gen3]]] := scounteren_paths choices phase te s q3 p E3 W3
   T76565 T76566 T11083 Rel3 Eff3.
 split; last exact (conj Check0 (conj Check1 (conj Check2 Check3))).
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A [B [D E]]].
   exact (conj (init_link _ _ _ _ _ _ _ A0x Reset A)
      (conj (init_link _ _ _ _ _ _ _ A1x Reset B)
      (conj (init_link _ _ _ _ _ _ _ A2x Reset D)
            (init_link _ _ _ _ _ _ _ A3x Reset E)))).
 -
   have B0 := step te q p s final (76545%num) (76546%num) (11481%num) (79064%num) (79063%num) (76663%num) (12031%num) (12030%num)
    Control A0x Z0 Sync0 Gen0
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg3_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg3_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg3_spec_binding Drives Fits Logic.eq_refl).
   have B1 := step te q p s final (76547%num) (76548%num) (11483%num) (79209%num) (79208%num) (76664%num) (12033%num) (12032%num)
    Control A1x Z1 Sync1 Gen1
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg2_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg2_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg2_spec_binding Drives Fits Logic.eq_refl).
   have B2 := step te q p s final (76561%num) (76562%num) (11085%num) (79189%num) (79188%num) (76658%num) (11635%num) (11634%num)
    Control A2x Z2 Sync2 Gen2
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ stvec_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ stvec_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ stvec_spec_binding Drives Fits Logic.eq_refl).
   have B3 := step te q p s final (76565%num) (76566%num) (11083%num) (79016%num) (79015%num) (76652%num) (11633%num) (11632%num)
    Control A3x Z3 Sync3 Gen3
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ scounteren_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ scounteren_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ scounteren_spec_binding Drives Fits Logic.eq_refl).
   exact (conj B0 (conj B1 (conj B2 B3))).
Qed.

Lemma evaluation choices phase previous sample (resetting:bool) states older :
 (if resetting then older = None else invariant phase older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states ->
 gates older (if resetting then None else Some previous) states ->
 invariant phase (if resetting then None else Some previous) states.
Proof.
 move=> Prior.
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
 have View := CSRPortConfigWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortConfigHistory.initialize choices phase None _ _ _ _ _ I Init.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   exact (cycle None None choices phase te start s initial initial View
     (base start Current) Quiet (or_introl (conj Logic.eq_refl (conj Logic.eq_refl Initialized)))).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   change (invariant phase older previous) in Prior. destruct Prior as [before [Root [Rel _]]].
   unfold prev in Init. rewrite Root in Init.
   have Held := initialize choices phase before _ _ _ _ _ _ _ Rel Init.
   have Val : values (Some previous) = Some (LoCircuit.LoCircuit.current_values before).
   { unfold values. by rewrite Root. }
   rewrite Val. unfold gates in Quiet. rewrite Val in Quiet.
   apply (cycle _ _ choices phase te start s initial final View Held Quiet).
   right. exists known,raw. by split.
Qed.
Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result -> protocol choices inputs ->
 exists prior, invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) prior (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> H Protocol.
 have Original := ResetExecution.ResetExecution.generated_run_original choices inputs result H.
 apply (CSRPortPairs.CSRPortPairs.quiet_successful_run_inductive_invariant gates choices (0%num) [::lo_module_0]
   inputs result invariant); last exact Original.
 3: exact Protocol.
 - move=> sample states Init. exact (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states None Logic.eq_refl Init).
 - move=> phase index older prev sample next Prior Run.
   exact (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev sample false next older Prior Run).
Qed.
Print Assumptions run.
End CSRPortConfigSilentHistory.
