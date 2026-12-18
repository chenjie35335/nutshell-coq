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
Module CSRPortAddrWriteCones.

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
 lo_module_0_stmt_22113;
 lo_module_0_stmt_22623;
 lo_module_0_stmt_23269;
 lo_module_0_stmt_93658;
 lo_module_0_stmt_94285;
 lo_module_0_stmt_92807;
 lo_module_0_stmt_93128;
 lo_module_0_stmt_92471;
 lo_module_0_stmt_69519;
 lo_module_0_stmt_69526;
 lo_module_0_stmt_69533;
 lo_module_0_stmt_69540;
 lo_module_0_stmt_69547;
 lo_module_0_stmt_69509;
 lo_module_0_stmt_91103;
 lo_module_0_stmt_54951;
 lo_module_0_stmt_69510;
 lo_module_0_stmt_69548;
 lo_module_0_stmt_69549;
 lo_module_0_stmt_69550;
 lo_module_0_stmt_69551;
 lo_module_0_stmt_69552;
 lo_module_0_stmt_69553;
 lo_module_0_stmt_69554;
 lo_module_0_stmt_69555;
 lo_module_0_stmt_69556;
 lo_module_0_stmt_69557;
 lo_module_0_stmt_69558;
 lo_module_0_stmt_69559;
 lo_module_0_stmt_69560;
 lo_module_0_stmt_69561;
 lo_module_0_stmt_69562;
 lo_module_0_stmt_69563;
 lo_module_0_stmt_69564;
 lo_module_0_stmt_69565;
 lo_module_0_stmt_69566;
 lo_module_0_stmt_69567;
 lo_module_0_stmt_69568;
 lo_module_0_stmt_69569;
 lo_module_0_stmt_69570;
 lo_module_0_stmt_69571;
 lo_module_0_stmt_69572;
 lo_module_0_stmt_69573;
 lo_module_0_stmt_69574;
 lo_module_0_stmt_69575;
 lo_module_0_stmt_69576;
 lo_module_0_stmt_88603;
 lo_module_0_stmt_90554;
 lo_module_0_stmt_92047;
 lo_module_0_stmt_89554;
 lo_module_0_stmt_89555;
 lo_module_0_stmt_89556;
 lo_module_0_stmt_92160;
 lo_module_0_stmt_89201;
 lo_module_0_stmt_20117;
 lo_module_0_stmt_20118].
Definition pmpaddr3_widths : seq (VarOrder.T * nat) := [::
 ((9862%num), 64);
 ((9452%num), 64);
 ((8086%num), 64);
 ((8810%num), 64);
 ((76316%num), 64);
 ((10463%num), 64);
 ((12529%num), 64);
 ((35976%num), 64);
 ((35982%num), 64);
 ((35987%num), 64);
 ((35993%num), 64);
 ((35999%num), 64);
 ((36030%num), 64);
 ((11450%num), 64);
 ((10352%num), 64);
 ((79131%num), 64)].
Definition pmpaddr2_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22112;
 lo_module_0_stmt_22622;
 lo_module_0_stmt_23268;
 lo_module_0_stmt_93657;
 lo_module_0_stmt_94284;
 lo_module_0_stmt_92806;
 lo_module_0_stmt_93127;
 lo_module_0_stmt_92470;
 lo_module_0_stmt_69442;
 lo_module_0_stmt_69449;
 lo_module_0_stmt_69456;
 lo_module_0_stmt_69463;
 lo_module_0_stmt_69470;
 lo_module_0_stmt_69432;
 lo_module_0_stmt_91102;
 lo_module_0_stmt_54953;
 lo_module_0_stmt_69433;
 lo_module_0_stmt_69471;
 lo_module_0_stmt_69472;
 lo_module_0_stmt_69473;
 lo_module_0_stmt_69474;
 lo_module_0_stmt_69475;
 lo_module_0_stmt_69476;
 lo_module_0_stmt_69477;
 lo_module_0_stmt_69478;
 lo_module_0_stmt_69479;
 lo_module_0_stmt_69480;
 lo_module_0_stmt_69481;
 lo_module_0_stmt_69482;
 lo_module_0_stmt_69483;
 lo_module_0_stmt_69484;
 lo_module_0_stmt_69485;
 lo_module_0_stmt_69486;
 lo_module_0_stmt_69487;
 lo_module_0_stmt_69488;
 lo_module_0_stmt_69489;
 lo_module_0_stmt_69490;
 lo_module_0_stmt_69491;
 lo_module_0_stmt_69492;
 lo_module_0_stmt_69493;
 lo_module_0_stmt_69494;
 lo_module_0_stmt_69495;
 lo_module_0_stmt_69496;
 lo_module_0_stmt_69497;
 lo_module_0_stmt_69498;
 lo_module_0_stmt_69499;
 lo_module_0_stmt_88602;
 lo_module_0_stmt_90553;
 lo_module_0_stmt_92043;
 lo_module_0_stmt_89551;
 lo_module_0_stmt_89552;
 lo_module_0_stmt_89553;
 lo_module_0_stmt_92159;
 lo_module_0_stmt_89200;
 lo_module_0_stmt_20210;
 lo_module_0_stmt_20211].
Definition pmpaddr2_widths : seq (VarOrder.T * nat) := [::
 ((9863%num), 64);
 ((9454%num), 64);
 ((8088%num), 64);
 ((8811%num), 64);
 ((76317%num), 64);
 ((10466%num), 64);
 ((12530%num), 64);
 ((36047%num), 64);
 ((36053%num), 64);
 ((36058%num), 64);
 ((36064%num), 64);
 ((36070%num), 64);
 ((36101%num), 64);
 ((11452%num), 64);
 ((10353%num), 64);
 ((79062%num), 64)].
Definition pmpaddr1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22111;
 lo_module_0_stmt_22621;
 lo_module_0_stmt_23267;
 lo_module_0_stmt_93656;
 lo_module_0_stmt_94283;
 lo_module_0_stmt_92805;
 lo_module_0_stmt_93126;
 lo_module_0_stmt_92469;
 lo_module_0_stmt_69365;
 lo_module_0_stmt_69372;
 lo_module_0_stmt_69379;
 lo_module_0_stmt_69386;
 lo_module_0_stmt_69393;
 lo_module_0_stmt_69355;
 lo_module_0_stmt_91101;
 lo_module_0_stmt_54955;
 lo_module_0_stmt_69356;
 lo_module_0_stmt_69394;
 lo_module_0_stmt_69395;
 lo_module_0_stmt_69396;
 lo_module_0_stmt_69397;
 lo_module_0_stmt_69398;
 lo_module_0_stmt_69399;
 lo_module_0_stmt_69400;
 lo_module_0_stmt_69401;
 lo_module_0_stmt_69402;
 lo_module_0_stmt_69403;
 lo_module_0_stmt_69404;
 lo_module_0_stmt_69405;
 lo_module_0_stmt_69406;
 lo_module_0_stmt_69407;
 lo_module_0_stmt_69408;
 lo_module_0_stmt_69409;
 lo_module_0_stmt_69410;
 lo_module_0_stmt_69411;
 lo_module_0_stmt_69412;
 lo_module_0_stmt_69413;
 lo_module_0_stmt_69414;
 lo_module_0_stmt_69415;
 lo_module_0_stmt_69416;
 lo_module_0_stmt_69417;
 lo_module_0_stmt_69418;
 lo_module_0_stmt_69419;
 lo_module_0_stmt_69420;
 lo_module_0_stmt_69421;
 lo_module_0_stmt_69422;
 lo_module_0_stmt_88601;
 lo_module_0_stmt_90552;
 lo_module_0_stmt_92039;
 lo_module_0_stmt_89548;
 lo_module_0_stmt_89549;
 lo_module_0_stmt_89550;
 lo_module_0_stmt_92158;
 lo_module_0_stmt_89199;
 lo_module_0_stmt_19996;
 lo_module_0_stmt_19997].
Definition pmpaddr1_widths : seq (VarOrder.T * nat) := [::
 ((9864%num), 64);
 ((9456%num), 64);
 ((8090%num), 64);
 ((8812%num), 64);
 ((76318%num), 64);
 ((10469%num), 64);
 ((12531%num), 64);
 ((36118%num), 64);
 ((36124%num), 64);
 ((36129%num), 64);
 ((36135%num), 64);
 ((36141%num), 64);
 ((36172%num), 64);
 ((11454%num), 64);
 ((10354%num), 64);
 ((79227%num), 64)].
Definition pmpaddr0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22110;
 lo_module_0_stmt_22620;
 lo_module_0_stmt_23266;
 lo_module_0_stmt_93655;
 lo_module_0_stmt_94282;
 lo_module_0_stmt_92804;
 lo_module_0_stmt_93125;
 lo_module_0_stmt_92468;
 lo_module_0_stmt_69288;
 lo_module_0_stmt_69295;
 lo_module_0_stmt_69302;
 lo_module_0_stmt_69309;
 lo_module_0_stmt_69316;
 lo_module_0_stmt_69278;
 lo_module_0_stmt_91100;
 lo_module_0_stmt_54957;
 lo_module_0_stmt_69279;
 lo_module_0_stmt_69317;
 lo_module_0_stmt_69318;
 lo_module_0_stmt_69319;
 lo_module_0_stmt_69320;
 lo_module_0_stmt_69321;
 lo_module_0_stmt_69322;
 lo_module_0_stmt_69323;
 lo_module_0_stmt_69324;
 lo_module_0_stmt_69325;
 lo_module_0_stmt_69326;
 lo_module_0_stmt_69327;
 lo_module_0_stmt_69328;
 lo_module_0_stmt_69329;
 lo_module_0_stmt_69330;
 lo_module_0_stmt_69331;
 lo_module_0_stmt_69332;
 lo_module_0_stmt_69333;
 lo_module_0_stmt_69334;
 lo_module_0_stmt_69335;
 lo_module_0_stmt_69336;
 lo_module_0_stmt_69337;
 lo_module_0_stmt_69338;
 lo_module_0_stmt_69339;
 lo_module_0_stmt_69340;
 lo_module_0_stmt_69341;
 lo_module_0_stmt_69342;
 lo_module_0_stmt_69343;
 lo_module_0_stmt_69344;
 lo_module_0_stmt_69345;
 lo_module_0_stmt_88600;
 lo_module_0_stmt_90551;
 lo_module_0_stmt_92035;
 lo_module_0_stmt_89545;
 lo_module_0_stmt_89546;
 lo_module_0_stmt_89547;
 lo_module_0_stmt_92157;
 lo_module_0_stmt_89198;
 lo_module_0_stmt_20182;
 lo_module_0_stmt_20183].
Definition pmpaddr0_widths : seq (VarOrder.T * nat) := [::
 ((9865%num), 64);
 ((9458%num), 64);
 ((8092%num), 64);
 ((8813%num), 64);
 ((76319%num), 64);
 ((10472%num), 64);
 ((12532%num), 64);
 ((36189%num), 64);
 ((36195%num), 64);
 ((36200%num), 64);
 ((36206%num), 64);
 ((36212%num), 64);
 ((36243%num), 64);
 ((11456%num), 64);
 ((10355%num), 64);
 ((79089%num), 64)].
End CSRPortAddrWriteCones.

Module CSRPortAddrWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (8086%num); (8088%num); (8090%num); (8092%num); (8810%num); (8811%num); (8812%num); (8813%num);
 (9452%num); (9454%num); (9456%num); (9458%num); (9862%num); (9863%num); (9864%num); (9865%num);
 (10352%num); (10353%num); (10354%num); (10355%num); (10463%num); (10466%num); (10469%num); (10472%num);
 (11449%num); (11450%num); (11451%num); (11452%num); (11453%num); (11454%num); (11455%num); (11456%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (12529%num); (12530%num); (12531%num); (12532%num); (76039%num); (76316%num); (76317%num); (76318%num);
 (76319%num); (76549%num); (76550%num); (76551%num); (76552%num); (76553%num); (76554%num); (76555%num);
 (76556%num); (76557%num); (76559%num); (76561%num); (76563%num); (76565%num); (76567%num); (76569%num);
 (76571%num); (76573%num); (76575%num); (76577%num); (76579%num); (76581%num); (76583%num); (76585%num);
 (76589%num); (76591%num); (76593%num); (76595%num); (76597%num); (76599%num); (76601%num); (76603%num);
 (76605%num); (76607%num); (76609%num); (76652%num); (76654%num); (76656%num)].
Definition regs : seq VarOrder.T := [::
 (76549%num); (76550%num); (76551%num); (76552%num); (76553%num); (76554%num); (76555%num); (76556%num);
 (11449%num); (11451%num); (11453%num); (11455%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_54951; lo_module_0_stmt_69514; lo_module_0_stmt_69515; lo_module_0_stmt_69516; lo_module_0_stmt_55793; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326;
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
 lo_module_0_stmt_69517; lo_module_0_stmt_69518; lo_module_0_stmt_69519; lo_module_0_stmt_69521; lo_module_0_stmt_69522; lo_module_0_stmt_69523; lo_module_0_stmt_57004; lo_module_0_stmt_57005;
 lo_module_0_stmt_57006; lo_module_0_stmt_69524; lo_module_0_stmt_69525; lo_module_0_stmt_69526; lo_module_0_stmt_69528; lo_module_0_stmt_69529; lo_module_0_stmt_69530; lo_module_0_stmt_57014;
 lo_module_0_stmt_69531; lo_module_0_stmt_69532; lo_module_0_stmt_69533; lo_module_0_stmt_69535; lo_module_0_stmt_69536; lo_module_0_stmt_69537; lo_module_0_stmt_58222; lo_module_0_stmt_26415;
 lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423;
 lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431;
 lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439;
 lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_26446; lo_module_0_stmt_28727;
 lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735;
 lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743;
 lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751;
 lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757; lo_module_0_stmt_28758; lo_module_0_stmt_58223;
 lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_69538; lo_module_0_stmt_69539; lo_module_0_stmt_69540; lo_module_0_stmt_69542; lo_module_0_stmt_69543; lo_module_0_stmt_69544;
 lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_69545; lo_module_0_stmt_69546; lo_module_0_stmt_69547; lo_module_0_stmt_69503; lo_module_0_stmt_69504;
 lo_module_0_stmt_69505; lo_module_0_stmt_69507; lo_module_0_stmt_69506; lo_module_0_stmt_69508; lo_module_0_stmt_69509; lo_module_0_stmt_19937; lo_module_0_stmt_19723; lo_module_0_stmt_19777;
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
 lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19771; lo_module_0_stmt_20114; lo_module_0_stmt_20115; lo_module_0_stmt_20116; lo_module_0_stmt_20117; lo_module_0_stmt_54953;
 lo_module_0_stmt_69437; lo_module_0_stmt_69438; lo_module_0_stmt_69439; lo_module_0_stmt_69440; lo_module_0_stmt_69441; lo_module_0_stmt_69442; lo_module_0_stmt_69444; lo_module_0_stmt_69445;
 lo_module_0_stmt_69446; lo_module_0_stmt_69447; lo_module_0_stmt_69448; lo_module_0_stmt_69449; lo_module_0_stmt_69451; lo_module_0_stmt_69452; lo_module_0_stmt_69453; lo_module_0_stmt_69454;
 lo_module_0_stmt_69455; lo_module_0_stmt_69456; lo_module_0_stmt_69458; lo_module_0_stmt_69459; lo_module_0_stmt_69460; lo_module_0_stmt_69461; lo_module_0_stmt_69462; lo_module_0_stmt_69463;
 lo_module_0_stmt_69465; lo_module_0_stmt_69466; lo_module_0_stmt_69467; lo_module_0_stmt_69468; lo_module_0_stmt_69469; lo_module_0_stmt_69470; lo_module_0_stmt_69426; lo_module_0_stmt_69427;
 lo_module_0_stmt_69428; lo_module_0_stmt_69430; lo_module_0_stmt_69429; lo_module_0_stmt_69431; lo_module_0_stmt_69432; lo_module_0_stmt_19769; lo_module_0_stmt_20207; lo_module_0_stmt_20208;
 lo_module_0_stmt_20209; lo_module_0_stmt_20210; lo_module_0_stmt_54955; lo_module_0_stmt_69360; lo_module_0_stmt_69361; lo_module_0_stmt_69362; lo_module_0_stmt_69363; lo_module_0_stmt_69364;
 lo_module_0_stmt_69365; lo_module_0_stmt_69367; lo_module_0_stmt_69368; lo_module_0_stmt_69369; lo_module_0_stmt_69370; lo_module_0_stmt_69371; lo_module_0_stmt_69372; lo_module_0_stmt_69374;
 lo_module_0_stmt_69375; lo_module_0_stmt_69376; lo_module_0_stmt_69377; lo_module_0_stmt_69378; lo_module_0_stmt_69379; lo_module_0_stmt_69381; lo_module_0_stmt_69382; lo_module_0_stmt_69383;
 lo_module_0_stmt_69384; lo_module_0_stmt_69385; lo_module_0_stmt_69386; lo_module_0_stmt_69388; lo_module_0_stmt_69389; lo_module_0_stmt_69390; lo_module_0_stmt_69391; lo_module_0_stmt_69392;
 lo_module_0_stmt_69393; lo_module_0_stmt_69349; lo_module_0_stmt_69350; lo_module_0_stmt_69351; lo_module_0_stmt_69353; lo_module_0_stmt_69352; lo_module_0_stmt_69354; lo_module_0_stmt_69355;
 lo_module_0_stmt_19767; lo_module_0_stmt_19993; lo_module_0_stmt_19994; lo_module_0_stmt_19995; lo_module_0_stmt_19996; lo_module_0_stmt_54957; lo_module_0_stmt_69283; lo_module_0_stmt_69284;
 lo_module_0_stmt_69285; lo_module_0_stmt_69286; lo_module_0_stmt_69287; lo_module_0_stmt_69288; lo_module_0_stmt_69290; lo_module_0_stmt_69291; lo_module_0_stmt_69292; lo_module_0_stmt_69293;
 lo_module_0_stmt_69294; lo_module_0_stmt_69295; lo_module_0_stmt_69297; lo_module_0_stmt_69298; lo_module_0_stmt_69299; lo_module_0_stmt_69300; lo_module_0_stmt_69301; lo_module_0_stmt_69302;
 lo_module_0_stmt_69304; lo_module_0_stmt_69305; lo_module_0_stmt_69306; lo_module_0_stmt_69307; lo_module_0_stmt_69308; lo_module_0_stmt_69309; lo_module_0_stmt_69311; lo_module_0_stmt_69312;
 lo_module_0_stmt_69313; lo_module_0_stmt_69314; lo_module_0_stmt_69315; lo_module_0_stmt_69316; lo_module_0_stmt_69272; lo_module_0_stmt_69273; lo_module_0_stmt_69274; lo_module_0_stmt_69276;
 lo_module_0_stmt_69275; lo_module_0_stmt_69277; lo_module_0_stmt_69278; lo_module_0_stmt_19765; lo_module_0_stmt_20179; lo_module_0_stmt_20180; lo_module_0_stmt_20181; lo_module_0_stmt_20182].
Definition positions : seq nat := [::
 54951; 69514; 69515; 69516; 55793; 28322; 28324; 28326;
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
 69517; 69518; 69519; 69521; 69522; 69523; 57004; 57005;
 57006; 69524; 69525; 69526; 69528; 69529; 69530; 57014;
 69531; 69532; 69533; 69535; 69536; 69537; 58222; 26415;
 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423;
 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431;
 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439;
 26440; 26441; 26442; 26443; 26444; 26445; 26446; 28727;
 28728; 28729; 28730; 28731; 28732; 28733; 28734; 28735;
 28736; 28737; 28738; 28739; 28740; 28741; 28742; 28743;
 28744; 28745; 28746; 28747; 28748; 28749; 28750; 28751;
 28752; 28753; 28754; 28755; 28756; 28757; 28758; 58223;
 58224; 58225; 69538; 69539; 69540; 69542; 69543; 69544;
 59433; 59434; 59435; 69545; 69546; 69547; 69503; 69504;
 69505; 69507; 69506; 69508; 69509; 19937; 19723; 19777;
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
 19947; 19948; 19771; 20114; 20115; 20116; 20117; 54953;
 69437; 69438; 69439; 69440; 69441; 69442; 69444; 69445;
 69446; 69447; 69448; 69449; 69451; 69452; 69453; 69454;
 69455; 69456; 69458; 69459; 69460; 69461; 69462; 69463;
 69465; 69466; 69467; 69468; 69469; 69470; 69426; 69427;
 69428; 69430; 69429; 69431; 69432; 19769; 20207; 20208;
 20209; 20210; 54955; 69360; 69361; 69362; 69363; 69364;
 69365; 69367; 69368; 69369; 69370; 69371; 69372; 69374;
 69375; 69376; 69377; 69378; 69379; 69381; 69382; 69383;
 69384; 69385; 69386; 69388; 69389; 69390; 69391; 69392;
 69393; 69349; 69350; 69351; 69353; 69352; 69354; 69355;
 19767; 19993; 19994; 19995; 19996; 54957; 69283; 69284;
 69285; 69286; 69287; 69288; 69290; 69291; 69292; 69293;
 69294; 69295; 69297; 69298; 69299; 69300; 69301; 69302;
 69304; 69305; 69306; 69307; 69308; 69309; 69311; 69312;
 69313; 69314; 69315; 69316; 69272; 69273; 69274; 69276;
 69275; 69277; 69278; 19765; 20179; 20180; 20181; 20182;
 22113; 22623; 23269; 93658; 94285; 92807; 93128; 92471;
 69519; 69526; 69533; 69540; 69547; 69509; 91103; 54951;
 69510; 69548; 69549; 69550; 69551; 69552; 69553; 69554;
 69555; 69556; 69557; 69558; 69559; 69560; 69561; 69562;
 69563; 69564; 69565; 69566; 69567; 69568; 69569; 69570;
 69571; 69572; 69573; 69574; 69575; 69576; 88603; 90554;
 92047; 89554; 89555; 89556; 92160; 89201; 20117; 20118;
 22112; 22622; 23268; 93657; 94284; 92806; 93127; 92470;
 69442; 69449; 69456; 69463; 69470; 69432; 91102; 54953;
 69433; 69471; 69472; 69473; 69474; 69475; 69476; 69477;
 69478; 69479; 69480; 69481; 69482; 69483; 69484; 69485;
 69486; 69487; 69488; 69489; 69490; 69491; 69492; 69493;
 69494; 69495; 69496; 69497; 69498; 69499; 88602; 90553;
 92043; 89551; 89552; 89553; 92159; 89200; 20210; 20211;
 22111; 22621; 23267; 93656; 94283; 92805; 93126; 92469;
 69365; 69372; 69379; 69386; 69393; 69355; 91101; 54955;
 69356; 69394; 69395; 69396; 69397; 69398; 69399; 69400;
 69401; 69402; 69403; 69404; 69405; 69406; 69407; 69408;
 69409; 69410; 69411; 69412; 69413; 69414; 69415; 69416;
 69417; 69418; 69419; 69420; 69421; 69422; 88601; 90552;
 92039; 89548; 89549; 89550; 92158; 89199; 19996; 19997;
 22110; 22620; 23266; 93655; 94282; 92804; 93125; 92468;
 69288; 69295; 69302; 69309; 69316; 69278; 91100; 54957;
 69279; 69317; 69318; 69319; 69320; 69321; 69322; 69323;
 69324; 69325; 69326; 69327; 69328; 69329; 69330; 69331;
 69332; 69333; 69334; 69335; 69336; 69337; 69338; 69339;
 69340; 69341; 69342; 69343; 69344; 69345; 88600; 90551;
 92035; 89545; 89546; 89547; 92157; 89198; 20182; 20183].
Definition statements := type_slice ++ CSRPortAddrWriteCones.pmpaddr3_slice ++ CSRPortAddrWriteCones.pmpaddr2_slice ++ CSRPortAddrWriteCones.pmpaddr1_slice ++ CSRPortAddrWriteCones.pmpaddr0_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortAddrWriteCones.pmpaddr3_widths ++ CSRPortAddrWriteCones.pmpaddr2_widths ++ CSRPortAddrWriteCones.pmpaddr1_widths ++ CSRPortAddrWriteCones.pmpaddr0_widths.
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
End CSRPortAddrWriteCertificate.

Module CSRPortAddrWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortAddrWriteCertificate.type_slice CSRPortAddrWriteCertificate.leaves CSRPortAddrWriteCertificate.required CSRPortAddrWriteCertificate.positions CSRPortAddrWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortAddrWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortAddrWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortAddrWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortAddrWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortAddrWriteCertificate.leaves te CSRPortAddrWriteCertificate.initial ->
 CSRPortAddrWriteCones.widths te CSRPortAddrWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortAddrWriteCertificate.type_slice CSRPortAddrWriteCertificate.leaves CSRPortAddrWriteCertificate.initial Nodes CSRPortAddrWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortAddrWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortAddrWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortAddrWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortAddrWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortAddrWriteCones.widths te CSRPortAddrWriteCertificate.required /\
 CSRPortAddrWriteCones.equations choices phase te s CSRPortAddrWriteCones.pmpaddr3_slice /\
 CSRPortAddrWriteCones.equations choices phase te s CSRPortAddrWriteCones.pmpaddr2_slice /\
 CSRPortAddrWriteCones.equations choices phase te s CSRPortAddrWriteCones.pmpaddr1_slice /\
 CSRPortAddrWriteCones.equations choices phase te s CSRPortAddrWriteCones.pmpaddr0_slice.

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
 have All st : List.In st CSRPortAddrWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortAddrWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortAddrWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortAddrWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortAddrWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortAddrWriteCertificate.initial Frame).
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
End CSRPortAddrWriteEvaluation.

Module CSRPortAddrBindings.

Definition pmpaddr3_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76671%num))).
Lemma pmpaddr3_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76549%num) 64 (76043%num) 19649 22842 pmpaddr3_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr3_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76549%num)).
Lemma pmpaddr3_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76550%num) 64 (76043%num) 21616 22910 pmpaddr3_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr3_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11999%num)) (@Eref VarOrder.T (11998%num))).
Lemma pmpaddr3_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11449%num) 64 (10445%num) 88932 90823 pmpaddr3_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr2_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76672%num))).
Lemma pmpaddr2_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76551%num) 64 (76043%num) 19648 22841 pmpaddr2_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr2_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76551%num)).
Lemma pmpaddr2_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76552%num) 64 (76043%num) 21615 22909 pmpaddr2_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr2_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12001%num)) (@Eref VarOrder.T (12000%num))).
Lemma pmpaddr2_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11451%num) 64 (10445%num) 88931 90822 pmpaddr2_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr1_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76673%num))).
Lemma pmpaddr1_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76553%num) 64 (76043%num) 19647 22840 pmpaddr1_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr1_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76553%num)).
Lemma pmpaddr1_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76554%num) 64 (76043%num) 21614 22908 pmpaddr1_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr1_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12003%num)) (@Eref VarOrder.T (12002%num))).
Lemma pmpaddr1_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11453%num) 64 (10445%num) 88930 90821 pmpaddr1_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr0_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76674%num))).
Lemma pmpaddr0_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76555%num) 64 (76043%num) 19646 22839 pmpaddr0_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr0_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76555%num)).
Lemma pmpaddr0_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76556%num) 64 (76043%num) 21613 22907 pmpaddr0_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition pmpaddr0_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12005%num)) (@Eref VarOrder.T (12004%num))).
Lemma pmpaddr0_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11455%num) 64 (10445%num) 88929 90820 pmpaddr0_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortAddrBindings.

Module GroupWrites.
Import CSRPortData.CSRPortData CSRPortAddrWriteCones CSRPortWrites.CSRPortWrites.
(* The reference effect is selected from six masked write ports by the
   generated decode tree. None means the old register value is selected. *)
Definition pmpaddr3_write (s : Store.t) : option bits :=
 let e36002 := choose s (35968%num) (Some (Store.acc (36030%num) s)) None in
 let e36001 := choose s (30706%num) e36002 None in
 let e36000 := choose s (30666%num) e36001 None in
 let e35994 := choose s (30588%num) e36000 None in
 let e35998 := choose s (28939%num) (Some (Store.acc (35999%num) s)) e35994 in
 let e35997 := choose s (28545%num) e35998 e35994 in
 let e35996 := choose s (28538%num) e35997 e35994 in
 let e35995 := choose s (28500%num) e35996 e35994 in
 let e35988 := choose s (28418%num) e35995 e35994 in
 let e35992 := choose s (26769%num) (Some (Store.acc (35993%num) s)) e35988 in
 let e35991 := choose s (26375%num) e35992 e35988 in
 let e35990 := choose s (26368%num) e35991 e35988 in
 let e35989 := choose s (26329%num) e35990 e35988 in
 let e35983 := choose s (26247%num) e35989 e35988 in
 let e35986 := choose s (24564%num) (Some (Store.acc (35987%num) s)) e35983 in
 let e35985 := choose s (24168%num) e35986 e35983 in
 let e35984 := choose s (24129%num) e35985 e35983 in
 let e35977 := choose s (24051%num) e35984 e35983 in
 let e35981 := choose s (22402%num) (Some (Store.acc (35982%num) s)) e35977 in
 let e35980 := choose s (22008%num) e35981 e35977 in
 let e35979 := choose s (22003%num) e35980 e35977 in
 let e35978 := choose s (21965%num) e35979 e35977 in
 let e35971 := choose s (21887%num) e35978 e35977 in
 let e35975 := choose s (20070%num) (Some (Store.acc (35976%num) s)) e35971 in
 let e35974 := choose s (19676%num) e35975 e35971 in
 let e35973 := choose s (19670%num) e35974 e35971 in
 let e35972 := choose s (19631%num) e35973 e35971 in
 let e35970 := choose s (19553%num) e35972 e35971 in
 let e35969 := choose s (11610%num) e35970 None in
 e35969.
Lemma pmpaddr3_paths choices phase te s prior recent :
 equations choices phase te s pmpaddr3_slice -> widths te pmpaddr3_widths ->
 TE.vtyp (76549%num) te = Fuint 64 -> TE.vtyp (76550%num) te = Fuint 64 ->
 TE.vtyp (11449%num) te = Fuint 64 ->
 related prior recent s (76549%num) (76550%num) (11449%num) (79132%num) (79131%num) ->
 aligns prior s (79132%num) (79131%num) (pmpaddr3_write s) ->
 Store.acc (9957%num) s = [::true] /\
 wire te s (11999%num) (zeros 64) /\
 wire te s (11998%num) (Store.acc (76550%num) s) /\
 wire te s (76671%num) (choose s (79132%num) (Store.acc (79131%num) s) (Store.acc (76549%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76537 : wire te s (76549%num) (Store.acc (76549%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76538 : wire te s (76550%num) (resolve (pending prior (79132%num) (79131%num)) old) := conj Td Delay.
 have H11449 : wire te s (11449%num) old := conj Tr Ref.
 destruct T as [T9862 T].
 destruct T as [T9452 T].
 destruct T as [T8086 T].
 destruct T as [T8810 T].
 destruct T as [T76304 T].
 destruct T as [T10463 T].
 destruct T as [T12529 T].
 destruct T as [T35976 T].
 destruct T as [T35982 T].
 destruct T as [T35987 T].
 destruct T as [T35993 T].
 destruct T as [T35999 T].
 destruct T as [T36030 T].
 destruct T as [T11450 T].
 destruct T as [T10352 T].
 destruct T as [T79119 T].
 destruct E as [E76875 E].
 destruct E as [E76304 E].
 destruct E as [E8810 E].
 destruct E as [E8085 E].
 destruct E as [E8086 E].
 destruct E as [E9451 E].
 destruct E as [E9452 E].
 destruct E as [E9862 E].
 destruct E as [E35976 E].
 destruct E as [E35982 E].
 destruct E as [E35987 E].
 destruct E as [E35993 E].
 destruct E as [E35999 E].
 destruct E as [E36030 E].
 destruct E as [E11450 E].
 destruct E as [E21256 E].
 destruct E as [E36002 E].
 destruct E as [E36001 E].
 destruct E as [E36000 E].
 destruct E as [E35994 E].
 destruct E as [E35998 E].
 destruct E as [E35997 E].
 destruct E as [E35996 E].
 destruct E as [E35995 E].
 destruct E as [E35988 E].
 destruct E as [E35992 E].
 destruct E as [E35991 E].
 destruct E as [E35990 E].
 destruct E as [E35989 E].
 destruct E as [E35983 E].
 destruct E as [E35986 E].
 destruct E as [E35985 E].
 destruct E as [E35984 E].
 destruct E as [E35977 E].
 destruct E as [E35981 E].
 destruct E as [E35980 E].
 destruct E as [E35979 E].
 destruct E as [E35978 E].
 destruct E as [E35971 E].
 destruct E as [E35975 E].
 destruct E as [E35974 E].
 destruct E as [E35973 E].
 destruct E as [E35972 E].
 destruct E as [E35970 E].
 destruct E as [E35969 E].
 destruct E as [E13728 E].
 destruct E as [E12529 E].
 destruct E as [E10463 E].
 destruct E as [E9957 E].
 destruct E as [E13414 E].
 destruct E as [E13413 E].
 destruct E as [E11999 E].
 destruct E as [E10352 E].
 destruct E as [E11998 E].
 destruct E as [E79119 E].
 destruct E as [E76659 E].
 have H76875 := alias choices phase te s (76887%num) (76550%num) _ E76875 H76538.
 have H76304 := connect choices phase te s (76316%num) (76887%num) _ E76304 T76304 H76875.
 have H8810 := connect choices phase te s (8810%num) (76316%num) _ E8810 T8810 H76304.
 have H8085 := alias choices phase te s (8085%num) (8810%num) _ E8085 H8810.
 have H8086 := connect choices phase te s (8086%num) (8085%num) _ E8086 T8086 H8085.
 have H9451 := alias choices phase te s (9451%num) (8086%num) _ E9451 H8086.
 have H9452 := connect choices phase te s (9452%num) (9451%num) _ E9452 T9452 H9451.
 have H9862 := connect choices phase te s (9862%num) (9452%num) _ E9862 T9862 H9452.
 have H35976 := leaf choices phase te s (35976%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36024%num)) (@Eref VarOrder.T (36023%num))) E35976 T35976.
 have H35982 := leaf choices phase te s (35982%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36019%num)) (@Eref VarOrder.T (36018%num))) E35982 T35982.
 have H35987 := leaf choices phase te s (35987%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36014%num)) (@Eref VarOrder.T (36013%num))) E35987 T35987.
 have H35993 := leaf choices phase te s (35993%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36009%num)) (@Eref VarOrder.T (36008%num))) E35993 T35993.
 have H35999 := leaf choices phase te s (35999%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36004%num)) (@Eref VarOrder.T (36003%num))) E35999 T35999.
 have H36030 := leaf choices phase te s (36030%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36032%num)) (@Eref VarOrder.T (36031%num))) E36030 T36030.
 have H11450 := connect choices phase te s (11450%num) (11449%num) _ E11450 T11450 H11449.
 have H21256 := alias choices phase te s (21256%num) (11450%num) _ E21256 H11450.
 pose e36002 := choose s (35968%num) (Some (Store.acc (36030%num) s)) None.
 have H36002 := branch choices phase te s (36002%num) (35968%num) (36030%num) (21256%num) (Some (Store.acc (36030%num) s)) None old E36002 H36030 H21256.
 pose e36001 := choose s (30706%num) e36002 None.
 have H36001 := branch choices phase te s (36001%num) (30706%num) (36002%num) (21256%num) e36002 None old E36001 H36002 H21256.
 pose e36000 := choose s (30666%num) e36001 None.
 have H36000 := branch choices phase te s (36000%num) (30666%num) (36001%num) (21256%num) e36001 None old E36000 H36001 H21256.
 pose e35994 := choose s (30588%num) e36000 None.
 have H35994 := branch choices phase te s (35994%num) (30588%num) (36000%num) (21256%num) e36000 None old E35994 H36000 H21256.
 pose e35998 := choose s (28939%num) (Some (Store.acc (35999%num) s)) e35994.
 have H35998 := branch choices phase te s (35998%num) (28939%num) (35999%num) (35994%num) (Some (Store.acc (35999%num) s)) e35994 old E35998 H35999 H35994.
 pose e35997 := choose s (28545%num) e35998 e35994.
 have H35997 := branch choices phase te s (35997%num) (28545%num) (35998%num) (35994%num) e35998 e35994 old E35997 H35998 H35994.
 pose e35996 := choose s (28538%num) e35997 e35994.
 have H35996 := branch choices phase te s (35996%num) (28538%num) (35997%num) (35994%num) e35997 e35994 old E35996 H35997 H35994.
 pose e35995 := choose s (28500%num) e35996 e35994.
 have H35995 := branch choices phase te s (35995%num) (28500%num) (35996%num) (35994%num) e35996 e35994 old E35995 H35996 H35994.
 pose e35988 := choose s (28418%num) e35995 e35994.
 have H35988 := branch choices phase te s (35988%num) (28418%num) (35995%num) (35994%num) e35995 e35994 old E35988 H35995 H35994.
 pose e35992 := choose s (26769%num) (Some (Store.acc (35993%num) s)) e35988.
 have H35992 := branch choices phase te s (35992%num) (26769%num) (35993%num) (35988%num) (Some (Store.acc (35993%num) s)) e35988 old E35992 H35993 H35988.
 pose e35991 := choose s (26375%num) e35992 e35988.
 have H35991 := branch choices phase te s (35991%num) (26375%num) (35992%num) (35988%num) e35992 e35988 old E35991 H35992 H35988.
 pose e35990 := choose s (26368%num) e35991 e35988.
 have H35990 := branch choices phase te s (35990%num) (26368%num) (35991%num) (35988%num) e35991 e35988 old E35990 H35991 H35988.
 pose e35989 := choose s (26329%num) e35990 e35988.
 have H35989 := branch choices phase te s (35989%num) (26329%num) (35990%num) (35988%num) e35990 e35988 old E35989 H35990 H35988.
 pose e35983 := choose s (26247%num) e35989 e35988.
 have H35983 := branch choices phase te s (35983%num) (26247%num) (35989%num) (35988%num) e35989 e35988 old E35983 H35989 H35988.
 pose e35986 := choose s (24564%num) (Some (Store.acc (35987%num) s)) e35983.
 have H35986 := branch choices phase te s (35986%num) (24564%num) (35987%num) (35983%num) (Some (Store.acc (35987%num) s)) e35983 old E35986 H35987 H35983.
 pose e35985 := choose s (24168%num) e35986 e35983.
 have H35985 := branch choices phase te s (35985%num) (24168%num) (35986%num) (35983%num) e35986 e35983 old E35985 H35986 H35983.
 pose e35984 := choose s (24129%num) e35985 e35983.
 have H35984 := branch choices phase te s (35984%num) (24129%num) (35985%num) (35983%num) e35985 e35983 old E35984 H35985 H35983.
 pose e35977 := choose s (24051%num) e35984 e35983.
 have H35977 := branch choices phase te s (35977%num) (24051%num) (35984%num) (35983%num) e35984 e35983 old E35977 H35984 H35983.
 pose e35981 := choose s (22402%num) (Some (Store.acc (35982%num) s)) e35977.
 have H35981 := branch choices phase te s (35981%num) (22402%num) (35982%num) (35977%num) (Some (Store.acc (35982%num) s)) e35977 old E35981 H35982 H35977.
 pose e35980 := choose s (22008%num) e35981 e35977.
 have H35980 := branch choices phase te s (35980%num) (22008%num) (35981%num) (35977%num) e35981 e35977 old E35980 H35981 H35977.
 pose e35979 := choose s (22003%num) e35980 e35977.
 have H35979 := branch choices phase te s (35979%num) (22003%num) (35980%num) (35977%num) e35980 e35977 old E35979 H35980 H35977.
 pose e35978 := choose s (21965%num) e35979 e35977.
 have H35978 := branch choices phase te s (35978%num) (21965%num) (35979%num) (35977%num) e35979 e35977 old E35978 H35979 H35977.
 pose e35971 := choose s (21887%num) e35978 e35977.
 have H35971 := branch choices phase te s (35971%num) (21887%num) (35978%num) (35977%num) e35978 e35977 old E35971 H35978 H35977.
 pose e35975 := choose s (20070%num) (Some (Store.acc (35976%num) s)) e35971.
 have H35975 := branch choices phase te s (35975%num) (20070%num) (35976%num) (35971%num) (Some (Store.acc (35976%num) s)) e35971 old E35975 H35976 H35971.
 pose e35974 := choose s (19676%num) e35975 e35971.
 have H35974 := branch choices phase te s (35974%num) (19676%num) (35975%num) (35971%num) e35975 e35971 old E35974 H35975 H35971.
 pose e35973 := choose s (19670%num) e35974 e35971.
 have H35973 := branch choices phase te s (35973%num) (19670%num) (35974%num) (35971%num) e35974 e35971 old E35973 H35974 H35971.
 pose e35972 := choose s (19631%num) e35973 e35971.
 have H35972 := branch choices phase te s (35972%num) (19631%num) (35973%num) (35971%num) e35973 e35971 old E35972 H35973 H35971.
 pose e35970 := choose s (19553%num) e35972 e35971.
 have H35970 := branch choices phase te s (35970%num) (19553%num) (35972%num) (35971%num) e35972 e35971 old E35970 H35972 H35971.
 pose e35969 := choose s (11610%num) e35970 None.
 have H35969 := branch choices phase te s (35969%num) (11610%num) (35970%num) (21256%num) e35970 None old E35969 H35970 H21256.
 change (wire te s (35969%num) (resolve (pmpaddr3_write s) old)) in H35969.
 rewrite -Match in H35969.
 have H13728 := alias choices phase te s (13728%num) (35969%num) _ E13728 H35969.
 have H12529 := connect choices phase te s (12529%num) (13728%num) _ E12529 T12529 H13728.
 have H10463 := connect choices phase te s (10463%num) (12529%num) _ E10463 T10463 H12529.
 have H9957 := compare choices phase te s (9957%num) (9862%num) (10463%num) _ _ E9957 H9862 H10463 Logic.eq_refl.
 have H13414 : wire te s (13414%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13414%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13414 Logic.eq_refl.
 have H13413 := alias choices phase te s (13413%num) (13414%num) _ E13413 H13414.
 have H11999 := alias choices phase te s (11999%num) (13413%num) _ E11999 H13413.
 have H10352 := connect choices phase te s (10352%num) (9862%num) _ E10352 T10352 H9862.
 have H11998 := select choices phase te s (11998%num) (10430%num) (10352%num) (12529%num) _ _ E11998 H10352 H12529.
 have H79119 := leaf choices phase te s (79131%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79134%num)) (@Eref VarOrder.T (79133%num))) E79119 T79119.
 have H76659 := select choices phase te s (76671%num) (79132%num) (79131%num) (76549%num) _ _ E76659 H79119 H76537.
 split; first exact H9957. split; first exact H11999. split; last exact H76659.
 destruct H11998 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition pmpaddr2_write (s : Store.t) : option bits :=
 let e36073 := choose s (36039%num) (Some (Store.acc (36101%num) s)) None in
 let e36072 := choose s (30706%num) e36073 None in
 let e36071 := choose s (30666%num) e36072 None in
 let e36065 := choose s (30588%num) e36071 None in
 let e36069 := choose s (28944%num) (Some (Store.acc (36070%num) s)) e36065 in
 let e36068 := choose s (28545%num) e36069 e36065 in
 let e36067 := choose s (28538%num) e36068 e36065 in
 let e36066 := choose s (28500%num) e36067 e36065 in
 let e36059 := choose s (28418%num) e36066 e36065 in
 let e36063 := choose s (26774%num) (Some (Store.acc (36064%num) s)) e36059 in
 let e36062 := choose s (26375%num) e36063 e36059 in
 let e36061 := choose s (26368%num) e36062 e36059 in
 let e36060 := choose s (26329%num) e36061 e36059 in
 let e36054 := choose s (26247%num) e36060 e36059 in
 let e36057 := choose s (24569%num) (Some (Store.acc (36058%num) s)) e36054 in
 let e36056 := choose s (24168%num) e36057 e36054 in
 let e36055 := choose s (24129%num) e36056 e36054 in
 let e36048 := choose s (24051%num) e36055 e36054 in
 let e36052 := choose s (22407%num) (Some (Store.acc (36053%num) s)) e36048 in
 let e36051 := choose s (22008%num) e36052 e36048 in
 let e36050 := choose s (22003%num) e36051 e36048 in
 let e36049 := choose s (21965%num) e36050 e36048 in
 let e36042 := choose s (21887%num) e36049 e36048 in
 let e36046 := choose s (20075%num) (Some (Store.acc (36047%num) s)) e36042 in
 let e36045 := choose s (19676%num) e36046 e36042 in
 let e36044 := choose s (19670%num) e36045 e36042 in
 let e36043 := choose s (19631%num) e36044 e36042 in
 let e36041 := choose s (19553%num) e36043 e36042 in
 let e36040 := choose s (11610%num) e36041 None in
 e36040.
Lemma pmpaddr2_paths choices phase te s prior recent :
 equations choices phase te s pmpaddr2_slice -> widths te pmpaddr2_widths ->
 TE.vtyp (76551%num) te = Fuint 64 -> TE.vtyp (76552%num) te = Fuint 64 ->
 TE.vtyp (11451%num) te = Fuint 64 ->
 related prior recent s (76551%num) (76552%num) (11451%num) (79063%num) (79062%num) ->
 aligns prior s (79063%num) (79062%num) (pmpaddr2_write s) ->
 Store.acc (9960%num) s = [::true] /\
 wire te s (12001%num) (zeros 64) /\
 wire te s (12000%num) (Store.acc (76552%num) s) /\
 wire te s (76672%num) (choose s (79063%num) (Store.acc (79062%num) s) (Store.acc (76551%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76539 : wire te s (76551%num) (Store.acc (76551%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76540 : wire te s (76552%num) (resolve (pending prior (79063%num) (79062%num)) old) := conj Td Delay.
 have H11451 : wire te s (11451%num) old := conj Tr Ref.
 destruct T as [T9863 T].
 destruct T as [T9454 T].
 destruct T as [T8088 T].
 destruct T as [T8811 T].
 destruct T as [T76305 T].
 destruct T as [T10466 T].
 destruct T as [T12530 T].
 destruct T as [T36047 T].
 destruct T as [T36053 T].
 destruct T as [T36058 T].
 destruct T as [T36064 T].
 destruct T as [T36070 T].
 destruct T as [T36101 T].
 destruct T as [T11452 T].
 destruct T as [T10353 T].
 destruct T as [T79050 T].
 destruct E as [E76876 E].
 destruct E as [E76305 E].
 destruct E as [E8811 E].
 destruct E as [E8087 E].
 destruct E as [E8088 E].
 destruct E as [E9453 E].
 destruct E as [E9454 E].
 destruct E as [E9863 E].
 destruct E as [E36047 E].
 destruct E as [E36053 E].
 destruct E as [E36058 E].
 destruct E as [E36064 E].
 destruct E as [E36070 E].
 destruct E as [E36101 E].
 destruct E as [E11452 E].
 destruct E as [E21259 E].
 destruct E as [E36073 E].
 destruct E as [E36072 E].
 destruct E as [E36071 E].
 destruct E as [E36065 E].
 destruct E as [E36069 E].
 destruct E as [E36068 E].
 destruct E as [E36067 E].
 destruct E as [E36066 E].
 destruct E as [E36059 E].
 destruct E as [E36063 E].
 destruct E as [E36062 E].
 destruct E as [E36061 E].
 destruct E as [E36060 E].
 destruct E as [E36054 E].
 destruct E as [E36057 E].
 destruct E as [E36056 E].
 destruct E as [E36055 E].
 destruct E as [E36048 E].
 destruct E as [E36052 E].
 destruct E as [E36051 E].
 destruct E as [E36050 E].
 destruct E as [E36049 E].
 destruct E as [E36042 E].
 destruct E as [E36046 E].
 destruct E as [E36045 E].
 destruct E as [E36044 E].
 destruct E as [E36043 E].
 destruct E as [E36041 E].
 destruct E as [E36040 E].
 destruct E as [E13729 E].
 destruct E as [E12530 E].
 destruct E as [E10466 E].
 destruct E as [E9960 E].
 destruct E as [E13416 E].
 destruct E as [E13415 E].
 destruct E as [E12001 E].
 destruct E as [E10353 E].
 destruct E as [E12000 E].
 destruct E as [E79050 E].
 destruct E as [E76660 E].
 have H76876 := alias choices phase te s (76888%num) (76552%num) _ E76876 H76540.
 have H76305 := connect choices phase te s (76317%num) (76888%num) _ E76305 T76305 H76876.
 have H8811 := connect choices phase te s (8811%num) (76317%num) _ E8811 T8811 H76305.
 have H8087 := alias choices phase te s (8087%num) (8811%num) _ E8087 H8811.
 have H8088 := connect choices phase te s (8088%num) (8087%num) _ E8088 T8088 H8087.
 have H9453 := alias choices phase te s (9453%num) (8088%num) _ E9453 H8088.
 have H9454 := connect choices phase te s (9454%num) (9453%num) _ E9454 T9454 H9453.
 have H9863 := connect choices phase te s (9863%num) (9454%num) _ E9863 T9863 H9454.
 have H36047 := leaf choices phase te s (36047%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36095%num)) (@Eref VarOrder.T (36094%num))) E36047 T36047.
 have H36053 := leaf choices phase te s (36053%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36090%num)) (@Eref VarOrder.T (36089%num))) E36053 T36053.
 have H36058 := leaf choices phase te s (36058%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36085%num)) (@Eref VarOrder.T (36084%num))) E36058 T36058.
 have H36064 := leaf choices phase te s (36064%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36080%num)) (@Eref VarOrder.T (36079%num))) E36064 T36064.
 have H36070 := leaf choices phase te s (36070%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36075%num)) (@Eref VarOrder.T (36074%num))) E36070 T36070.
 have H36101 := leaf choices phase te s (36101%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36103%num)) (@Eref VarOrder.T (36102%num))) E36101 T36101.
 have H11452 := connect choices phase te s (11452%num) (11451%num) _ E11452 T11452 H11451.
 have H21259 := alias choices phase te s (21259%num) (11452%num) _ E21259 H11452.
 pose e36073 := choose s (36039%num) (Some (Store.acc (36101%num) s)) None.
 have H36073 := branch choices phase te s (36073%num) (36039%num) (36101%num) (21259%num) (Some (Store.acc (36101%num) s)) None old E36073 H36101 H21259.
 pose e36072 := choose s (30706%num) e36073 None.
 have H36072 := branch choices phase te s (36072%num) (30706%num) (36073%num) (21259%num) e36073 None old E36072 H36073 H21259.
 pose e36071 := choose s (30666%num) e36072 None.
 have H36071 := branch choices phase te s (36071%num) (30666%num) (36072%num) (21259%num) e36072 None old E36071 H36072 H21259.
 pose e36065 := choose s (30588%num) e36071 None.
 have H36065 := branch choices phase te s (36065%num) (30588%num) (36071%num) (21259%num) e36071 None old E36065 H36071 H21259.
 pose e36069 := choose s (28944%num) (Some (Store.acc (36070%num) s)) e36065.
 have H36069 := branch choices phase te s (36069%num) (28944%num) (36070%num) (36065%num) (Some (Store.acc (36070%num) s)) e36065 old E36069 H36070 H36065.
 pose e36068 := choose s (28545%num) e36069 e36065.
 have H36068 := branch choices phase te s (36068%num) (28545%num) (36069%num) (36065%num) e36069 e36065 old E36068 H36069 H36065.
 pose e36067 := choose s (28538%num) e36068 e36065.
 have H36067 := branch choices phase te s (36067%num) (28538%num) (36068%num) (36065%num) e36068 e36065 old E36067 H36068 H36065.
 pose e36066 := choose s (28500%num) e36067 e36065.
 have H36066 := branch choices phase te s (36066%num) (28500%num) (36067%num) (36065%num) e36067 e36065 old E36066 H36067 H36065.
 pose e36059 := choose s (28418%num) e36066 e36065.
 have H36059 := branch choices phase te s (36059%num) (28418%num) (36066%num) (36065%num) e36066 e36065 old E36059 H36066 H36065.
 pose e36063 := choose s (26774%num) (Some (Store.acc (36064%num) s)) e36059.
 have H36063 := branch choices phase te s (36063%num) (26774%num) (36064%num) (36059%num) (Some (Store.acc (36064%num) s)) e36059 old E36063 H36064 H36059.
 pose e36062 := choose s (26375%num) e36063 e36059.
 have H36062 := branch choices phase te s (36062%num) (26375%num) (36063%num) (36059%num) e36063 e36059 old E36062 H36063 H36059.
 pose e36061 := choose s (26368%num) e36062 e36059.
 have H36061 := branch choices phase te s (36061%num) (26368%num) (36062%num) (36059%num) e36062 e36059 old E36061 H36062 H36059.
 pose e36060 := choose s (26329%num) e36061 e36059.
 have H36060 := branch choices phase te s (36060%num) (26329%num) (36061%num) (36059%num) e36061 e36059 old E36060 H36061 H36059.
 pose e36054 := choose s (26247%num) e36060 e36059.
 have H36054 := branch choices phase te s (36054%num) (26247%num) (36060%num) (36059%num) e36060 e36059 old E36054 H36060 H36059.
 pose e36057 := choose s (24569%num) (Some (Store.acc (36058%num) s)) e36054.
 have H36057 := branch choices phase te s (36057%num) (24569%num) (36058%num) (36054%num) (Some (Store.acc (36058%num) s)) e36054 old E36057 H36058 H36054.
 pose e36056 := choose s (24168%num) e36057 e36054.
 have H36056 := branch choices phase te s (36056%num) (24168%num) (36057%num) (36054%num) e36057 e36054 old E36056 H36057 H36054.
 pose e36055 := choose s (24129%num) e36056 e36054.
 have H36055 := branch choices phase te s (36055%num) (24129%num) (36056%num) (36054%num) e36056 e36054 old E36055 H36056 H36054.
 pose e36048 := choose s (24051%num) e36055 e36054.
 have H36048 := branch choices phase te s (36048%num) (24051%num) (36055%num) (36054%num) e36055 e36054 old E36048 H36055 H36054.
 pose e36052 := choose s (22407%num) (Some (Store.acc (36053%num) s)) e36048.
 have H36052 := branch choices phase te s (36052%num) (22407%num) (36053%num) (36048%num) (Some (Store.acc (36053%num) s)) e36048 old E36052 H36053 H36048.
 pose e36051 := choose s (22008%num) e36052 e36048.
 have H36051 := branch choices phase te s (36051%num) (22008%num) (36052%num) (36048%num) e36052 e36048 old E36051 H36052 H36048.
 pose e36050 := choose s (22003%num) e36051 e36048.
 have H36050 := branch choices phase te s (36050%num) (22003%num) (36051%num) (36048%num) e36051 e36048 old E36050 H36051 H36048.
 pose e36049 := choose s (21965%num) e36050 e36048.
 have H36049 := branch choices phase te s (36049%num) (21965%num) (36050%num) (36048%num) e36050 e36048 old E36049 H36050 H36048.
 pose e36042 := choose s (21887%num) e36049 e36048.
 have H36042 := branch choices phase te s (36042%num) (21887%num) (36049%num) (36048%num) e36049 e36048 old E36042 H36049 H36048.
 pose e36046 := choose s (20075%num) (Some (Store.acc (36047%num) s)) e36042.
 have H36046 := branch choices phase te s (36046%num) (20075%num) (36047%num) (36042%num) (Some (Store.acc (36047%num) s)) e36042 old E36046 H36047 H36042.
 pose e36045 := choose s (19676%num) e36046 e36042.
 have H36045 := branch choices phase te s (36045%num) (19676%num) (36046%num) (36042%num) e36046 e36042 old E36045 H36046 H36042.
 pose e36044 := choose s (19670%num) e36045 e36042.
 have H36044 := branch choices phase te s (36044%num) (19670%num) (36045%num) (36042%num) e36045 e36042 old E36044 H36045 H36042.
 pose e36043 := choose s (19631%num) e36044 e36042.
 have H36043 := branch choices phase te s (36043%num) (19631%num) (36044%num) (36042%num) e36044 e36042 old E36043 H36044 H36042.
 pose e36041 := choose s (19553%num) e36043 e36042.
 have H36041 := branch choices phase te s (36041%num) (19553%num) (36043%num) (36042%num) e36043 e36042 old E36041 H36043 H36042.
 pose e36040 := choose s (11610%num) e36041 None.
 have H36040 := branch choices phase te s (36040%num) (11610%num) (36041%num) (21259%num) e36041 None old E36040 H36041 H21259.
 change (wire te s (36040%num) (resolve (pmpaddr2_write s) old)) in H36040.
 rewrite -Match in H36040.
 have H13729 := alias choices phase te s (13729%num) (36040%num) _ E13729 H36040.
 have H12530 := connect choices phase te s (12530%num) (13729%num) _ E12530 T12530 H13729.
 have H10466 := connect choices phase te s (10466%num) (12530%num) _ E10466 T10466 H12530.
 have H9960 := compare choices phase te s (9960%num) (9863%num) (10466%num) _ _ E9960 H9863 H10466 Logic.eq_refl.
 have H13416 : wire te s (13416%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13416%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13416 Logic.eq_refl.
 have H13415 := alias choices phase te s (13415%num) (13416%num) _ E13415 H13416.
 have H12001 := alias choices phase te s (12001%num) (13415%num) _ E12001 H13415.
 have H10353 := connect choices phase te s (10353%num) (9863%num) _ E10353 T10353 H9863.
 have H12000 := select choices phase te s (12000%num) (10430%num) (10353%num) (12530%num) _ _ E12000 H10353 H12530.
 have H79050 := leaf choices phase te s (79062%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79065%num)) (@Eref VarOrder.T (79064%num))) E79050 T79050.
 have H76660 := select choices phase te s (76672%num) (79063%num) (79062%num) (76551%num) _ _ E76660 H79050 H76539.
 split; first exact H9960. split; first exact H12001. split; last exact H76660.
 destruct H12000 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition pmpaddr1_write (s : Store.t) : option bits :=
 let e36144 := choose s (36110%num) (Some (Store.acc (36172%num) s)) None in
 let e36143 := choose s (30706%num) e36144 None in
 let e36142 := choose s (30666%num) e36143 None in
 let e36136 := choose s (30588%num) e36142 None in
 let e36140 := choose s (28949%num) (Some (Store.acc (36141%num) s)) e36136 in
 let e36139 := choose s (28545%num) e36140 e36136 in
 let e36138 := choose s (28538%num) e36139 e36136 in
 let e36137 := choose s (28500%num) e36138 e36136 in
 let e36130 := choose s (28418%num) e36137 e36136 in
 let e36134 := choose s (26779%num) (Some (Store.acc (36135%num) s)) e36130 in
 let e36133 := choose s (26375%num) e36134 e36130 in
 let e36132 := choose s (26368%num) e36133 e36130 in
 let e36131 := choose s (26329%num) e36132 e36130 in
 let e36125 := choose s (26247%num) e36131 e36130 in
 let e36128 := choose s (24574%num) (Some (Store.acc (36129%num) s)) e36125 in
 let e36127 := choose s (24168%num) e36128 e36125 in
 let e36126 := choose s (24129%num) e36127 e36125 in
 let e36119 := choose s (24051%num) e36126 e36125 in
 let e36123 := choose s (22412%num) (Some (Store.acc (36124%num) s)) e36119 in
 let e36122 := choose s (22008%num) e36123 e36119 in
 let e36121 := choose s (22003%num) e36122 e36119 in
 let e36120 := choose s (21965%num) e36121 e36119 in
 let e36113 := choose s (21887%num) e36120 e36119 in
 let e36117 := choose s (20080%num) (Some (Store.acc (36118%num) s)) e36113 in
 let e36116 := choose s (19676%num) e36117 e36113 in
 let e36115 := choose s (19670%num) e36116 e36113 in
 let e36114 := choose s (19631%num) e36115 e36113 in
 let e36112 := choose s (19553%num) e36114 e36113 in
 let e36111 := choose s (11610%num) e36112 None in
 e36111.
Lemma pmpaddr1_paths choices phase te s prior recent :
 equations choices phase te s pmpaddr1_slice -> widths te pmpaddr1_widths ->
 TE.vtyp (76553%num) te = Fuint 64 -> TE.vtyp (76554%num) te = Fuint 64 ->
 TE.vtyp (11453%num) te = Fuint 64 ->
 related prior recent s (76553%num) (76554%num) (11453%num) (79228%num) (79227%num) ->
 aligns prior s (79228%num) (79227%num) (pmpaddr1_write s) ->
 Store.acc (9962%num) s = [::true] /\
 wire te s (12003%num) (zeros 64) /\
 wire te s (12002%num) (Store.acc (76554%num) s) /\
 wire te s (76673%num) (choose s (79228%num) (Store.acc (79227%num) s) (Store.acc (76553%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76541 : wire te s (76553%num) (Store.acc (76553%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76542 : wire te s (76554%num) (resolve (pending prior (79228%num) (79227%num)) old) := conj Td Delay.
 have H11453 : wire te s (11453%num) old := conj Tr Ref.
 destruct T as [T9864 T].
 destruct T as [T9456 T].
 destruct T as [T8090 T].
 destruct T as [T8812 T].
 destruct T as [T76306 T].
 destruct T as [T10469 T].
 destruct T as [T12531 T].
 destruct T as [T36118 T].
 destruct T as [T36124 T].
 destruct T as [T36129 T].
 destruct T as [T36135 T].
 destruct T as [T36141 T].
 destruct T as [T36172 T].
 destruct T as [T11454 T].
 destruct T as [T10354 T].
 destruct T as [T79215 T].
 destruct E as [E76877 E].
 destruct E as [E76306 E].
 destruct E as [E8812 E].
 destruct E as [E8089 E].
 destruct E as [E8090 E].
 destruct E as [E9455 E].
 destruct E as [E9456 E].
 destruct E as [E9864 E].
 destruct E as [E36118 E].
 destruct E as [E36124 E].
 destruct E as [E36129 E].
 destruct E as [E36135 E].
 destruct E as [E36141 E].
 destruct E as [E36172 E].
 destruct E as [E11454 E].
 destruct E as [E21262 E].
 destruct E as [E36144 E].
 destruct E as [E36143 E].
 destruct E as [E36142 E].
 destruct E as [E36136 E].
 destruct E as [E36140 E].
 destruct E as [E36139 E].
 destruct E as [E36138 E].
 destruct E as [E36137 E].
 destruct E as [E36130 E].
 destruct E as [E36134 E].
 destruct E as [E36133 E].
 destruct E as [E36132 E].
 destruct E as [E36131 E].
 destruct E as [E36125 E].
 destruct E as [E36128 E].
 destruct E as [E36127 E].
 destruct E as [E36126 E].
 destruct E as [E36119 E].
 destruct E as [E36123 E].
 destruct E as [E36122 E].
 destruct E as [E36121 E].
 destruct E as [E36120 E].
 destruct E as [E36113 E].
 destruct E as [E36117 E].
 destruct E as [E36116 E].
 destruct E as [E36115 E].
 destruct E as [E36114 E].
 destruct E as [E36112 E].
 destruct E as [E36111 E].
 destruct E as [E13730 E].
 destruct E as [E12531 E].
 destruct E as [E10469 E].
 destruct E as [E9962 E].
 destruct E as [E13418 E].
 destruct E as [E13417 E].
 destruct E as [E12003 E].
 destruct E as [E10354 E].
 destruct E as [E12002 E].
 destruct E as [E79215 E].
 destruct E as [E76661 E].
 have H76877 := alias choices phase te s (76889%num) (76554%num) _ E76877 H76542.
 have H76306 := connect choices phase te s (76318%num) (76889%num) _ E76306 T76306 H76877.
 have H8812 := connect choices phase te s (8812%num) (76318%num) _ E8812 T8812 H76306.
 have H8089 := alias choices phase te s (8089%num) (8812%num) _ E8089 H8812.
 have H8090 := connect choices phase te s (8090%num) (8089%num) _ E8090 T8090 H8089.
 have H9455 := alias choices phase te s (9455%num) (8090%num) _ E9455 H8090.
 have H9456 := connect choices phase te s (9456%num) (9455%num) _ E9456 T9456 H9455.
 have H9864 := connect choices phase te s (9864%num) (9456%num) _ E9864 T9864 H9456.
 have H36118 := leaf choices phase te s (36118%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36166%num)) (@Eref VarOrder.T (36165%num))) E36118 T36118.
 have H36124 := leaf choices phase te s (36124%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36161%num)) (@Eref VarOrder.T (36160%num))) E36124 T36124.
 have H36129 := leaf choices phase te s (36129%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36156%num)) (@Eref VarOrder.T (36155%num))) E36129 T36129.
 have H36135 := leaf choices phase te s (36135%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36151%num)) (@Eref VarOrder.T (36150%num))) E36135 T36135.
 have H36141 := leaf choices phase te s (36141%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36146%num)) (@Eref VarOrder.T (36145%num))) E36141 T36141.
 have H36172 := leaf choices phase te s (36172%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36174%num)) (@Eref VarOrder.T (36173%num))) E36172 T36172.
 have H11454 := connect choices phase te s (11454%num) (11453%num) _ E11454 T11454 H11453.
 have H21262 := alias choices phase te s (21262%num) (11454%num) _ E21262 H11454.
 pose e36144 := choose s (36110%num) (Some (Store.acc (36172%num) s)) None.
 have H36144 := branch choices phase te s (36144%num) (36110%num) (36172%num) (21262%num) (Some (Store.acc (36172%num) s)) None old E36144 H36172 H21262.
 pose e36143 := choose s (30706%num) e36144 None.
 have H36143 := branch choices phase te s (36143%num) (30706%num) (36144%num) (21262%num) e36144 None old E36143 H36144 H21262.
 pose e36142 := choose s (30666%num) e36143 None.
 have H36142 := branch choices phase te s (36142%num) (30666%num) (36143%num) (21262%num) e36143 None old E36142 H36143 H21262.
 pose e36136 := choose s (30588%num) e36142 None.
 have H36136 := branch choices phase te s (36136%num) (30588%num) (36142%num) (21262%num) e36142 None old E36136 H36142 H21262.
 pose e36140 := choose s (28949%num) (Some (Store.acc (36141%num) s)) e36136.
 have H36140 := branch choices phase te s (36140%num) (28949%num) (36141%num) (36136%num) (Some (Store.acc (36141%num) s)) e36136 old E36140 H36141 H36136.
 pose e36139 := choose s (28545%num) e36140 e36136.
 have H36139 := branch choices phase te s (36139%num) (28545%num) (36140%num) (36136%num) e36140 e36136 old E36139 H36140 H36136.
 pose e36138 := choose s (28538%num) e36139 e36136.
 have H36138 := branch choices phase te s (36138%num) (28538%num) (36139%num) (36136%num) e36139 e36136 old E36138 H36139 H36136.
 pose e36137 := choose s (28500%num) e36138 e36136.
 have H36137 := branch choices phase te s (36137%num) (28500%num) (36138%num) (36136%num) e36138 e36136 old E36137 H36138 H36136.
 pose e36130 := choose s (28418%num) e36137 e36136.
 have H36130 := branch choices phase te s (36130%num) (28418%num) (36137%num) (36136%num) e36137 e36136 old E36130 H36137 H36136.
 pose e36134 := choose s (26779%num) (Some (Store.acc (36135%num) s)) e36130.
 have H36134 := branch choices phase te s (36134%num) (26779%num) (36135%num) (36130%num) (Some (Store.acc (36135%num) s)) e36130 old E36134 H36135 H36130.
 pose e36133 := choose s (26375%num) e36134 e36130.
 have H36133 := branch choices phase te s (36133%num) (26375%num) (36134%num) (36130%num) e36134 e36130 old E36133 H36134 H36130.
 pose e36132 := choose s (26368%num) e36133 e36130.
 have H36132 := branch choices phase te s (36132%num) (26368%num) (36133%num) (36130%num) e36133 e36130 old E36132 H36133 H36130.
 pose e36131 := choose s (26329%num) e36132 e36130.
 have H36131 := branch choices phase te s (36131%num) (26329%num) (36132%num) (36130%num) e36132 e36130 old E36131 H36132 H36130.
 pose e36125 := choose s (26247%num) e36131 e36130.
 have H36125 := branch choices phase te s (36125%num) (26247%num) (36131%num) (36130%num) e36131 e36130 old E36125 H36131 H36130.
 pose e36128 := choose s (24574%num) (Some (Store.acc (36129%num) s)) e36125.
 have H36128 := branch choices phase te s (36128%num) (24574%num) (36129%num) (36125%num) (Some (Store.acc (36129%num) s)) e36125 old E36128 H36129 H36125.
 pose e36127 := choose s (24168%num) e36128 e36125.
 have H36127 := branch choices phase te s (36127%num) (24168%num) (36128%num) (36125%num) e36128 e36125 old E36127 H36128 H36125.
 pose e36126 := choose s (24129%num) e36127 e36125.
 have H36126 := branch choices phase te s (36126%num) (24129%num) (36127%num) (36125%num) e36127 e36125 old E36126 H36127 H36125.
 pose e36119 := choose s (24051%num) e36126 e36125.
 have H36119 := branch choices phase te s (36119%num) (24051%num) (36126%num) (36125%num) e36126 e36125 old E36119 H36126 H36125.
 pose e36123 := choose s (22412%num) (Some (Store.acc (36124%num) s)) e36119.
 have H36123 := branch choices phase te s (36123%num) (22412%num) (36124%num) (36119%num) (Some (Store.acc (36124%num) s)) e36119 old E36123 H36124 H36119.
 pose e36122 := choose s (22008%num) e36123 e36119.
 have H36122 := branch choices phase te s (36122%num) (22008%num) (36123%num) (36119%num) e36123 e36119 old E36122 H36123 H36119.
 pose e36121 := choose s (22003%num) e36122 e36119.
 have H36121 := branch choices phase te s (36121%num) (22003%num) (36122%num) (36119%num) e36122 e36119 old E36121 H36122 H36119.
 pose e36120 := choose s (21965%num) e36121 e36119.
 have H36120 := branch choices phase te s (36120%num) (21965%num) (36121%num) (36119%num) e36121 e36119 old E36120 H36121 H36119.
 pose e36113 := choose s (21887%num) e36120 e36119.
 have H36113 := branch choices phase te s (36113%num) (21887%num) (36120%num) (36119%num) e36120 e36119 old E36113 H36120 H36119.
 pose e36117 := choose s (20080%num) (Some (Store.acc (36118%num) s)) e36113.
 have H36117 := branch choices phase te s (36117%num) (20080%num) (36118%num) (36113%num) (Some (Store.acc (36118%num) s)) e36113 old E36117 H36118 H36113.
 pose e36116 := choose s (19676%num) e36117 e36113.
 have H36116 := branch choices phase te s (36116%num) (19676%num) (36117%num) (36113%num) e36117 e36113 old E36116 H36117 H36113.
 pose e36115 := choose s (19670%num) e36116 e36113.
 have H36115 := branch choices phase te s (36115%num) (19670%num) (36116%num) (36113%num) e36116 e36113 old E36115 H36116 H36113.
 pose e36114 := choose s (19631%num) e36115 e36113.
 have H36114 := branch choices phase te s (36114%num) (19631%num) (36115%num) (36113%num) e36115 e36113 old E36114 H36115 H36113.
 pose e36112 := choose s (19553%num) e36114 e36113.
 have H36112 := branch choices phase te s (36112%num) (19553%num) (36114%num) (36113%num) e36114 e36113 old E36112 H36114 H36113.
 pose e36111 := choose s (11610%num) e36112 None.
 have H36111 := branch choices phase te s (36111%num) (11610%num) (36112%num) (21262%num) e36112 None old E36111 H36112 H21262.
 change (wire te s (36111%num) (resolve (pmpaddr1_write s) old)) in H36111.
 rewrite -Match in H36111.
 have H13730 := alias choices phase te s (13730%num) (36111%num) _ E13730 H36111.
 have H12531 := connect choices phase te s (12531%num) (13730%num) _ E12531 T12531 H13730.
 have H10469 := connect choices phase te s (10469%num) (12531%num) _ E10469 T10469 H12531.
 have H9962 := compare choices phase te s (9962%num) (9864%num) (10469%num) _ _ E9962 H9864 H10469 Logic.eq_refl.
 have H13418 : wire te s (13418%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13418%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13418 Logic.eq_refl.
 have H13417 := alias choices phase te s (13417%num) (13418%num) _ E13417 H13418.
 have H12003 := alias choices phase te s (12003%num) (13417%num) _ E12003 H13417.
 have H10354 := connect choices phase te s (10354%num) (9864%num) _ E10354 T10354 H9864.
 have H12002 := select choices phase te s (12002%num) (10430%num) (10354%num) (12531%num) _ _ E12002 H10354 H12531.
 have H79215 := leaf choices phase te s (79227%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79230%num)) (@Eref VarOrder.T (79229%num))) E79215 T79215.
 have H76661 := select choices phase te s (76673%num) (79228%num) (79227%num) (76553%num) _ _ E76661 H79215 H76541.
 split; first exact H9962. split; first exact H12003. split; last exact H76661.
 destruct H12002 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition pmpaddr0_write (s : Store.t) : option bits :=
 let e36215 := choose s (36181%num) (Some (Store.acc (36243%num) s)) None in
 let e36214 := choose s (30706%num) e36215 None in
 let e36213 := choose s (30666%num) e36214 None in
 let e36207 := choose s (30588%num) e36213 None in
 let e36211 := choose s (28954%num) (Some (Store.acc (36212%num) s)) e36207 in
 let e36210 := choose s (28545%num) e36211 e36207 in
 let e36209 := choose s (28538%num) e36210 e36207 in
 let e36208 := choose s (28500%num) e36209 e36207 in
 let e36201 := choose s (28418%num) e36208 e36207 in
 let e36205 := choose s (26784%num) (Some (Store.acc (36206%num) s)) e36201 in
 let e36204 := choose s (26375%num) e36205 e36201 in
 let e36203 := choose s (26368%num) e36204 e36201 in
 let e36202 := choose s (26329%num) e36203 e36201 in
 let e36196 := choose s (26247%num) e36202 e36201 in
 let e36199 := choose s (24579%num) (Some (Store.acc (36200%num) s)) e36196 in
 let e36198 := choose s (24168%num) e36199 e36196 in
 let e36197 := choose s (24129%num) e36198 e36196 in
 let e36190 := choose s (24051%num) e36197 e36196 in
 let e36194 := choose s (22417%num) (Some (Store.acc (36195%num) s)) e36190 in
 let e36193 := choose s (22008%num) e36194 e36190 in
 let e36192 := choose s (22003%num) e36193 e36190 in
 let e36191 := choose s (21965%num) e36192 e36190 in
 let e36184 := choose s (21887%num) e36191 e36190 in
 let e36188 := choose s (20085%num) (Some (Store.acc (36189%num) s)) e36184 in
 let e36187 := choose s (19676%num) e36188 e36184 in
 let e36186 := choose s (19670%num) e36187 e36184 in
 let e36185 := choose s (19631%num) e36186 e36184 in
 let e36183 := choose s (19553%num) e36185 e36184 in
 let e36182 := choose s (11610%num) e36183 None in
 e36182.
Lemma pmpaddr0_paths choices phase te s prior recent :
 equations choices phase te s pmpaddr0_slice -> widths te pmpaddr0_widths ->
 TE.vtyp (76555%num) te = Fuint 64 -> TE.vtyp (76556%num) te = Fuint 64 ->
 TE.vtyp (11455%num) te = Fuint 64 ->
 related prior recent s (76555%num) (76556%num) (11455%num) (79090%num) (79089%num) ->
 aligns prior s (79090%num) (79089%num) (pmpaddr0_write s) ->
 Store.acc (9964%num) s = [::true] /\
 wire te s (12005%num) (zeros 64) /\
 wire te s (12004%num) (Store.acc (76556%num) s) /\
 wire te s (76674%num) (choose s (79090%num) (Store.acc (79089%num) s) (Store.acc (76555%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76543 : wire te s (76555%num) (Store.acc (76555%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76544 : wire te s (76556%num) (resolve (pending prior (79090%num) (79089%num)) old) := conj Td Delay.
 have H11455 : wire te s (11455%num) old := conj Tr Ref.
 destruct T as [T9865 T].
 destruct T as [T9458 T].
 destruct T as [T8092 T].
 destruct T as [T8813 T].
 destruct T as [T76307 T].
 destruct T as [T10472 T].
 destruct T as [T12532 T].
 destruct T as [T36189 T].
 destruct T as [T36195 T].
 destruct T as [T36200 T].
 destruct T as [T36206 T].
 destruct T as [T36212 T].
 destruct T as [T36243 T].
 destruct T as [T11456 T].
 destruct T as [T10355 T].
 destruct T as [T79077 T].
 destruct E as [E76878 E].
 destruct E as [E76307 E].
 destruct E as [E8813 E].
 destruct E as [E8091 E].
 destruct E as [E8092 E].
 destruct E as [E9457 E].
 destruct E as [E9458 E].
 destruct E as [E9865 E].
 destruct E as [E36189 E].
 destruct E as [E36195 E].
 destruct E as [E36200 E].
 destruct E as [E36206 E].
 destruct E as [E36212 E].
 destruct E as [E36243 E].
 destruct E as [E11456 E].
 destruct E as [E21265 E].
 destruct E as [E36215 E].
 destruct E as [E36214 E].
 destruct E as [E36213 E].
 destruct E as [E36207 E].
 destruct E as [E36211 E].
 destruct E as [E36210 E].
 destruct E as [E36209 E].
 destruct E as [E36208 E].
 destruct E as [E36201 E].
 destruct E as [E36205 E].
 destruct E as [E36204 E].
 destruct E as [E36203 E].
 destruct E as [E36202 E].
 destruct E as [E36196 E].
 destruct E as [E36199 E].
 destruct E as [E36198 E].
 destruct E as [E36197 E].
 destruct E as [E36190 E].
 destruct E as [E36194 E].
 destruct E as [E36193 E].
 destruct E as [E36192 E].
 destruct E as [E36191 E].
 destruct E as [E36184 E].
 destruct E as [E36188 E].
 destruct E as [E36187 E].
 destruct E as [E36186 E].
 destruct E as [E36185 E].
 destruct E as [E36183 E].
 destruct E as [E36182 E].
 destruct E as [E13731 E].
 destruct E as [E12532 E].
 destruct E as [E10472 E].
 destruct E as [E9964 E].
 destruct E as [E13420 E].
 destruct E as [E13419 E].
 destruct E as [E12005 E].
 destruct E as [E10355 E].
 destruct E as [E12004 E].
 destruct E as [E79077 E].
 destruct E as [E76662 E].
 have H76878 := alias choices phase te s (76890%num) (76556%num) _ E76878 H76544.
 have H76307 := connect choices phase te s (76319%num) (76890%num) _ E76307 T76307 H76878.
 have H8813 := connect choices phase te s (8813%num) (76319%num) _ E8813 T8813 H76307.
 have H8091 := alias choices phase te s (8091%num) (8813%num) _ E8091 H8813.
 have H8092 := connect choices phase te s (8092%num) (8091%num) _ E8092 T8092 H8091.
 have H9457 := alias choices phase te s (9457%num) (8092%num) _ E9457 H8092.
 have H9458 := connect choices phase te s (9458%num) (9457%num) _ E9458 T9458 H9457.
 have H9865 := connect choices phase te s (9865%num) (9458%num) _ E9865 T9865 H9458.
 have H36189 := leaf choices phase te s (36189%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36237%num)) (@Eref VarOrder.T (36236%num))) E36189 T36189.
 have H36195 := leaf choices phase te s (36195%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36232%num)) (@Eref VarOrder.T (36231%num))) E36195 T36195.
 have H36200 := leaf choices phase te s (36200%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36227%num)) (@Eref VarOrder.T (36226%num))) E36200 T36200.
 have H36206 := leaf choices phase te s (36206%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36222%num)) (@Eref VarOrder.T (36221%num))) E36206 T36206.
 have H36212 := leaf choices phase te s (36212%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36217%num)) (@Eref VarOrder.T (36216%num))) E36212 T36212.
 have H36243 := leaf choices phase te s (36243%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (36245%num)) (@Eref VarOrder.T (36244%num))) E36243 T36243.
 have H11456 := connect choices phase te s (11456%num) (11455%num) _ E11456 T11456 H11455.
 have H21265 := alias choices phase te s (21265%num) (11456%num) _ E21265 H11456.
 pose e36215 := choose s (36181%num) (Some (Store.acc (36243%num) s)) None.
 have H36215 := branch choices phase te s (36215%num) (36181%num) (36243%num) (21265%num) (Some (Store.acc (36243%num) s)) None old E36215 H36243 H21265.
 pose e36214 := choose s (30706%num) e36215 None.
 have H36214 := branch choices phase te s (36214%num) (30706%num) (36215%num) (21265%num) e36215 None old E36214 H36215 H21265.
 pose e36213 := choose s (30666%num) e36214 None.
 have H36213 := branch choices phase te s (36213%num) (30666%num) (36214%num) (21265%num) e36214 None old E36213 H36214 H21265.
 pose e36207 := choose s (30588%num) e36213 None.
 have H36207 := branch choices phase te s (36207%num) (30588%num) (36213%num) (21265%num) e36213 None old E36207 H36213 H21265.
 pose e36211 := choose s (28954%num) (Some (Store.acc (36212%num) s)) e36207.
 have H36211 := branch choices phase te s (36211%num) (28954%num) (36212%num) (36207%num) (Some (Store.acc (36212%num) s)) e36207 old E36211 H36212 H36207.
 pose e36210 := choose s (28545%num) e36211 e36207.
 have H36210 := branch choices phase te s (36210%num) (28545%num) (36211%num) (36207%num) e36211 e36207 old E36210 H36211 H36207.
 pose e36209 := choose s (28538%num) e36210 e36207.
 have H36209 := branch choices phase te s (36209%num) (28538%num) (36210%num) (36207%num) e36210 e36207 old E36209 H36210 H36207.
 pose e36208 := choose s (28500%num) e36209 e36207.
 have H36208 := branch choices phase te s (36208%num) (28500%num) (36209%num) (36207%num) e36209 e36207 old E36208 H36209 H36207.
 pose e36201 := choose s (28418%num) e36208 e36207.
 have H36201 := branch choices phase te s (36201%num) (28418%num) (36208%num) (36207%num) e36208 e36207 old E36201 H36208 H36207.
 pose e36205 := choose s (26784%num) (Some (Store.acc (36206%num) s)) e36201.
 have H36205 := branch choices phase te s (36205%num) (26784%num) (36206%num) (36201%num) (Some (Store.acc (36206%num) s)) e36201 old E36205 H36206 H36201.
 pose e36204 := choose s (26375%num) e36205 e36201.
 have H36204 := branch choices phase te s (36204%num) (26375%num) (36205%num) (36201%num) e36205 e36201 old E36204 H36205 H36201.
 pose e36203 := choose s (26368%num) e36204 e36201.
 have H36203 := branch choices phase te s (36203%num) (26368%num) (36204%num) (36201%num) e36204 e36201 old E36203 H36204 H36201.
 pose e36202 := choose s (26329%num) e36203 e36201.
 have H36202 := branch choices phase te s (36202%num) (26329%num) (36203%num) (36201%num) e36203 e36201 old E36202 H36203 H36201.
 pose e36196 := choose s (26247%num) e36202 e36201.
 have H36196 := branch choices phase te s (36196%num) (26247%num) (36202%num) (36201%num) e36202 e36201 old E36196 H36202 H36201.
 pose e36199 := choose s (24579%num) (Some (Store.acc (36200%num) s)) e36196.
 have H36199 := branch choices phase te s (36199%num) (24579%num) (36200%num) (36196%num) (Some (Store.acc (36200%num) s)) e36196 old E36199 H36200 H36196.
 pose e36198 := choose s (24168%num) e36199 e36196.
 have H36198 := branch choices phase te s (36198%num) (24168%num) (36199%num) (36196%num) e36199 e36196 old E36198 H36199 H36196.
 pose e36197 := choose s (24129%num) e36198 e36196.
 have H36197 := branch choices phase te s (36197%num) (24129%num) (36198%num) (36196%num) e36198 e36196 old E36197 H36198 H36196.
 pose e36190 := choose s (24051%num) e36197 e36196.
 have H36190 := branch choices phase te s (36190%num) (24051%num) (36197%num) (36196%num) e36197 e36196 old E36190 H36197 H36196.
 pose e36194 := choose s (22417%num) (Some (Store.acc (36195%num) s)) e36190.
 have H36194 := branch choices phase te s (36194%num) (22417%num) (36195%num) (36190%num) (Some (Store.acc (36195%num) s)) e36190 old E36194 H36195 H36190.
 pose e36193 := choose s (22008%num) e36194 e36190.
 have H36193 := branch choices phase te s (36193%num) (22008%num) (36194%num) (36190%num) e36194 e36190 old E36193 H36194 H36190.
 pose e36192 := choose s (22003%num) e36193 e36190.
 have H36192 := branch choices phase te s (36192%num) (22003%num) (36193%num) (36190%num) e36193 e36190 old E36192 H36193 H36190.
 pose e36191 := choose s (21965%num) e36192 e36190.
 have H36191 := branch choices phase te s (36191%num) (21965%num) (36192%num) (36190%num) e36192 e36190 old E36191 H36192 H36190.
 pose e36184 := choose s (21887%num) e36191 e36190.
 have H36184 := branch choices phase te s (36184%num) (21887%num) (36191%num) (36190%num) e36191 e36190 old E36184 H36191 H36190.
 pose e36188 := choose s (20085%num) (Some (Store.acc (36189%num) s)) e36184.
 have H36188 := branch choices phase te s (36188%num) (20085%num) (36189%num) (36184%num) (Some (Store.acc (36189%num) s)) e36184 old E36188 H36189 H36184.
 pose e36187 := choose s (19676%num) e36188 e36184.
 have H36187 := branch choices phase te s (36187%num) (19676%num) (36188%num) (36184%num) e36188 e36184 old E36187 H36188 H36184.
 pose e36186 := choose s (19670%num) e36187 e36184.
 have H36186 := branch choices phase te s (36186%num) (19670%num) (36187%num) (36184%num) e36187 e36184 old E36186 H36187 H36184.
 pose e36185 := choose s (19631%num) e36186 e36184.
 have H36185 := branch choices phase te s (36185%num) (19631%num) (36186%num) (36184%num) e36186 e36184 old E36185 H36186 H36184.
 pose e36183 := choose s (19553%num) e36185 e36184.
 have H36183 := branch choices phase te s (36183%num) (19553%num) (36185%num) (36184%num) e36185 e36184 old E36183 H36185 H36184.
 pose e36182 := choose s (11610%num) e36183 None.
 have H36182 := branch choices phase te s (36182%num) (11610%num) (36183%num) (21265%num) e36183 None old E36182 H36183 H21265.
 change (wire te s (36182%num) (resolve (pmpaddr0_write s) old)) in H36182.
 rewrite -Match in H36182.
 have H13731 := alias choices phase te s (13731%num) (36182%num) _ E13731 H36182.
 have H12532 := connect choices phase te s (12532%num) (13731%num) _ E12532 T12532 H13731.
 have H10472 := connect choices phase te s (10472%num) (12532%num) _ E10472 T10472 H12532.
 have H9964 := compare choices phase te s (9964%num) (9865%num) (10472%num) _ _ E9964 H9865 H10472 Logic.eq_refl.
 have H13420 : wire te s (13420%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13420%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13420 Logic.eq_refl.
 have H13419 := alias choices phase te s (13419%num) (13420%num) _ E13419 H13420.
 have H12005 := alias choices phase te s (12005%num) (13419%num) _ E12005 H13419.
 have H10355 := connect choices phase te s (10355%num) (9865%num) _ E10355 T10355 H9865.
 have H12004 := select choices phase te s (12004%num) (10430%num) (10355%num) (12532%num) _ _ E12004 H10355 H12532.
 have H79077 := leaf choices phase te s (79089%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79092%num)) (@Eref VarOrder.T (79091%num))) E79077 T79077.
 have H76662 := select choices phase te s (76674%num) (79090%num) (79089%num) (76555%num) _ _ E76662 H79077 H76543.
 split; first exact H9964. split; first exact H12005. split; last exact H76662.
 destruct H12004 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

End GroupWrites.

Module CSRPortAddrStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition pmpaddr3_zero (s : Store.t) :=
 Store.acc (76549%num) s = zeros 64 /\ Store.acc (76550%num) s = zeros 64 /\
 Store.acc (11449%num) s = zeros 64.

Theorem pmpaddr3_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpaddr3_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpaddr3_zero s' /\ pmpaddr3_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr3_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr3_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr3_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition pmpaddr2_zero (s : Store.t) :=
 Store.acc (76551%num) s = zeros 64 /\ Store.acc (76552%num) s = zeros 64 /\
 Store.acc (11451%num) s = zeros 64.

Theorem pmpaddr2_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpaddr2_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpaddr2_zero s' /\ pmpaddr2_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr2_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr2_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr2_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition pmpaddr1_zero (s : Store.t) :=
 Store.acc (76553%num) s = zeros 64 /\ Store.acc (76554%num) s = zeros 64 /\
 Store.acc (11453%num) s = zeros 64.

Theorem pmpaddr1_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpaddr1_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpaddr1_zero s' /\ pmpaddr1_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr1_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr1_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr1_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition pmpaddr0_zero (s : Store.t) :=
 Store.acc (76555%num) s = zeros 64 /\ Store.acc (76556%num) s = zeros 64 /\
 Store.acc (11455%num) s = zeros 64.

Theorem pmpaddr0_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => pmpaddr0_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 pmpaddr0_zero s' /\ pmpaddr0_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr0_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr0_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr0_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortAddrStep.
Module CSRPortAddrHistory.
Definition ids s := CSRPortAddrStep.pmpaddr3_zero s /\ CSRPortAddrStep.pmpaddr2_zero s /\ CSRPortAddrStep.pmpaddr1_zero s /\ CSRPortAddrStep.pmpaddr0_zero s.
Definition checks (s : Store.t) :=
 Store.acc (9957%num) s = [::true] /\ Store.acc (9960%num) s = [::true] /\
 Store.acc (9962%num) s = [::true] /\ Store.acc (9964%num) s = [::true].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortAddrStep.pmpaddr3_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortAddrStep.pmpaddr2_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRPortAddrStep.pmpaddr1_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRPortAddrStep.pmpaddr0_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

End CSRPortAddrHistory.

Module CSRPortAddrSilentHistory.
Import CSRPortData.CSRPortData CSRPortWrites.CSRPortWrites CSRPortSilent.CSRPortSilent CSRPortAddrBindings GroupWrites.
(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76549%num) (76550%num) (11449%num) (79132%num) (79131%num) /\
 linked q p s (76551%num) (76552%num) (11451%num) (79063%num) (79062%num) /\
 linked q p s (76553%num) (76554%num) (11453%num) (79228%num) (79227%num) /\
 linked q p s (76555%num) (76556%num) (11455%num) (79090%num) (79089%num).
Definition matched q p s :=
 control q p s /\
 compatible q (76549%num) (79132%num) (79131%num) (pmpaddr3_write s) /\
 compatible q (76551%num) (79063%num) (79062%num) (pmpaddr2_write s) /\
 compatible q (76553%num) (79228%num) (79227%num) (pmpaddr1_write s) /\
 compatible q (76555%num) (79090%num) (79089%num) (pmpaddr0_write s).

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
 CSRPortAddrHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 [A1 [A2 A3]]] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr3_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr3_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr3_spec_binding Init.
 have B0 := move_link q p _ _ (76549%num) (76550%num) (11449%num) (79132%num) (79131%num) F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr2_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr2_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr2_spec_binding Init.
 have B1 := move_link q p _ _ (76551%num) (76552%num) (11451%num) (79063%num) (79062%num) F10 F11 F12 A1.
 have F20 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr1_dut_binding Init.
 have F21 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr1_delay_binding Init.
 have F22 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr1_spec_binding Init.
 have B2 := move_link q p _ _ (76553%num) (76554%num) (11453%num) (79228%num) (79227%num) F20 F21 F22 A2.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr0_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr0_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpaddr0_spec_binding Init.
 have B3 := move_link q p _ _ (76555%num) (76556%num) (11455%num) (79090%num) (79089%num) F30 F31 F32 A3.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Lemma base s : CSRPortAddrHistory.ids s -> relation None None s.
Proof.
 move=> [A [B [D E]]].
 split; first exact (start_link _ _ _ _ _ _ A).
 split; first exact (start_link _ _ _ _ _ _ B).
 split; [exact (start_link _ _ _ _ _ _ D)|exact (start_link _ _ _ _ _ _ E)].
Qed.
Lemma widths_cat te xs ys :
 CSRPortAddrWriteCones.widths te (xs ++ ys) -> CSRPortAddrWriteCones.widths te xs /\ CSRPortAddrWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortAddrWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortAddrHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortAddrHistory.checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] [Control [G0 [G1 [G2 G3]]]] Run.
 have [Types Ws] := widths_cat te CSRPortAddrWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortAddrWriteCones.pmpaddr3_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortAddrWriteCones.pmpaddr2_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortAddrWriteCones.pmpaddr1_widths _ Last.

 destruct Types as [T76537 Types].
 destruct Types as [T76538 Types].
 destruct Types as [T76539 Types].
 destruct Types as [T76540 Types].
 destruct Types as [T76541 Types].
 destruct Types as [T76542 Types].
 destruct Types as [T76543 Types].
 destruct Types as [T76544 Types].
 destruct Types as [T11449 Types].
 destruct Types as [T11451 Types].
 destruct Types as [T11453 Types].
 destruct Types as [T11455 Types].
 have A0x := move_link q p start s (76549%num) (76550%num) (11449%num) (79132%num) (79131%num)
  (Frame (76549%num) ltac:(by left))
  (Frame (76550%num) ltac:(do 1 right; by left))
  (Frame (11449%num) ltac:(do 8 right; by left))
  A0.
 have [q0 [Rel0 Eff0]] := effective q p s (76549%num) (76550%num) (11449%num) (79132%num) (79131%num) _ A0x G0.
 have [Check0 [Z0 [Sync0 Gen0]]] := pmpaddr3_paths choices phase te s q0 p E0 W0
   T76537 T76538 T11449 Rel0 Eff0.
 have A1x := move_link q p start s (76551%num) (76552%num) (11451%num) (79063%num) (79062%num)
  (Frame (76551%num) ltac:(do 2 right; by left))
  (Frame (76552%num) ltac:(do 3 right; by left))
  (Frame (11451%num) ltac:(do 9 right; by left))
  A1.
 have [q1 [Rel1 Eff1]] := effective q p s (76551%num) (76552%num) (11451%num) (79063%num) (79062%num) _ A1x G1.
 have [Check1 [Z1 [Sync1 Gen1]]] := pmpaddr2_paths choices phase te s q1 p E1 W1
   T76539 T76540 T11451 Rel1 Eff1.
 have A2x := move_link q p start s (76553%num) (76554%num) (11453%num) (79228%num) (79227%num)
  (Frame (76553%num) ltac:(do 4 right; by left))
  (Frame (76554%num) ltac:(do 5 right; by left))
  (Frame (11453%num) ltac:(do 10 right; by left))
  A2.
 have [q2 [Rel2 Eff2]] := effective q p s (76553%num) (76554%num) (11453%num) (79228%num) (79227%num) _ A2x G2.
 have [Check2 [Z2 [Sync2 Gen2]]] := pmpaddr1_paths choices phase te s q2 p E2 W2
   T76541 T76542 T11453 Rel2 Eff2.
 have A3x := move_link q p start s (76555%num) (76556%num) (11455%num) (79090%num) (79089%num)
  (Frame (76555%num) ltac:(do 6 right; by left))
  (Frame (76556%num) ltac:(do 7 right; by left))
  (Frame (11455%num) ltac:(do 11 right; by left))
  A3.
 have [q3 [Rel3 Eff3]] := effective q p s (76555%num) (76556%num) (11455%num) (79090%num) (79089%num) _ A3x G3.
 have [Check3 [Z3 [Sync3 Gen3]]] := pmpaddr0_paths choices phase te s q3 p E3 W3
   T76543 T76544 T11455 Rel3 Eff3.
 split; last exact (conj Check0 (conj Check1 (conj Check2 Check3))).
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A [B [D E]]].
   exact (conj (init_link _ _ _ _ _ _ _ A0x Reset A)
      (conj (init_link _ _ _ _ _ _ _ A1x Reset B)
      (conj (init_link _ _ _ _ _ _ _ A2x Reset D)
            (init_link _ _ _ _ _ _ _ A3x Reset E)))).
 -
   have B0 := step te q p s final (76549%num) (76550%num) (11449%num) (79132%num) (79131%num) (76671%num) (11999%num) (11998%num)
    Control A0x Z0 Sync0 Gen0
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr3_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr3_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr3_spec_binding Drives Fits Logic.eq_refl).
   have B1 := step te q p s final (76551%num) (76552%num) (11451%num) (79063%num) (79062%num) (76672%num) (12001%num) (12000%num)
    Control A1x Z1 Sync1 Gen1
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr2_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr2_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr2_spec_binding Drives Fits Logic.eq_refl).
   have B2 := step te q p s final (76553%num) (76554%num) (11453%num) (79228%num) (79227%num) (76673%num) (12003%num) (12002%num)
    Control A2x Z2 Sync2 Gen2
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr1_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr1_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr1_spec_binding Drives Fits Logic.eq_refl).
   have B3 := step te q p s final (76555%num) (76556%num) (11455%num) (79090%num) (79089%num) (76674%num) (12005%num) (12004%num)
    Control A3x Z3 Sync3 Gen3
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr0_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr0_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpaddr0_spec_binding Drives Fits Logic.eq_refl).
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
 have View := CSRPortAddrWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortAddrHistory.initialize choices phase None _ _ _ _ _ I Init.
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
End CSRPortAddrSilentHistory.
