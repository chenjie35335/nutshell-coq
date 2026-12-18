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
Module CSRPortTrapWriteCones.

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
 lo_module_0_stmt_22483;
 lo_module_0_stmt_22810;
 lo_module_0_stmt_23456;
 lo_module_0_stmt_93845;
 lo_module_0_stmt_94472;
 lo_module_0_stmt_92994;
 lo_module_0_stmt_93315;
 lo_module_0_stmt_92658;
 lo_module_0_stmt_32493;
 lo_module_0_stmt_55799;
 lo_module_0_stmt_57009;
 lo_module_0_stmt_57017;
 lo_module_0_stmt_58228;
 lo_module_0_stmt_59438;
 lo_module_0_stmt_59446;
 lo_module_0_stmt_91290;
 lo_module_0_stmt_54425;
 lo_module_0_stmt_59447;
 lo_module_0_stmt_59448;
 lo_module_0_stmt_59449;
 lo_module_0_stmt_59450;
 lo_module_0_stmt_59451;
 lo_module_0_stmt_59452;
 lo_module_0_stmt_59453;
 lo_module_0_stmt_59454;
 lo_module_0_stmt_59455;
 lo_module_0_stmt_59456;
 lo_module_0_stmt_59457;
 lo_module_0_stmt_59458;
 lo_module_0_stmt_59459;
 lo_module_0_stmt_59460;
 lo_module_0_stmt_59461;
 lo_module_0_stmt_59462;
 lo_module_0_stmt_59463;
 lo_module_0_stmt_59464;
 lo_module_0_stmt_59465;
 lo_module_0_stmt_59466;
 lo_module_0_stmt_59467;
 lo_module_0_stmt_59468;
 lo_module_0_stmt_59469;
 lo_module_0_stmt_59470;
 lo_module_0_stmt_59471;
 lo_module_0_stmt_59472;
 lo_module_0_stmt_59473;
 lo_module_0_stmt_59474;
 lo_module_0_stmt_59475;
 lo_module_0_stmt_59476;
 lo_module_0_stmt_59477;
 lo_module_0_stmt_59478;
 lo_module_0_stmt_59479;
 lo_module_0_stmt_59480;
 lo_module_0_stmt_88790;
 lo_module_0_stmt_90741;
 lo_module_0_stmt_91991;
 lo_module_0_stmt_90115;
 lo_module_0_stmt_90116;
 lo_module_0_stmt_90117;
 lo_module_0_stmt_92347;
 lo_module_0_stmt_89388;
 lo_module_0_stmt_21393;
 lo_module_0_stmt_20031;
 lo_module_0_stmt_20032;
 lo_module_0_stmt_21401;
 lo_module_0_stmt_21489].
Definition sepc_widths : seq (VarOrder.T * nat) := [::
 ((9675%num), 64);
 ((9078%num), 64);
 ((7712%num), 64);
 ((8623%num), 64);
 ((76129%num), 64);
 ((10505%num), 64);
 ((12159%num), 64);
 ((19147%num), 64);
 ((45369%num), 64);
 ((45375%num), 64);
 ((45380%num), 64);
 ((45386%num), 64);
 ((45392%num), 64);
 ((45396%num), 64);
 ((11076%num), 64);
 ((10165%num), 64);
 ((78021%num), 64);
 ((79193%num), 64)].
Definition scause_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22484;
 lo_module_0_stmt_22811;
 lo_module_0_stmt_23457;
 lo_module_0_stmt_93846;
 lo_module_0_stmt_94473;
 lo_module_0_stmt_92995;
 lo_module_0_stmt_93316;
 lo_module_0_stmt_92659;
 lo_module_0_stmt_74768;
 lo_module_0_stmt_74770;
 lo_module_0_stmt_74777;
 lo_module_0_stmt_74784;
 lo_module_0_stmt_74791;
 lo_module_0_stmt_74798;
 lo_module_0_stmt_74805;
 lo_module_0_stmt_74763;
 lo_module_0_stmt_91291;
 lo_module_0_stmt_54807;
 lo_module_0_stmt_74764;
 lo_module_0_stmt_74806;
 lo_module_0_stmt_74807;
 lo_module_0_stmt_74808;
 lo_module_0_stmt_74809;
 lo_module_0_stmt_74810;
 lo_module_0_stmt_74811;
 lo_module_0_stmt_74812;
 lo_module_0_stmt_74813;
 lo_module_0_stmt_74814;
 lo_module_0_stmt_74815;
 lo_module_0_stmt_74816;
 lo_module_0_stmt_74817;
 lo_module_0_stmt_74818;
 lo_module_0_stmt_74819;
 lo_module_0_stmt_74820;
 lo_module_0_stmt_74821;
 lo_module_0_stmt_74822;
 lo_module_0_stmt_74823;
 lo_module_0_stmt_74824;
 lo_module_0_stmt_74825;
 lo_module_0_stmt_74826;
 lo_module_0_stmt_74827;
 lo_module_0_stmt_74828;
 lo_module_0_stmt_74829;
 lo_module_0_stmt_74830;
 lo_module_0_stmt_74831;
 lo_module_0_stmt_74832;
 lo_module_0_stmt_74833;
 lo_module_0_stmt_74834;
 lo_module_0_stmt_74835;
 lo_module_0_stmt_74836;
 lo_module_0_stmt_74837;
 lo_module_0_stmt_74838;
 lo_module_0_stmt_88791;
 lo_module_0_stmt_90742;
 lo_module_0_stmt_91983;
 lo_module_0_stmt_90118;
 lo_module_0_stmt_90119;
 lo_module_0_stmt_90120;
 lo_module_0_stmt_92348;
 lo_module_0_stmt_89389;
 lo_module_0_stmt_20838;
 lo_module_0_stmt_20259;
 lo_module_0_stmt_20260;
 lo_module_0_stmt_21400;
 lo_module_0_stmt_21488].
Definition scause_widths : seq (VarOrder.T * nat) := [::
 ((9674%num), 64);
 ((9076%num), 64);
 ((7710%num), 64);
 ((8622%num), 64);
 ((76128%num), 64);
 ((10511%num), 64);
 ((12158%num), 64);
 ((31116%num), 32);
 ((31117%num), 64);
 ((31123%num), 64);
 ((31129%num), 64);
 ((31134%num), 64);
 ((31140%num), 64);
 ((31146%num), 64);
 ((31179%num), 64);
 ((11074%num), 64);
 ((10164%num), 64);
 ((78010%num), 64);
 ((79012%num), 64)].
Definition mcause_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22071;
 lo_module_0_stmt_22597;
 lo_module_0_stmt_23243;
 lo_module_0_stmt_93632;
 lo_module_0_stmt_94259;
 lo_module_0_stmt_92781;
 lo_module_0_stmt_93102;
 lo_module_0_stmt_92445;
 lo_module_0_stmt_63624;
 lo_module_0_stmt_63631;
 lo_module_0_stmt_63638;
 lo_module_0_stmt_63645;
 lo_module_0_stmt_63652;
 lo_module_0_stmt_63614;
 lo_module_0_stmt_91077;
 lo_module_0_stmt_55115;
 lo_module_0_stmt_63615;
 lo_module_0_stmt_63653;
 lo_module_0_stmt_63654;
 lo_module_0_stmt_63655;
 lo_module_0_stmt_63656;
 lo_module_0_stmt_63657;
 lo_module_0_stmt_63658;
 lo_module_0_stmt_63659;
 lo_module_0_stmt_63660;
 lo_module_0_stmt_63661;
 lo_module_0_stmt_63662;
 lo_module_0_stmt_63663;
 lo_module_0_stmt_63664;
 lo_module_0_stmt_63665;
 lo_module_0_stmt_63666;
 lo_module_0_stmt_63667;
 lo_module_0_stmt_63668;
 lo_module_0_stmt_63669;
 lo_module_0_stmt_63670;
 lo_module_0_stmt_63671;
 lo_module_0_stmt_63672;
 lo_module_0_stmt_63673;
 lo_module_0_stmt_63674;
 lo_module_0_stmt_63675;
 lo_module_0_stmt_63676;
 lo_module_0_stmt_63677;
 lo_module_0_stmt_63678;
 lo_module_0_stmt_63679;
 lo_module_0_stmt_63681;
 lo_module_0_stmt_63683;
 lo_module_0_stmt_63684;
 lo_module_0_stmt_63685;
 lo_module_0_stmt_63686;
 lo_module_0_stmt_63687;
 lo_module_0_stmt_63688;
 lo_module_0_stmt_63689;
 lo_module_0_stmt_88577;
 lo_module_0_stmt_90528;
 lo_module_0_stmt_91963;
 lo_module_0_stmt_89476;
 lo_module_0_stmt_89477;
 lo_module_0_stmt_89478;
 lo_module_0_stmt_92134;
 lo_module_0_stmt_89175;
 lo_module_0_stmt_20038;
 lo_module_0_stmt_20039;
 lo_module_0_stmt_20838;
 lo_module_0_stmt_21412;
 lo_module_0_stmt_21492].
Definition mcause_widths : seq (VarOrder.T * nat) := [::
 ((9888%num), 64);
 ((9504%num), 64);
 ((8138%num), 64);
 ((8836%num), 64);
 ((76342%num), 64);
 ((10526%num), 64);
 ((12571%num), 64);
 ((41352%num), 64);
 ((41358%num), 64);
 ((41363%num), 64);
 ((41369%num), 64);
 ((41375%num), 64);
 ((41406%num), 64);
 ((11502%num), 64);
 ((41343%num), 32);
 ((41344%num), 64);
 ((10378%num), 64);
 ((79186%num), 64);
 ((78010%num), 64)].
Definition mcounteren_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22064;
 lo_module_0_stmt_22592;
 lo_module_0_stmt_23238;
 lo_module_0_stmt_93627;
 lo_module_0_stmt_94254;
 lo_module_0_stmt_92776;
 lo_module_0_stmt_93097;
 lo_module_0_stmt_92440;
 lo_module_0_stmt_74301;
 lo_module_0_stmt_74308;
 lo_module_0_stmt_74315;
 lo_module_0_stmt_74322;
 lo_module_0_stmt_74329;
 lo_module_0_stmt_74291;
 lo_module_0_stmt_91072;
 lo_module_0_stmt_54823;
 lo_module_0_stmt_74292;
 lo_module_0_stmt_74330;
 lo_module_0_stmt_74331;
 lo_module_0_stmt_74332;
 lo_module_0_stmt_74333;
 lo_module_0_stmt_74334;
 lo_module_0_stmt_74335;
 lo_module_0_stmt_74336;
 lo_module_0_stmt_74337;
 lo_module_0_stmt_74338;
 lo_module_0_stmt_74339;
 lo_module_0_stmt_74340;
 lo_module_0_stmt_74341;
 lo_module_0_stmt_74342;
 lo_module_0_stmt_74343;
 lo_module_0_stmt_74344;
 lo_module_0_stmt_74345;
 lo_module_0_stmt_74346;
 lo_module_0_stmt_74347;
 lo_module_0_stmt_74348;
 lo_module_0_stmt_74349;
 lo_module_0_stmt_74350;
 lo_module_0_stmt_74351;
 lo_module_0_stmt_74352;
 lo_module_0_stmt_74353;
 lo_module_0_stmt_74354;
 lo_module_0_stmt_74355;
 lo_module_0_stmt_74356;
 lo_module_0_stmt_74357;
 lo_module_0_stmt_74358;
 lo_module_0_stmt_88572;
 lo_module_0_stmt_90523;
 lo_module_0_stmt_91947;
 lo_module_0_stmt_89461;
 lo_module_0_stmt_89462;
 lo_module_0_stmt_89463;
 lo_module_0_stmt_92129;
 lo_module_0_stmt_89170;
 lo_module_0_stmt_20045;
 lo_module_0_stmt_20046].
Definition mcounteren_widths : seq (VarOrder.T * nat) := [::
 ((9893%num), 64);
 ((9514%num), 64);
 ((8148%num), 64);
 ((8841%num), 64);
 ((76347%num), 64);
 ((10536%num), 64);
 ((12578%num), 64);
 ((31564%num), 64);
 ((31570%num), 64);
 ((31575%num), 64);
 ((31581%num), 64);
 ((31587%num), 64);
 ((31618%num), 64);
 ((11512%num), 64);
 ((10383%num), 64);
 ((79179%num), 64)].
End CSRPortTrapWriteCones.

Module CSRPortTrapWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (7710%num); (7712%num); (8138%num); (8148%num); (8622%num); (8623%num); (8836%num); (8841%num);
 (9076%num); (9078%num); (9504%num); (9514%num); (9674%num); (9675%num); (9888%num); (9893%num);
 (10164%num); (10165%num); (10378%num); (10383%num); (10505%num); (10511%num); (10526%num); (10536%num);
 (11073%num); (11074%num); (11075%num); (11076%num); (11501%num); (11502%num); (11511%num); (11512%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11602%num); (12158%num); (12159%num); (12571%num); (12578%num); (76000%num); (76001%num); (76002%num);
 (76003%num); (76004%num); (76005%num); (76006%num); (76007%num); (76008%num); (76009%num); (76010%num);
 (76011%num); (76034%num); (76039%num); (76128%num); (76129%num); (76342%num); (76347%num); (76549%num);
 (76551%num); (76553%num); (76555%num); (76557%num); (76559%num); (76561%num); (76563%num); (76565%num);
 (76567%num); (76569%num); (76571%num); (76572%num); (76573%num); (76575%num); (76576%num); (76577%num);
 (76579%num); (76581%num); (76582%num); (76583%num); (76585%num); (76589%num); (76591%num); (76593%num);
 (76594%num); (76595%num); (76597%num); (76599%num); (76601%num); (76603%num); (76605%num); (76607%num);
 (76609%num); (76652%num); (76654%num); (76656%num)].
Definition regs : seq VarOrder.T := [::
 (76571%num); (76572%num); (76575%num); (76576%num); (76581%num); (76582%num); (76593%num); (76594%num);
 (11075%num); (11073%num); (11501%num); (11511%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_32493; lo_module_0_stmt_54425; lo_module_0_stmt_54426; lo_module_0_stmt_54427; lo_module_0_stmt_54428; lo_module_0_stmt_55793; lo_module_0_stmt_28322; lo_module_0_stmt_28324;
 lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340;
 lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377;
 lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415;
 lo_module_0_stmt_28420; lo_module_0_stmt_28426; lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480;
 lo_module_0_stmt_28484; lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524;
 lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542;
 lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573;
 lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604;
 lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618;
 lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631;
 lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640;
 lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648;
 lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656;
 lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664;
 lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672;
 lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680;
 lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688;
 lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696;
 lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704;
 lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712;
 lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720;
 lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_55794; lo_module_0_stmt_55795;
 lo_module_0_stmt_55796; lo_module_0_stmt_55797; lo_module_0_stmt_55798; lo_module_0_stmt_55799; lo_module_0_stmt_55801; lo_module_0_stmt_55802; lo_module_0_stmt_55803; lo_module_0_stmt_57004;
 lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_57007; lo_module_0_stmt_57008; lo_module_0_stmt_57009; lo_module_0_stmt_57011; lo_module_0_stmt_57012; lo_module_0_stmt_57013;
 lo_module_0_stmt_57014; lo_module_0_stmt_57015; lo_module_0_stmt_57016; lo_module_0_stmt_57017; lo_module_0_stmt_57019; lo_module_0_stmt_57020; lo_module_0_stmt_57021; lo_module_0_stmt_58222;
 lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422;
 lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430;
 lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438;
 lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_26446;
 lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734;
 lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742;
 lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750;
 lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757; lo_module_0_stmt_28758;
 lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_58226; lo_module_0_stmt_58227; lo_module_0_stmt_58228; lo_module_0_stmt_58230; lo_module_0_stmt_58231;
 lo_module_0_stmt_58232; lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_59436; lo_module_0_stmt_59437; lo_module_0_stmt_59438; lo_module_0_stmt_59440;
 lo_module_0_stmt_59441; lo_module_0_stmt_59442; lo_module_0_stmt_59443; lo_module_0_stmt_59444; lo_module_0_stmt_59445; lo_module_0_stmt_59446; lo_module_0_stmt_21392; lo_module_0_stmt_21393;
 lo_module_0_stmt_19937; lo_module_0_stmt_19723; lo_module_0_stmt_19777; lo_module_0_stmt_19778; lo_module_0_stmt_19721; lo_module_0_stmt_19780; lo_module_0_stmt_19781; lo_module_0_stmt_19782;
 lo_module_0_stmt_19768; lo_module_0_stmt_19784; lo_module_0_stmt_19785; lo_module_0_stmt_19786; lo_module_0_stmt_19762; lo_module_0_stmt_19788; lo_module_0_stmt_19789; lo_module_0_stmt_19790;
 lo_module_0_stmt_19690; lo_module_0_stmt_19792; lo_module_0_stmt_19793; lo_module_0_stmt_19794; lo_module_0_stmt_19729; lo_module_0_stmt_19796; lo_module_0_stmt_19797; lo_module_0_stmt_19798;
 lo_module_0_stmt_19686; lo_module_0_stmt_19800; lo_module_0_stmt_19801; lo_module_0_stmt_19802; lo_module_0_stmt_19692; lo_module_0_stmt_19804; lo_module_0_stmt_19805; lo_module_0_stmt_19806;
 lo_module_0_stmt_19742; lo_module_0_stmt_19808; lo_module_0_stmt_19809; lo_module_0_stmt_19810; lo_module_0_stmt_19736; lo_module_0_stmt_19812; lo_module_0_stmt_19813; lo_module_0_stmt_19814;
 lo_module_0_stmt_19722; lo_module_0_stmt_19816; lo_module_0_stmt_19817; lo_module_0_stmt_19818; lo_module_0_stmt_19820; lo_module_0_stmt_19821; lo_module_0_stmt_19822; lo_module_0_stmt_19593;
 lo_module_0_stmt_19713; lo_module_0_stmt_19592; lo_module_0_stmt_19714; lo_module_0_stmt_19715; lo_module_0_stmt_19591; lo_module_0_stmt_19716; lo_module_0_stmt_19717; lo_module_0_stmt_19590;
 lo_module_0_stmt_19708; lo_module_0_stmt_19589; lo_module_0_stmt_19709; lo_module_0_stmt_19710; lo_module_0_stmt_19588; lo_module_0_stmt_19711; lo_module_0_stmt_19712; lo_module_0_stmt_19718;
 lo_module_0_stmt_19587; lo_module_0_stmt_19702; lo_module_0_stmt_19586; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19585; lo_module_0_stmt_19705; lo_module_0_stmt_19706;
 lo_module_0_stmt_19584; lo_module_0_stmt_19697; lo_module_0_stmt_19583; lo_module_0_stmt_19698; lo_module_0_stmt_19699; lo_module_0_stmt_19582; lo_module_0_stmt_19700; lo_module_0_stmt_19701;
 lo_module_0_stmt_19707; lo_module_0_stmt_19719; lo_module_0_stmt_19824; lo_module_0_stmt_19825; lo_module_0_stmt_19826; lo_module_0_stmt_19650; lo_module_0_stmt_19828; lo_module_0_stmt_19829;
 lo_module_0_stmt_19830; lo_module_0_stmt_19734; lo_module_0_stmt_19832; lo_module_0_stmt_19833; lo_module_0_stmt_19834; lo_module_0_stmt_19732; lo_module_0_stmt_19836; lo_module_0_stmt_19837;
 lo_module_0_stmt_19838; lo_module_0_stmt_19673; lo_module_0_stmt_19840; lo_module_0_stmt_19841; lo_module_0_stmt_19842; lo_module_0_stmt_19772; lo_module_0_stmt_19844; lo_module_0_stmt_19845;
 lo_module_0_stmt_19846; lo_module_0_stmt_19696; lo_module_0_stmt_19848; lo_module_0_stmt_19849; lo_module_0_stmt_19850; lo_module_0_stmt_19728; lo_module_0_stmt_19852; lo_module_0_stmt_19853;
 lo_module_0_stmt_19854; lo_module_0_stmt_19726; lo_module_0_stmt_19856; lo_module_0_stmt_19857; lo_module_0_stmt_19858; lo_module_0_stmt_19671; lo_module_0_stmt_19860; lo_module_0_stmt_19861;
 lo_module_0_stmt_19862; lo_module_0_stmt_19766; lo_module_0_stmt_19864; lo_module_0_stmt_19865; lo_module_0_stmt_19866; lo_module_0_stmt_19752; lo_module_0_stmt_19753; lo_module_0_stmt_19750;
 lo_module_0_stmt_19751; lo_module_0_stmt_19754; lo_module_0_stmt_19747; lo_module_0_stmt_19748; lo_module_0_stmt_19745; lo_module_0_stmt_19746; lo_module_0_stmt_19749; lo_module_0_stmt_19755;
 lo_module_0_stmt_19756; lo_module_0_stmt_19868; lo_module_0_stmt_19869; lo_module_0_stmt_19870; lo_module_0_stmt_19675; lo_module_0_stmt_19872; lo_module_0_stmt_19873; lo_module_0_stmt_19874;
 lo_module_0_stmt_19764; lo_module_0_stmt_19876; lo_module_0_stmt_19877; lo_module_0_stmt_19878; lo_module_0_stmt_19730; lo_module_0_stmt_19880; lo_module_0_stmt_19881; lo_module_0_stmt_19882;
 lo_module_0_stmt_19770; lo_module_0_stmt_19884; lo_module_0_stmt_19885; lo_module_0_stmt_19886; lo_module_0_stmt_19724; lo_module_0_stmt_19888; lo_module_0_stmt_19889; lo_module_0_stmt_19890;
 lo_module_0_stmt_19760; lo_module_0_stmt_19892; lo_module_0_stmt_19893; lo_module_0_stmt_19894; lo_module_0_stmt_19738; lo_module_0_stmt_19896; lo_module_0_stmt_19897; lo_module_0_stmt_19898;
 lo_module_0_stmt_19725; lo_module_0_stmt_19900; lo_module_0_stmt_19901; lo_module_0_stmt_19902; lo_module_0_stmt_19740; lo_module_0_stmt_19904; lo_module_0_stmt_19905; lo_module_0_stmt_19906;
 lo_module_0_stmt_19744; lo_module_0_stmt_19908; lo_module_0_stmt_19909; lo_module_0_stmt_19910; lo_module_0_stmt_19688; lo_module_0_stmt_19912; lo_module_0_stmt_19913; lo_module_0_stmt_19914;
 lo_module_0_stmt_19758; lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19694; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19922;
 lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939;
 lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946;
 lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19691; lo_module_0_stmt_20028; lo_module_0_stmt_20029;
 lo_module_0_stmt_20030; lo_module_0_stmt_20031; lo_module_0_stmt_26146; lo_module_0_stmt_26149; lo_module_0_stmt_30369; lo_module_0_stmt_32261; lo_module_0_stmt_32298; lo_module_0_stmt_32326;
 lo_module_0_stmt_32337; lo_module_0_stmt_32344; lo_module_0_stmt_32350; lo_module_0_stmt_32682; lo_module_0_stmt_37143; lo_module_0_stmt_37146; lo_module_0_stmt_37152; lo_module_0_stmt_37158;
 lo_module_0_stmt_74767; lo_module_0_stmt_74768; lo_module_0_stmt_74769; lo_module_0_stmt_74770; lo_module_0_stmt_54807; lo_module_0_stmt_74772; lo_module_0_stmt_74773; lo_module_0_stmt_74774;
 lo_module_0_stmt_74775; lo_module_0_stmt_74776; lo_module_0_stmt_74777; lo_module_0_stmt_74779; lo_module_0_stmt_74780; lo_module_0_stmt_74781; lo_module_0_stmt_74782; lo_module_0_stmt_74783;
 lo_module_0_stmt_74784; lo_module_0_stmt_74786; lo_module_0_stmt_74787; lo_module_0_stmt_74788; lo_module_0_stmt_74789; lo_module_0_stmt_74790; lo_module_0_stmt_74791; lo_module_0_stmt_74793;
 lo_module_0_stmt_74794; lo_module_0_stmt_74795; lo_module_0_stmt_74796; lo_module_0_stmt_74797; lo_module_0_stmt_74798; lo_module_0_stmt_74800; lo_module_0_stmt_74801; lo_module_0_stmt_74802;
 lo_module_0_stmt_74803; lo_module_0_stmt_74804; lo_module_0_stmt_74805; lo_module_0_stmt_74757; lo_module_0_stmt_74758; lo_module_0_stmt_74759; lo_module_0_stmt_74761; lo_module_0_stmt_74760;
 lo_module_0_stmt_74762; lo_module_0_stmt_74763; lo_module_0_stmt_20740; lo_module_0_stmt_20741; lo_module_0_stmt_20738; lo_module_0_stmt_20739; lo_module_0_stmt_20742; lo_module_0_stmt_20735;
 lo_module_0_stmt_20736; lo_module_0_stmt_20733; lo_module_0_stmt_20734; lo_module_0_stmt_20737; lo_module_0_stmt_20743; lo_module_0_stmt_20744; lo_module_0_stmt_20836; lo_module_0_stmt_20724;
 lo_module_0_stmt_20725; lo_module_0_stmt_20726; lo_module_0_stmt_20727; lo_module_0_stmt_20728; lo_module_0_stmt_20729; lo_module_0_stmt_20730; lo_module_0_stmt_20731; lo_module_0_stmt_20732;
 lo_module_0_stmt_20809; lo_module_0_stmt_20811; lo_module_0_stmt_20813; lo_module_0_stmt_20815; lo_module_0_stmt_20817; lo_module_0_stmt_20819; lo_module_0_stmt_20821; lo_module_0_stmt_20823;
 lo_module_0_stmt_20825; lo_module_0_stmt_20827; lo_module_0_stmt_20829; lo_module_0_stmt_20831; lo_module_0_stmt_20833; lo_module_0_stmt_20835; lo_module_0_stmt_20837; lo_module_0_stmt_20838;
 lo_module_0_stmt_19693; lo_module_0_stmt_20256; lo_module_0_stmt_20257; lo_module_0_stmt_20258; lo_module_0_stmt_20259; lo_module_0_stmt_55115; lo_module_0_stmt_63619; lo_module_0_stmt_63620;
 lo_module_0_stmt_63621; lo_module_0_stmt_63622; lo_module_0_stmt_63623; lo_module_0_stmt_63624; lo_module_0_stmt_63626; lo_module_0_stmt_63627; lo_module_0_stmt_63628; lo_module_0_stmt_63629;
 lo_module_0_stmt_63630; lo_module_0_stmt_63631; lo_module_0_stmt_63633; lo_module_0_stmt_63634; lo_module_0_stmt_63635; lo_module_0_stmt_63636; lo_module_0_stmt_63637; lo_module_0_stmt_63638;
 lo_module_0_stmt_63640; lo_module_0_stmt_63641; lo_module_0_stmt_63642; lo_module_0_stmt_63643; lo_module_0_stmt_63644; lo_module_0_stmt_63645; lo_module_0_stmt_63647; lo_module_0_stmt_63648;
 lo_module_0_stmt_63649; lo_module_0_stmt_63650; lo_module_0_stmt_63651; lo_module_0_stmt_63652; lo_module_0_stmt_63608; lo_module_0_stmt_63609; lo_module_0_stmt_63610; lo_module_0_stmt_63612;
 lo_module_0_stmt_63611; lo_module_0_stmt_63613; lo_module_0_stmt_63614; lo_module_0_stmt_63680; lo_module_0_stmt_63681; lo_module_0_stmt_63682; lo_module_0_stmt_63683; lo_module_0_stmt_19741;
 lo_module_0_stmt_20035; lo_module_0_stmt_20036; lo_module_0_stmt_20037; lo_module_0_stmt_20038; lo_module_0_stmt_54823; lo_module_0_stmt_74296; lo_module_0_stmt_74297; lo_module_0_stmt_74298;
 lo_module_0_stmt_74299; lo_module_0_stmt_74300; lo_module_0_stmt_74301; lo_module_0_stmt_74303; lo_module_0_stmt_74304; lo_module_0_stmt_74305; lo_module_0_stmt_74306; lo_module_0_stmt_74307;
 lo_module_0_stmt_74308; lo_module_0_stmt_74310; lo_module_0_stmt_74311; lo_module_0_stmt_74312; lo_module_0_stmt_74313; lo_module_0_stmt_74314; lo_module_0_stmt_74315; lo_module_0_stmt_74317;
 lo_module_0_stmt_74318; lo_module_0_stmt_74319; lo_module_0_stmt_74320; lo_module_0_stmt_74321; lo_module_0_stmt_74322; lo_module_0_stmt_74324; lo_module_0_stmt_74325; lo_module_0_stmt_74326;
 lo_module_0_stmt_74327; lo_module_0_stmt_74328; lo_module_0_stmt_74329; lo_module_0_stmt_74285; lo_module_0_stmt_74286; lo_module_0_stmt_74287; lo_module_0_stmt_74289; lo_module_0_stmt_74288;
 lo_module_0_stmt_74290; lo_module_0_stmt_74291; lo_module_0_stmt_19735; lo_module_0_stmt_20042; lo_module_0_stmt_20043; lo_module_0_stmt_20044; lo_module_0_stmt_20045].
Definition positions : seq nat := [::
 32493; 54425; 54426; 54427; 54428; 55793; 28322; 28324;
 28326; 28328; 28330; 28332; 28334; 28336; 28338; 28340;
 28342; 28347; 28352; 28357; 28362; 28367; 28372; 28377;
 28382; 28387; 28392; 28397; 28402; 28407; 28411; 28415;
 28420; 28426; 28434; 28442; 28446; 28457; 28466; 28480;
 28484; 28492; 28500; 28504; 28509; 28514; 28519; 28524;
 28529; 28531; 28533; 28535; 28537; 28538; 28540; 28542;
 28544; 28546; 28548; 28553; 28558; 28563; 28568; 28573;
 28578; 28583; 28588; 28593; 28598; 28600; 28602; 28604;
 28606; 28608; 28610; 28612; 28614; 28616; 28617; 28618;
 28619; 28621; 28623; 28625; 28627; 28629; 28630; 28631;
 28632; 28633; 28634; 28635; 28637; 28638; 28639; 28640;
 28641; 28642; 28643; 28644; 28645; 28646; 28647; 28648;
 28649; 28650; 28651; 28652; 28653; 28654; 28655; 28656;
 28657; 28658; 28659; 28660; 28661; 28662; 28663; 28664;
 28665; 28666; 28667; 28668; 28669; 28670; 28671; 28672;
 28673; 28674; 28675; 28676; 28677; 28678; 28679; 28680;
 28681; 28682; 28683; 28684; 28685; 28686; 28687; 28688;
 28689; 28690; 28691; 28692; 28693; 28694; 28695; 28696;
 28697; 28698; 28699; 28700; 28701; 28702; 28703; 28704;
 28705; 28706; 28707; 28708; 28709; 28710; 28711; 28712;
 28713; 28714; 28715; 28716; 28717; 28718; 28719; 28720;
 28721; 28722; 28723; 28724; 28725; 28726; 55794; 55795;
 55796; 55797; 55798; 55799; 55801; 55802; 55803; 57004;
 57005; 57006; 57007; 57008; 57009; 57011; 57012; 57013;
 57014; 57015; 57016; 57017; 57019; 57020; 57021; 58222;
 26415; 26416; 26417; 26418; 26419; 26420; 26421; 26422;
 26423; 26424; 26425; 26426; 26427; 26428; 26429; 26430;
 26431; 26432; 26433; 26434; 26435; 26436; 26437; 26438;
 26439; 26440; 26441; 26442; 26443; 26444; 26445; 26446;
 28727; 28728; 28729; 28730; 28731; 28732; 28733; 28734;
 28735; 28736; 28737; 28738; 28739; 28740; 28741; 28742;
 28743; 28744; 28745; 28746; 28747; 28748; 28749; 28750;
 28751; 28752; 28753; 28754; 28755; 28756; 28757; 28758;
 58223; 58224; 58225; 58226; 58227; 58228; 58230; 58231;
 58232; 59433; 59434; 59435; 59436; 59437; 59438; 59440;
 59441; 59442; 59443; 59444; 59445; 59446; 21392; 21393;
 19937; 19723; 19777; 19778; 19721; 19780; 19781; 19782;
 19768; 19784; 19785; 19786; 19762; 19788; 19789; 19790;
 19690; 19792; 19793; 19794; 19729; 19796; 19797; 19798;
 19686; 19800; 19801; 19802; 19692; 19804; 19805; 19806;
 19742; 19808; 19809; 19810; 19736; 19812; 19813; 19814;
 19722; 19816; 19817; 19818; 19820; 19821; 19822; 19593;
 19713; 19592; 19714; 19715; 19591; 19716; 19717; 19590;
 19708; 19589; 19709; 19710; 19588; 19711; 19712; 19718;
 19587; 19702; 19586; 19703; 19704; 19585; 19705; 19706;
 19584; 19697; 19583; 19698; 19699; 19582; 19700; 19701;
 19707; 19719; 19824; 19825; 19826; 19650; 19828; 19829;
 19830; 19734; 19832; 19833; 19834; 19732; 19836; 19837;
 19838; 19673; 19840; 19841; 19842; 19772; 19844; 19845;
 19846; 19696; 19848; 19849; 19850; 19728; 19852; 19853;
 19854; 19726; 19856; 19857; 19858; 19671; 19860; 19861;
 19862; 19766; 19864; 19865; 19866; 19752; 19753; 19750;
 19751; 19754; 19747; 19748; 19745; 19746; 19749; 19755;
 19756; 19868; 19869; 19870; 19675; 19872; 19873; 19874;
 19764; 19876; 19877; 19878; 19730; 19880; 19881; 19882;
 19770; 19884; 19885; 19886; 19724; 19888; 19889; 19890;
 19760; 19892; 19893; 19894; 19738; 19896; 19897; 19898;
 19725; 19900; 19901; 19902; 19740; 19904; 19905; 19906;
 19744; 19908; 19909; 19910; 19688; 19912; 19913; 19914;
 19758; 19916; 19917; 19918; 19694; 19920; 19921; 19922;
 19923; 19924; 19925; 19938; 19943; 19926; 19927; 19939;
 19944; 19774; 19775; 19940; 19945; 19928; 19941; 19946;
 19929; 19930; 19942; 19947; 19948; 19691; 20028; 20029;
 20030; 20031; 26146; 26149; 30369; 32261; 32298; 32326;
 32337; 32344; 32350; 32682; 37143; 37146; 37152; 37158;
 74767; 74768; 74769; 74770; 54807; 74772; 74773; 74774;
 74775; 74776; 74777; 74779; 74780; 74781; 74782; 74783;
 74784; 74786; 74787; 74788; 74789; 74790; 74791; 74793;
 74794; 74795; 74796; 74797; 74798; 74800; 74801; 74802;
 74803; 74804; 74805; 74757; 74758; 74759; 74761; 74760;
 74762; 74763; 20740; 20741; 20738; 20739; 20742; 20735;
 20736; 20733; 20734; 20737; 20743; 20744; 20836; 20724;
 20725; 20726; 20727; 20728; 20729; 20730; 20731; 20732;
 20809; 20811; 20813; 20815; 20817; 20819; 20821; 20823;
 20825; 20827; 20829; 20831; 20833; 20835; 20837; 20838;
 19693; 20256; 20257; 20258; 20259; 55115; 63619; 63620;
 63621; 63622; 63623; 63624; 63626; 63627; 63628; 63629;
 63630; 63631; 63633; 63634; 63635; 63636; 63637; 63638;
 63640; 63641; 63642; 63643; 63644; 63645; 63647; 63648;
 63649; 63650; 63651; 63652; 63608; 63609; 63610; 63612;
 63611; 63613; 63614; 63680; 63681; 63682; 63683; 19741;
 20035; 20036; 20037; 20038; 54823; 74296; 74297; 74298;
 74299; 74300; 74301; 74303; 74304; 74305; 74306; 74307;
 74308; 74310; 74311; 74312; 74313; 74314; 74315; 74317;
 74318; 74319; 74320; 74321; 74322; 74324; 74325; 74326;
 74327; 74328; 74329; 74285; 74286; 74287; 74289; 74288;
 74290; 74291; 19735; 20042; 20043; 20044; 20045; 22483;
 22810; 23456; 93845; 94472; 92994; 93315; 92658; 32493;
 55799; 57009; 57017; 58228; 59438; 59446; 91290; 54425;
 59447; 59448; 59449; 59450; 59451; 59452; 59453; 59454;
 59455; 59456; 59457; 59458; 59459; 59460; 59461; 59462;
 59463; 59464; 59465; 59466; 59467; 59468; 59469; 59470;
 59471; 59472; 59473; 59474; 59475; 59476; 59477; 59478;
 59479; 59480; 88790; 90741; 91991; 90115; 90116; 90117;
 92347; 89388; 21393; 20031; 20032; 21401; 21489; 22484;
 22811; 23457; 93846; 94473; 92995; 93316; 92659; 74768;
 74770; 74777; 74784; 74791; 74798; 74805; 74763; 91291;
 54807; 74764; 74806; 74807; 74808; 74809; 74810; 74811;
 74812; 74813; 74814; 74815; 74816; 74817; 74818; 74819;
 74820; 74821; 74822; 74823; 74824; 74825; 74826; 74827;
 74828; 74829; 74830; 74831; 74832; 74833; 74834; 74835;
 74836; 74837; 74838; 88791; 90742; 91983; 90118; 90119;
 90120; 92348; 89389; 20838; 20259; 20260; 21400; 21488;
 22071; 22597; 23243; 93632; 94259; 92781; 93102; 92445;
 63624; 63631; 63638; 63645; 63652; 63614; 91077; 55115;
 63615; 63653; 63654; 63655; 63656; 63657; 63658; 63659;
 63660; 63661; 63662; 63663; 63664; 63665; 63666; 63667;
 63668; 63669; 63670; 63671; 63672; 63673; 63674; 63675;
 63676; 63677; 63678; 63679; 63681; 63683; 63684; 63685;
 63686; 63687; 63688; 63689; 88577; 90528; 91963; 89476;
 89477; 89478; 92134; 89175; 20038; 20039; 20838; 21412;
 21492; 22064; 22592; 23238; 93627; 94254; 92776; 93097;
 92440; 74301; 74308; 74315; 74322; 74329; 74291; 91072;
 54823; 74292; 74330; 74331; 74332; 74333; 74334; 74335;
 74336; 74337; 74338; 74339; 74340; 74341; 74342; 74343;
 74344; 74345; 74346; 74347; 74348; 74349; 74350; 74351;
 74352; 74353; 74354; 74355; 74356; 74357; 74358; 88572;
 90523; 91947; 89461; 89462; 89463; 92129; 89170; 20045;
 20046].
Definition statements := type_slice ++ CSRPortTrapWriteCones.sepc_slice ++ CSRPortTrapWriteCones.scause_slice ++ CSRPortTrapWriteCones.mcause_slice ++ CSRPortTrapWriteCones.mcounteren_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortTrapWriteCones.sepc_widths ++ CSRPortTrapWriteCones.scause_widths ++ CSRPortTrapWriteCones.mcause_widths ++ CSRPortTrapWriteCones.mcounteren_widths.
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
End CSRPortTrapWriteCertificate.

Module CSRPortTrapWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortTrapWriteCertificate.type_slice CSRPortTrapWriteCertificate.leaves CSRPortTrapWriteCertificate.required CSRPortTrapWriteCertificate.positions CSRPortTrapWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortTrapWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortTrapWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortTrapWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortTrapWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortTrapWriteCertificate.leaves te CSRPortTrapWriteCertificate.initial ->
 CSRPortTrapWriteCones.widths te CSRPortTrapWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortTrapWriteCertificate.type_slice CSRPortTrapWriteCertificate.leaves CSRPortTrapWriteCertificate.initial Nodes CSRPortTrapWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortTrapWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortTrapWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortTrapWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortTrapWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortTrapWriteCones.widths te CSRPortTrapWriteCertificate.required /\
 CSRPortTrapWriteCones.equations choices phase te s CSRPortTrapWriteCones.sepc_slice /\
 CSRPortTrapWriteCones.equations choices phase te s CSRPortTrapWriteCones.scause_slice /\
 CSRPortTrapWriteCones.equations choices phase te s CSRPortTrapWriteCones.mcause_slice /\
 CSRPortTrapWriteCones.equations choices phase te s CSRPortTrapWriteCones.mcounteren_slice.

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
 have All st : List.In st CSRPortTrapWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortTrapWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortTrapWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortTrapWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortTrapWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortTrapWriteCertificate.initial Frame).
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
End CSRPortTrapWriteEvaluation.

Module CSRPortTrapBindings.

Definition sepc_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76668%num))).
Lemma sepc_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76571%num) 64 (76043%num) 19653 22845 sepc_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sepc_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76571%num)).
Lemma sepc_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76572%num) 64 (76043%num) 21605 22899 sepc_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sepc_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11625%num)) (@Eref VarOrder.T (11624%num))).
Lemma sepc_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11075%num) 64 (10445%num) 89119 91010 sepc_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition scause_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76667%num))).
Lemma scause_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76575%num) 64 (76043%num) 19654 22846 scause_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition scause_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76575%num)).
Lemma scause_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76576%num) 64 (76043%num) 21603 22897 scause_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition scause_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (11623%num)) (@Eref VarOrder.T (11622%num))).
Lemma scause_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11073%num) 64 (10445%num) 89120 91011 scause_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mcause_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76690%num))).
Lemma mcause_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76581%num) 64 (76043%num) 19517 22821 mcause_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mcause_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76581%num)).
Lemma mcause_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76582%num) 64 (76043%num) 21600 22894 mcause_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mcause_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12051%num)) (@Eref VarOrder.T (12050%num))).
Lemma mcause_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11501%num) 64 (10445%num) 88906 90797 mcause_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mcounteren_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76691%num))).
Lemma mcounteren_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76593%num) 64 (76043%num) 19516 22820 mcounteren_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mcounteren_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76593%num)).
Lemma mcounteren_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76594%num) 64 (76043%num) 21594 22888 mcounteren_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mcounteren_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12061%num)) (@Eref VarOrder.T (12060%num))).
Lemma mcounteren_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11511%num) 64 (10445%num) 88901 90792 mcounteren_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortTrapBindings.

Module GroupWrites.
Import CSRPortData.CSRPortData CSRPortTrapWriteCones CSRPortTrapLogic.CSRPortTrapLogic.
(* The reference effect is selected from six masked write ports by the
   generated decode tree. None means the old register value is selected. *)
Definition sepc_write (s : Store.t) : option bits :=
 let e45395 := choose s (31188%num) (Some (Store.acc (45396%num) s)) None in
 let e45394 := choose s (30706%num) e45395 None in
 let e45393 := choose s (30666%num) e45394 None in
 let e45387 := choose s (30588%num) e45393 None in
 let e45391 := choose s (28581%num) (Some (Store.acc (45392%num) s)) e45387 in
 let e45390 := choose s (28545%num) e45391 e45387 in
 let e45389 := choose s (28538%num) e45390 e45387 in
 let e45388 := choose s (28500%num) e45389 e45387 in
 let e45381 := choose s (28418%num) e45388 e45387 in
 let e45385 := choose s (26411%num) (Some (Store.acc (45386%num) s)) e45381 in
 let e45384 := choose s (26375%num) e45385 e45381 in
 let e45383 := choose s (26368%num) e45384 e45381 in
 let e45382 := choose s (26329%num) e45383 e45381 in
 let e45376 := choose s (26247%num) e45382 e45381 in
 let e45379 := choose s (24206%num) (Some (Store.acc (45380%num) s)) e45376 in
 let e45378 := choose s (24168%num) e45379 e45376 in
 let e45377 := choose s (24129%num) e45378 e45376 in
 let e45370 := choose s (24051%num) e45377 e45376 in
 let e45374 := choose s (22044%num) (Some (Store.acc (45375%num) s)) e45370 in
 let e45373 := choose s (22008%num) e45374 e45370 in
 let e45372 := choose s (22003%num) e45373 e45370 in
 let e45371 := choose s (21965%num) e45372 e45370 in
 let e45364 := choose s (21887%num) e45371 e45370 in
 let e45368 := choose s (19712%num) (Some (Store.acc (45369%num) s)) e45364 in
 let e45367 := choose s (19676%num) e45368 e45364 in
 let e45366 := choose s (19670%num) e45367 e45364 in
 let e45365 := choose s (19631%num) e45366 e45364 in
 let e45360 := choose s (19553%num) e45365 e45364 in
 let e45363 := choose s (19455%num) (Some (Store.acc (19147%num) s)) e45360 in
 let e45362 := choose s (19449%num) (Some (Store.acc (19147%num) s)) e45363 in
 let e45361 := choose s (19320%num) e45362 e45360 in
 let e45359 := choose s (19315%num) e45361 e45360 in
 let e45358 := choose s (11610%num) e45359 None in
 e45358.
Lemma sepc_paths choices phase te s prior recent :
 equations choices phase te s sepc_slice -> widths te sepc_widths ->
 TE.vtyp (76571%num) te = Fuint 64 -> TE.vtyp (76572%num) te = Fuint 64 ->
 TE.vtyp (11075%num) te = Fuint 64 ->
 related prior recent s (76571%num) (76572%num) (11075%num) (79194%num) (79193%num) ->
 aligns prior s (79194%num) (79193%num) (sepc_write s) ->
 Store.acc (9986%num) s = [::true] /\
 wire te s (11625%num) (zeros 64) /\
 wire te s (11624%num) (Store.acc (76572%num) s) /\
 wire te s (76668%num) (resolve (priority s (79194%num) (79193%num)) (Store.acc (76571%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76559 : wire te s (76571%num) (Store.acc (76571%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76560 : wire te s (76572%num) (resolve (pending prior (79194%num) (79193%num)) old) := conj Td Delay.
 have H11075 : wire te s (11075%num) old := conj Tr Ref.
 destruct T as [T9675 T].
 destruct T as [T9078 T].
 destruct T as [T7712 T].
 destruct T as [T8623 T].
 destruct T as [T76117 T].
 destruct T as [T10505 T].
 destruct T as [T12159 T].
 destruct T as [T19147 T].
 destruct T as [T45369 T].
 destruct T as [T45375 T].
 destruct T as [T45380 T].
 destruct T as [T45386 T].
 destruct T as [T45392 T].
 destruct T as [T45396 T].
 destruct T as [T11076 T].
 destruct T as [T10165 T].
 destruct T as [T78009 T].
 destruct T as [T79181 T].
 destruct E as [E76688 E].
 destruct E as [E76117 E].
 destruct E as [E8623 E].
 destruct E as [E7711 E].
 destruct E as [E7712 E].
 destruct E as [E9077 E].
 destruct E as [E9078 E].
 destruct E as [E9675 E].
 destruct E as [E19147 E].
 destruct E as [E45369 E].
 destruct E as [E45375 E].
 destruct E as [E45380 E].
 destruct E as [E45386 E].
 destruct E as [E45392 E].
 destruct E as [E45396 E].
 destruct E as [E11076 E].
 destruct E as [E21041 E].
 destruct E as [E45395 E].
 destruct E as [E45394 E].
 destruct E as [E45393 E].
 destruct E as [E45387 E].
 destruct E as [E45391 E].
 destruct E as [E45390 E].
 destruct E as [E45389 E].
 destruct E as [E45388 E].
 destruct E as [E45381 E].
 destruct E as [E45385 E].
 destruct E as [E45384 E].
 destruct E as [E45383 E].
 destruct E as [E45382 E].
 destruct E as [E45376 E].
 destruct E as [E45379 E].
 destruct E as [E45378 E].
 destruct E as [E45377 E].
 destruct E as [E45370 E].
 destruct E as [E45374 E].
 destruct E as [E45373 E].
 destruct E as [E45372 E].
 destruct E as [E45371 E].
 destruct E as [E45364 E].
 destruct E as [E45368 E].
 destruct E as [E45367 E].
 destruct E as [E45366 E].
 destruct E as [E45365 E].
 destruct E as [E45360 E].
 destruct E as [E45363 E].
 destruct E as [E45362 E].
 destruct E as [E45361 E].
 destruct E as [E45359 E].
 destruct E as [E45358 E].
 destruct E as [E13541 E].
 destruct E as [E12159 E].
 destruct E as [E10505 E].
 destruct E as [E9986 E].
 destruct E as [E13040 E].
 destruct E as [E13039 E].
 destruct E as [E11625 E].
 destruct E as [E10165 E].
 destruct E as [E11624 E].
 destruct E as [E78009 E].
 destruct E as [E79181 E].
 destruct E as [E77894 E].
 destruct E as [E77895 E].
 destruct E as [E76656 E].
 have H76688 := alias choices phase te s (76700%num) (76572%num) _ E76688 H76560.
 have H76117 := connect choices phase te s (76129%num) (76700%num) _ E76117 T76117 H76688.
 have H8623 := connect choices phase te s (8623%num) (76129%num) _ E8623 T8623 H76117.
 have H7711 := alias choices phase te s (7711%num) (8623%num) _ E7711 H8623.
 have H7712 := connect choices phase te s (7712%num) (7711%num) _ E7712 T7712 H7711.
 have H9077 := alias choices phase te s (9077%num) (7712%num) _ E9077 H7712.
 have H9078 := connect choices phase te s (9078%num) (9077%num) _ E9078 T9078 H9077.
 have H9675 := connect choices phase te s (9675%num) (9078%num) _ E9675 T9675 H9078.
 have H19147 := leaf choices phase te s (19147%num) (@Eref VarOrder.T (11602%num)) E19147 T19147.
 have H45369 := leaf choices phase te s (45369%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (49025%num)) (@Eref VarOrder.T (49024%num))) E45369 T45369.
 have H45375 := leaf choices phase te s (45375%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (47820%num)) (@Eref VarOrder.T (47819%num))) E45375 T45375.
 have H45380 := leaf choices phase te s (45380%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (47815%num)) (@Eref VarOrder.T (47814%num))) E45380 T45380.
 have H45386 := leaf choices phase te s (45386%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46609%num)) (@Eref VarOrder.T (46608%num))) E45386 T45386.
 have H45392 := leaf choices phase te s (45392%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45404%num)) (@Eref VarOrder.T (45403%num))) E45392 T45392.
 have H45396 := leaf choices phase te s (45396%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45398%num)) (@Eref VarOrder.T (45397%num))) E45396 T45396.
 have H11076 := connect choices phase te s (11076%num) (11075%num) _ E11076 T11076 H11075.
 have H21041 := alias choices phase te s (21041%num) (11076%num) _ E21041 H11076.
 pose e45395 := choose s (31188%num) (Some (Store.acc (45396%num) s)) None.
 have H45395 := branch choices phase te s (45395%num) (31188%num) (45396%num) (21041%num) (Some (Store.acc (45396%num) s)) None old E45395 H45396 H21041.
 pose e45394 := choose s (30706%num) e45395 None.
 have H45394 := branch choices phase te s (45394%num) (30706%num) (45395%num) (21041%num) e45395 None old E45394 H45395 H21041.
 pose e45393 := choose s (30666%num) e45394 None.
 have H45393 := branch choices phase te s (45393%num) (30666%num) (45394%num) (21041%num) e45394 None old E45393 H45394 H21041.
 pose e45387 := choose s (30588%num) e45393 None.
 have H45387 := branch choices phase te s (45387%num) (30588%num) (45393%num) (21041%num) e45393 None old E45387 H45393 H21041.
 pose e45391 := choose s (28581%num) (Some (Store.acc (45392%num) s)) e45387.
 have H45391 := branch choices phase te s (45391%num) (28581%num) (45392%num) (45387%num) (Some (Store.acc (45392%num) s)) e45387 old E45391 H45392 H45387.
 pose e45390 := choose s (28545%num) e45391 e45387.
 have H45390 := branch choices phase te s (45390%num) (28545%num) (45391%num) (45387%num) e45391 e45387 old E45390 H45391 H45387.
 pose e45389 := choose s (28538%num) e45390 e45387.
 have H45389 := branch choices phase te s (45389%num) (28538%num) (45390%num) (45387%num) e45390 e45387 old E45389 H45390 H45387.
 pose e45388 := choose s (28500%num) e45389 e45387.
 have H45388 := branch choices phase te s (45388%num) (28500%num) (45389%num) (45387%num) e45389 e45387 old E45388 H45389 H45387.
 pose e45381 := choose s (28418%num) e45388 e45387.
 have H45381 := branch choices phase te s (45381%num) (28418%num) (45388%num) (45387%num) e45388 e45387 old E45381 H45388 H45387.
 pose e45385 := choose s (26411%num) (Some (Store.acc (45386%num) s)) e45381.
 have H45385 := branch choices phase te s (45385%num) (26411%num) (45386%num) (45381%num) (Some (Store.acc (45386%num) s)) e45381 old E45385 H45386 H45381.
 pose e45384 := choose s (26375%num) e45385 e45381.
 have H45384 := branch choices phase te s (45384%num) (26375%num) (45385%num) (45381%num) e45385 e45381 old E45384 H45385 H45381.
 pose e45383 := choose s (26368%num) e45384 e45381.
 have H45383 := branch choices phase te s (45383%num) (26368%num) (45384%num) (45381%num) e45384 e45381 old E45383 H45384 H45381.
 pose e45382 := choose s (26329%num) e45383 e45381.
 have H45382 := branch choices phase te s (45382%num) (26329%num) (45383%num) (45381%num) e45383 e45381 old E45382 H45383 H45381.
 pose e45376 := choose s (26247%num) e45382 e45381.
 have H45376 := branch choices phase te s (45376%num) (26247%num) (45382%num) (45381%num) e45382 e45381 old E45376 H45382 H45381.
 pose e45379 := choose s (24206%num) (Some (Store.acc (45380%num) s)) e45376.
 have H45379 := branch choices phase te s (45379%num) (24206%num) (45380%num) (45376%num) (Some (Store.acc (45380%num) s)) e45376 old E45379 H45380 H45376.
 pose e45378 := choose s (24168%num) e45379 e45376.
 have H45378 := branch choices phase te s (45378%num) (24168%num) (45379%num) (45376%num) e45379 e45376 old E45378 H45379 H45376.
 pose e45377 := choose s (24129%num) e45378 e45376.
 have H45377 := branch choices phase te s (45377%num) (24129%num) (45378%num) (45376%num) e45378 e45376 old E45377 H45378 H45376.
 pose e45370 := choose s (24051%num) e45377 e45376.
 have H45370 := branch choices phase te s (45370%num) (24051%num) (45377%num) (45376%num) e45377 e45376 old E45370 H45377 H45376.
 pose e45374 := choose s (22044%num) (Some (Store.acc (45375%num) s)) e45370.
 have H45374 := branch choices phase te s (45374%num) (22044%num) (45375%num) (45370%num) (Some (Store.acc (45375%num) s)) e45370 old E45374 H45375 H45370.
 pose e45373 := choose s (22008%num) e45374 e45370.
 have H45373 := branch choices phase te s (45373%num) (22008%num) (45374%num) (45370%num) e45374 e45370 old E45373 H45374 H45370.
 pose e45372 := choose s (22003%num) e45373 e45370.
 have H45372 := branch choices phase te s (45372%num) (22003%num) (45373%num) (45370%num) e45373 e45370 old E45372 H45373 H45370.
 pose e45371 := choose s (21965%num) e45372 e45370.
 have H45371 := branch choices phase te s (45371%num) (21965%num) (45372%num) (45370%num) e45372 e45370 old E45371 H45372 H45370.
 pose e45364 := choose s (21887%num) e45371 e45370.
 have H45364 := branch choices phase te s (45364%num) (21887%num) (45371%num) (45370%num) e45371 e45370 old E45364 H45371 H45370.
 pose e45368 := choose s (19712%num) (Some (Store.acc (45369%num) s)) e45364.
 have H45368 := branch choices phase te s (45368%num) (19712%num) (45369%num) (45364%num) (Some (Store.acc (45369%num) s)) e45364 old E45368 H45369 H45364.
 pose e45367 := choose s (19676%num) e45368 e45364.
 have H45367 := branch choices phase te s (45367%num) (19676%num) (45368%num) (45364%num) e45368 e45364 old E45367 H45368 H45364.
 pose e45366 := choose s (19670%num) e45367 e45364.
 have H45366 := branch choices phase te s (45366%num) (19670%num) (45367%num) (45364%num) e45367 e45364 old E45366 H45367 H45364.
 pose e45365 := choose s (19631%num) e45366 e45364.
 have H45365 := branch choices phase te s (45365%num) (19631%num) (45366%num) (45364%num) e45366 e45364 old E45365 H45366 H45364.
 pose e45360 := choose s (19553%num) e45365 e45364.
 have H45360 := branch choices phase te s (45360%num) (19553%num) (45365%num) (45364%num) e45365 e45364 old E45360 H45365 H45364.
 pose e45363 := choose s (19455%num) (Some (Store.acc (19147%num) s)) e45360.
 have H45363 := branch choices phase te s (45363%num) (19455%num) (19147%num) (45360%num) (Some (Store.acc (19147%num) s)) e45360 old E45363 H19147 H45360.
 pose e45362 := choose s (19449%num) (Some (Store.acc (19147%num) s)) e45363.
 have H45362 := branch choices phase te s (45362%num) (19449%num) (19147%num) (45363%num) (Some (Store.acc (19147%num) s)) e45363 old E45362 H19147 H45363.
 pose e45361 := choose s (19320%num) e45362 e45360.
 have H45361 := branch choices phase te s (45361%num) (19320%num) (45362%num) (45360%num) e45362 e45360 old E45361 H45362 H45360.
 pose e45359 := choose s (19315%num) e45361 e45360.
 have H45359 := branch choices phase te s (45359%num) (19315%num) (45361%num) (45360%num) e45361 e45360 old E45359 H45361 H45360.
 pose e45358 := choose s (11610%num) e45359 None.
 have H45358 := branch choices phase te s (45358%num) (11610%num) (45359%num) (21041%num) e45359 None old E45358 H45359 H21041.
 change (wire te s (45358%num) (resolve (sepc_write s) old)) in H45358.
 rewrite -Match in H45358.
 have H13541 := alias choices phase te s (13541%num) (45358%num) _ E13541 H45358.
 have H12159 := connect choices phase te s (12159%num) (13541%num) _ E12159 T12159 H13541.
 have H10505 := connect choices phase te s (10505%num) (12159%num) _ E10505 T10505 H12159.
 have H9986 := compare choices phase te s (9986%num) (9675%num) (10505%num) _ _ E9986 H9675 H10505 Logic.eq_refl.
 have H13040 : wire te s (13040%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13040%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13040 Logic.eq_refl.
 have H13039 := alias choices phase te s (13039%num) (13040%num) _ E13039 H13040.
 have H11625 := alias choices phase te s (11625%num) (13039%num) _ E11625 H13039.
 have H10165 := connect choices phase te s (10165%num) (9675%num) _ E10165 T10165 H9675.
 have H11624 := select choices phase te s (11624%num) (10430%num) (10165%num) (12159%num) _ _ E11624 H10165 H12159.
 have H78009 := leaf choices phase te s (78021%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78026%num)) (@Eref VarOrder.T (76034%num))) E78009 T78009.
 have H79181 := leaf choices phase te s (79193%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79196%num)) (@Eref VarOrder.T (79195%num))) E79181 T79181.
 have H77894 := select choices phase te s (77906%num) (79194%num) (79193%num) (76571%num) _ _ E77894 H79181 H76559.
 have H77895 := select choices phase te s (77907%num) (77999%num) (78021%num) (77906%num) _ _ E77895 H78009 H77894.
 have H76656 := select choices phase te s (76668%num) (77895%num) (77907%num) (77906%num) _ _ E76656 H77895 H77894.
 split; first exact H9986. split; first exact H11625. split; last first.
 { change (wire te s (76668%num) (resolve (choose s (77895%num) (choose s (77999%num) (Some (Store.acc (78021%num) s)) (choose s (79194%num) (Some (Store.acc (79193%num) s)) None)) (choose s (79194%num) (Some (Store.acc (79193%num) s)) None)) (Store.acc (76571%num) s))).
   rewrite !distribute.
   exact H76656. }

 destruct H11624 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition scause_write (s : Store.t) : option bits :=
 let e31149 := choose s (31109%num) (Some (Store.acc (31179%num) s)) None in
 let e31148 := choose s (30706%num) e31149 None in
 let e31147 := choose s (30666%num) e31148 None in
 let e31141 := choose s (30588%num) e31147 None in
 let e31145 := choose s (28576%num) (Some (Store.acc (31146%num) s)) e31141 in
 let e31144 := choose s (28545%num) e31145 e31141 in
 let e31143 := choose s (28538%num) e31144 e31141 in
 let e31142 := choose s (28500%num) e31143 e31141 in
 let e31135 := choose s (28418%num) e31142 e31141 in
 let e31139 := choose s (26406%num) (Some (Store.acc (31140%num) s)) e31135 in
 let e31138 := choose s (26375%num) e31139 e31135 in
 let e31137 := choose s (26368%num) e31138 e31135 in
 let e31136 := choose s (26329%num) e31137 e31135 in
 let e31130 := choose s (26247%num) e31136 e31135 in
 let e31133 := choose s (24201%num) (Some (Store.acc (31134%num) s)) e31130 in
 let e31132 := choose s (24168%num) e31133 e31130 in
 let e31131 := choose s (24129%num) e31132 e31130 in
 let e31124 := choose s (24051%num) e31131 e31130 in
 let e31128 := choose s (22039%num) (Some (Store.acc (31129%num) s)) e31124 in
 let e31127 := choose s (22008%num) e31128 e31124 in
 let e31126 := choose s (22003%num) e31127 e31124 in
 let e31125 := choose s (21965%num) e31126 e31124 in
 let e31118 := choose s (21887%num) e31125 e31124 in
 let e31122 := choose s (19707%num) (Some (Store.acc (31123%num) s)) e31118 in
 let e31121 := choose s (19676%num) e31122 e31118 in
 let e31120 := choose s (19670%num) e31121 e31118 in
 let e31119 := choose s (19631%num) e31120 e31118 in
 let e31112 := choose s (19553%num) e31119 e31118 in
 let e31115 := choose s (19455%num) (Some (Store.acc (31117%num) s)) e31112 in
 let e31114 := choose s (19449%num) (Some (zext 32 (Store.acc (31116%num) s))) e31115 in
 let e31113 := choose s (19320%num) e31114 e31112 in
 let e31111 := choose s (19315%num) e31113 e31112 in
 let e31110 := choose s (11610%num) e31111 None in
 e31110.
Lemma scause_paths choices phase te s prior recent :
 equations choices phase te s scause_slice -> widths te scause_widths ->
 TE.vtyp (76575%num) te = Fuint 64 -> TE.vtyp (76576%num) te = Fuint 64 ->
 TE.vtyp (11073%num) te = Fuint 64 ->
 related prior recent s (76575%num) (76576%num) (11073%num) (79013%num) (79012%num) ->
 aligns prior s (79013%num) (79012%num) (scause_write s) ->
 Store.acc (9990%num) s = [::true] /\
 wire te s (11623%num) (zeros 64) /\
 wire te s (11622%num) (Store.acc (76576%num) s) /\
 wire te s (76667%num) (resolve (priority s (79013%num) (79012%num)) (Store.acc (76575%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76563 : wire te s (76575%num) (Store.acc (76575%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76564 : wire te s (76576%num) (resolve (pending prior (79013%num) (79012%num)) old) := conj Td Delay.
 have H11073 : wire te s (11073%num) old := conj Tr Ref.
 destruct T as [T9674 T].
 destruct T as [T9076 T].
 destruct T as [T7710 T].
 destruct T as [T8622 T].
 destruct T as [T76116 T].
 destruct T as [T10511 T].
 destruct T as [T12158 T].
 destruct T as [T31116 T].
 destruct T as [T31117 T].
 destruct T as [T31123 T].
 destruct T as [T31129 T].
 destruct T as [T31134 T].
 destruct T as [T31140 T].
 destruct T as [T31146 T].
 destruct T as [T31179 T].
 destruct T as [T11074 T].
 destruct T as [T10164 T].
 destruct T as [T77998 T].
 destruct T as [T79000 T].
 destruct E as [E76687 E].
 destruct E as [E76116 E].
 destruct E as [E8622 E].
 destruct E as [E7709 E].
 destruct E as [E7710 E].
 destruct E as [E9075 E].
 destruct E as [E9076 E].
 destruct E as [E9674 E].
 destruct E as [E31116 E].
 destruct E as [E31117 E].
 destruct E as [E31123 E].
 destruct E as [E31129 E].
 destruct E as [E31134 E].
 destruct E as [E31140 E].
 destruct E as [E31146 E].
 destruct E as [E31179 E].
 destruct E as [E11074 E].
 destruct E as [E21038 E].
 destruct E as [E31149 E].
 destruct E as [E31148 E].
 destruct E as [E31147 E].
 destruct E as [E31141 E].
 destruct E as [E31145 E].
 destruct E as [E31144 E].
 destruct E as [E31143 E].
 destruct E as [E31142 E].
 destruct E as [E31135 E].
 destruct E as [E31139 E].
 destruct E as [E31138 E].
 destruct E as [E31137 E].
 destruct E as [E31136 E].
 destruct E as [E31130 E].
 destruct E as [E31133 E].
 destruct E as [E31132 E].
 destruct E as [E31131 E].
 destruct E as [E31124 E].
 destruct E as [E31128 E].
 destruct E as [E31127 E].
 destruct E as [E31126 E].
 destruct E as [E31125 E].
 destruct E as [E31118 E].
 destruct E as [E31122 E].
 destruct E as [E31121 E].
 destruct E as [E31120 E].
 destruct E as [E31119 E].
 destruct E as [E31112 E].
 destruct E as [E31115 E].
 destruct E as [E31114 E].
 destruct E as [E31113 E].
 destruct E as [E31111 E].
 destruct E as [E31110 E].
 destruct E as [E13540 E].
 destruct E as [E12158 E].
 destruct E as [E10511 E].
 destruct E as [E9990 E].
 destruct E as [E13038 E].
 destruct E as [E13037 E].
 destruct E as [E11623 E].
 destruct E as [E10164 E].
 destruct E as [E11622 E].
 destruct E as [E77998 E].
 destruct E as [E79000 E].
 destruct E as [E77896 E].
 destruct E as [E77897 E].
 destruct E as [E76655 E].
 have H76687 := alias choices phase te s (76699%num) (76576%num) _ E76687 H76564.
 have H76116 := connect choices phase te s (76128%num) (76699%num) _ E76116 T76116 H76687.
 have H8622 := connect choices phase te s (8622%num) (76128%num) _ E8622 T8622 H76116.
 have H7709 := alias choices phase te s (7709%num) (8622%num) _ E7709 H8622.
 have H7710 := connect choices phase te s (7710%num) (7709%num) _ E7710 T7710 H7709.
 have H9075 := alias choices phase te s (9075%num) (7710%num) _ E9075 H7710.
 have H9076 := connect choices phase te s (9076%num) (9075%num) _ E9076 T9076 H9075.
 have H9674 := connect choices phase te s (9674%num) (9076%num) _ E9674 T9674 H9076.
 have H31117 := leaf choices phase te s (31117%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (31175%num))) E31117 T31117.
 have H31123 := leaf choices phase te s (31123%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31171%num)) (@Eref VarOrder.T (31170%num))) E31123 T31123.
 have H31129 := leaf choices phase te s (31129%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31166%num)) (@Eref VarOrder.T (31165%num))) E31129 T31129.
 have H31134 := leaf choices phase te s (31134%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31161%num)) (@Eref VarOrder.T (31160%num))) E31134 T31134.
 have H31140 := leaf choices phase te s (31140%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31156%num)) (@Eref VarOrder.T (31155%num))) E31140 T31140.
 have H31146 := leaf choices phase te s (31146%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31151%num)) (@Eref VarOrder.T (31150%num))) E31146 T31146.
 have H31179 := leaf choices phase te s (31179%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31181%num)) (@Eref VarOrder.T (31180%num))) E31179 T31179.
 have H11074 := connect choices phase te s (11074%num) (11073%num) _ E11074 T11074 H11073.
 have H21038 := alias choices phase te s (21038%num) (11074%num) _ E21038 H11074.
 pose e31149 := choose s (31109%num) (Some (Store.acc (31179%num) s)) None.
 have H31149 := branch choices phase te s (31149%num) (31109%num) (31179%num) (21038%num) (Some (Store.acc (31179%num) s)) None old E31149 H31179 H21038.
 pose e31148 := choose s (30706%num) e31149 None.
 have H31148 := branch choices phase te s (31148%num) (30706%num) (31149%num) (21038%num) e31149 None old E31148 H31149 H21038.
 pose e31147 := choose s (30666%num) e31148 None.
 have H31147 := branch choices phase te s (31147%num) (30666%num) (31148%num) (21038%num) e31148 None old E31147 H31148 H21038.
 pose e31141 := choose s (30588%num) e31147 None.
 have H31141 := branch choices phase te s (31141%num) (30588%num) (31147%num) (21038%num) e31147 None old E31141 H31147 H21038.
 pose e31145 := choose s (28576%num) (Some (Store.acc (31146%num) s)) e31141.
 have H31145 := branch choices phase te s (31145%num) (28576%num) (31146%num) (31141%num) (Some (Store.acc (31146%num) s)) e31141 old E31145 H31146 H31141.
 pose e31144 := choose s (28545%num) e31145 e31141.
 have H31144 := branch choices phase te s (31144%num) (28545%num) (31145%num) (31141%num) e31145 e31141 old E31144 H31145 H31141.
 pose e31143 := choose s (28538%num) e31144 e31141.
 have H31143 := branch choices phase te s (31143%num) (28538%num) (31144%num) (31141%num) e31144 e31141 old E31143 H31144 H31141.
 pose e31142 := choose s (28500%num) e31143 e31141.
 have H31142 := branch choices phase te s (31142%num) (28500%num) (31143%num) (31141%num) e31143 e31141 old E31142 H31143 H31141.
 pose e31135 := choose s (28418%num) e31142 e31141.
 have H31135 := branch choices phase te s (31135%num) (28418%num) (31142%num) (31141%num) e31142 e31141 old E31135 H31142 H31141.
 pose e31139 := choose s (26406%num) (Some (Store.acc (31140%num) s)) e31135.
 have H31139 := branch choices phase te s (31139%num) (26406%num) (31140%num) (31135%num) (Some (Store.acc (31140%num) s)) e31135 old E31139 H31140 H31135.
 pose e31138 := choose s (26375%num) e31139 e31135.
 have H31138 := branch choices phase te s (31138%num) (26375%num) (31139%num) (31135%num) e31139 e31135 old E31138 H31139 H31135.
 pose e31137 := choose s (26368%num) e31138 e31135.
 have H31137 := branch choices phase te s (31137%num) (26368%num) (31138%num) (31135%num) e31138 e31135 old E31137 H31138 H31135.
 pose e31136 := choose s (26329%num) e31137 e31135.
 have H31136 := branch choices phase te s (31136%num) (26329%num) (31137%num) (31135%num) e31137 e31135 old E31136 H31137 H31135.
 pose e31130 := choose s (26247%num) e31136 e31135.
 have H31130 := branch choices phase te s (31130%num) (26247%num) (31136%num) (31135%num) e31136 e31135 old E31130 H31136 H31135.
 pose e31133 := choose s (24201%num) (Some (Store.acc (31134%num) s)) e31130.
 have H31133 := branch choices phase te s (31133%num) (24201%num) (31134%num) (31130%num) (Some (Store.acc (31134%num) s)) e31130 old E31133 H31134 H31130.
 pose e31132 := choose s (24168%num) e31133 e31130.
 have H31132 := branch choices phase te s (31132%num) (24168%num) (31133%num) (31130%num) e31133 e31130 old E31132 H31133 H31130.
 pose e31131 := choose s (24129%num) e31132 e31130.
 have H31131 := branch choices phase te s (31131%num) (24129%num) (31132%num) (31130%num) e31132 e31130 old E31131 H31132 H31130.
 pose e31124 := choose s (24051%num) e31131 e31130.
 have H31124 := branch choices phase te s (31124%num) (24051%num) (31131%num) (31130%num) e31131 e31130 old E31124 H31131 H31130.
 pose e31128 := choose s (22039%num) (Some (Store.acc (31129%num) s)) e31124.
 have H31128 := branch choices phase te s (31128%num) (22039%num) (31129%num) (31124%num) (Some (Store.acc (31129%num) s)) e31124 old E31128 H31129 H31124.
 pose e31127 := choose s (22008%num) e31128 e31124.
 have H31127 := branch choices phase te s (31127%num) (22008%num) (31128%num) (31124%num) e31128 e31124 old E31127 H31128 H31124.
 pose e31126 := choose s (22003%num) e31127 e31124.
 have H31126 := branch choices phase te s (31126%num) (22003%num) (31127%num) (31124%num) e31127 e31124 old E31126 H31127 H31124.
 pose e31125 := choose s (21965%num) e31126 e31124.
 have H31125 := branch choices phase te s (31125%num) (21965%num) (31126%num) (31124%num) e31126 e31124 old E31125 H31126 H31124.
 pose e31118 := choose s (21887%num) e31125 e31124.
 have H31118 := branch choices phase te s (31118%num) (21887%num) (31125%num) (31124%num) e31125 e31124 old E31118 H31125 H31124.
 pose e31122 := choose s (19707%num) (Some (Store.acc (31123%num) s)) e31118.
 have H31122 := branch choices phase te s (31122%num) (19707%num) (31123%num) (31118%num) (Some (Store.acc (31123%num) s)) e31118 old E31122 H31123 H31118.
 pose e31121 := choose s (19676%num) e31122 e31118.
 have H31121 := branch choices phase te s (31121%num) (19676%num) (31122%num) (31118%num) e31122 e31118 old E31121 H31122 H31118.
 pose e31120 := choose s (19670%num) e31121 e31118.
 have H31120 := branch choices phase te s (31120%num) (19670%num) (31121%num) (31118%num) e31121 e31118 old E31120 H31121 H31118.
 pose e31119 := choose s (19631%num) e31120 e31118.
 have H31119 := branch choices phase te s (31119%num) (19631%num) (31120%num) (31118%num) e31120 e31118 old E31119 H31120 H31118.
 pose e31112 := choose s (19553%num) e31119 e31118.
 have H31112 := branch choices phase te s (31112%num) (19553%num) (31119%num) (31118%num) e31119 e31118 old E31112 H31119 H31118.
 pose e31115 := choose s (19455%num) (Some (Store.acc (31117%num) s)) e31112.
 have H31115 := branch choices phase te s (31115%num) (19455%num) (31117%num) (31112%num) (Some (Store.acc (31117%num) s)) e31112 old E31115 H31117 H31112.
 pose e31114 := choose s (19449%num) (Some (zext 32 (Store.acc (31116%num) s))) e31115.
 have H31114 := branch32 choices phase te s (31114%num) (19449%num) (31116%num) (31115%num) e31115 old E31114 T31116 H31115.
 pose e31113 := choose s (19320%num) e31114 e31112.
 have H31113 := branch choices phase te s (31113%num) (19320%num) (31114%num) (31112%num) e31114 e31112 old E31113 H31114 H31112.
 pose e31111 := choose s (19315%num) e31113 e31112.
 have H31111 := branch choices phase te s (31111%num) (19315%num) (31113%num) (31112%num) e31113 e31112 old E31111 H31113 H31112.
 pose e31110 := choose s (11610%num) e31111 None.
 have H31110 := branch choices phase te s (31110%num) (11610%num) (31111%num) (21038%num) e31111 None old E31110 H31111 H21038.
 change (wire te s (31110%num) (resolve (scause_write s) old)) in H31110.
 rewrite -Match in H31110.
 have H13540 := alias choices phase te s (13540%num) (31110%num) _ E13540 H31110.
 have H12158 := connect choices phase te s (12158%num) (13540%num) _ E12158 T12158 H13540.
 have H10511 := connect choices phase te s (10511%num) (12158%num) _ E10511 T10511 H12158.
 have H9990 := compare choices phase te s (9990%num) (9674%num) (10511%num) _ _ E9990 H9674 H10511 Logic.eq_refl.
 have H13038 : wire te s (13038%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13038%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13038 Logic.eq_refl.
 have H13037 := alias choices phase te s (13037%num) (13038%num) _ E13037 H13038.
 have H11623 := alias choices phase te s (11623%num) (13037%num) _ E11623 H13037.
 have H10164 := connect choices phase te s (10164%num) (9674%num) _ E10164 T10164 H9674.
 have H11622 := select choices phase te s (11622%num) (10430%num) (10164%num) (12158%num) _ _ E11622 H10164 H12158.
 have H77998 := leaf choices phase te s (78010%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78463%num)) (@Eref VarOrder.T (78462%num))) E77998 T77998.
 have H79000 := leaf choices phase te s (79012%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79015%num)) (@Eref VarOrder.T (79014%num))) E79000 T79000.
 have H77896 := select choices phase te s (77908%num) (79013%num) (79012%num) (76575%num) _ _ E77896 H79000 H76563.
 have H77897 := select choices phase te s (77909%num) (77999%num) (78010%num) (77908%num) _ _ E77897 H77998 H77896.
 have H76655 := select choices phase te s (76667%num) (77895%num) (77909%num) (77908%num) _ _ E76655 H77897 H77896.
 split; first exact H9990. split; first exact H11623. split; last first.
 { change (wire te s (76667%num) (resolve (choose s (77895%num) (choose s (77999%num) (Some (Store.acc (78010%num) s)) (choose s (79013%num) (Some (Store.acc (79012%num) s)) None)) (choose s (79013%num) (Some (Store.acc (79012%num) s)) None)) (Store.acc (76575%num) s))).
   rewrite !distribute.
   exact H76655. }

 destruct H11622 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition mcause_write (s : Store.t) : option bits :=
 let e41378 := choose s (41336%num) (Some (Store.acc (41406%num) s)) None in
 let e41377 := choose s (30706%num) e41378 None in
 let e41376 := choose s (30666%num) e41377 None in
 let e41370 := choose s (30588%num) e41376 None in
 let e41374 := choose s (29301%num) (Some (Store.acc (41375%num) s)) e41370 in
 let e41373 := choose s (28545%num) e41374 e41370 in
 let e41372 := choose s (28538%num) e41373 e41370 in
 let e41371 := choose s (28500%num) e41372 e41370 in
 let e41364 := choose s (28418%num) e41371 e41370 in
 let e41368 := choose s (27131%num) (Some (Store.acc (41369%num) s)) e41364 in
 let e41367 := choose s (26375%num) e41368 e41364 in
 let e41366 := choose s (26368%num) e41367 e41364 in
 let e41365 := choose s (26329%num) e41366 e41364 in
 let e41359 := choose s (26247%num) e41365 e41364 in
 let e41362 := choose s (24926%num) (Some (Store.acc (41363%num) s)) e41359 in
 let e41361 := choose s (24168%num) e41362 e41359 in
 let e41360 := choose s (24129%num) e41361 e41359 in
 let e41353 := choose s (24051%num) e41360 e41359 in
 let e41357 := choose s (22764%num) (Some (Store.acc (41358%num) s)) e41353 in
 let e41356 := choose s (22008%num) e41357 e41353 in
 let e41355 := choose s (22003%num) e41356 e41353 in
 let e41354 := choose s (21965%num) e41355 e41353 in
 let e41347 := choose s (21887%num) e41354 e41353 in
 let e41351 := choose s (20432%num) (Some (Store.acc (41352%num) s)) e41347 in
 let e41350 := choose s (19676%num) e41351 e41347 in
 let e41349 := choose s (19670%num) e41350 e41347 in
 let e41348 := choose s (19631%num) e41349 e41347 in
 let e41339 := choose s (19553%num) e41348 e41347 in
 let e41342 := choose s (19334%num) (Some (Store.acc (41344%num) s)) e41339 in
 let e41341 := choose s (19328%num) (Some (zext 32 (Store.acc (41343%num) s))) e41342 in
 let e41340 := choose s (19320%num) e41339 e41341 in
 let e41338 := choose s (19315%num) e41340 e41339 in
 let e41337 := choose s (11610%num) e41338 None in
 e41337.
Lemma mcause_paths choices phase te s prior recent :
 equations choices phase te s mcause_slice -> widths te mcause_widths ->
 TE.vtyp (76581%num) te = Fuint 64 -> TE.vtyp (76582%num) te = Fuint 64 ->
 TE.vtyp (11501%num) te = Fuint 64 ->
 related prior recent s (76581%num) (76582%num) (11501%num) (79187%num) (79186%num) ->
 aligns prior s (79187%num) (79186%num) (mcause_write s) ->
 Store.acc (10000%num) s = [::true] /\
 wire te s (12051%num) (zeros 64) /\
 wire te s (12050%num) (Store.acc (76582%num) s) /\
 wire te s (76690%num) (resolve (priority s (79187%num) (79186%num)) (Store.acc (76581%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76569 : wire te s (76581%num) (Store.acc (76581%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76570 : wire te s (76582%num) (resolve (pending prior (79187%num) (79186%num)) old) := conj Td Delay.
 have H11501 : wire te s (11501%num) old := conj Tr Ref.
 destruct T as [T9888 T].
 destruct T as [T9504 T].
 destruct T as [T8138 T].
 destruct T as [T8836 T].
 destruct T as [T76330 T].
 destruct T as [T10526 T].
 destruct T as [T12571 T].
 destruct T as [T41352 T].
 destruct T as [T41358 T].
 destruct T as [T41363 T].
 destruct T as [T41369 T].
 destruct T as [T41375 T].
 destruct T as [T41406 T].
 destruct T as [T11502 T].
 destruct T as [T41343 T].
 destruct T as [T41344 T].
 destruct T as [T10378 T].
 destruct T as [T79174 T].
 destruct T as [T77998 T].
 destruct E as [E76901 E].
 destruct E as [E76330 E].
 destruct E as [E8836 E].
 destruct E as [E8137 E].
 destruct E as [E8138 E].
 destruct E as [E9503 E].
 destruct E as [E9504 E].
 destruct E as [E9888 E].
 destruct E as [E41352 E].
 destruct E as [E41358 E].
 destruct E as [E41363 E].
 destruct E as [E41369 E].
 destruct E as [E41375 E].
 destruct E as [E41406 E].
 destruct E as [E11502 E].
 destruct E as [E21505 E].
 destruct E as [E41378 E].
 destruct E as [E41377 E].
 destruct E as [E41376 E].
 destruct E as [E41370 E].
 destruct E as [E41374 E].
 destruct E as [E41373 E].
 destruct E as [E41372 E].
 destruct E as [E41371 E].
 destruct E as [E41364 E].
 destruct E as [E41368 E].
 destruct E as [E41367 E].
 destruct E as [E41366 E].
 destruct E as [E41365 E].
 destruct E as [E41359 E].
 destruct E as [E41362 E].
 destruct E as [E41361 E].
 destruct E as [E41360 E].
 destruct E as [E41353 E].
 destruct E as [E41357 E].
 destruct E as [E41356 E].
 destruct E as [E41355 E].
 destruct E as [E41354 E].
 destruct E as [E41347 E].
 destruct E as [E41351 E].
 destruct E as [E41350 E].
 destruct E as [E41349 E].
 destruct E as [E41348 E].
 destruct E as [E41339 E].
 destruct E as [E41343 E].
 destruct E as [E41344 E].
 destruct E as [E41342 E].
 destruct E as [E41341 E].
 destruct E as [E41340 E].
 destruct E as [E41338 E].
 destruct E as [E41337 E].
 destruct E as [E13754 E].
 destruct E as [E12571 E].
 destruct E as [E10526 E].
 destruct E as [E10000 E].
 destruct E as [E13466 E].
 destruct E as [E13465 E].
 destruct E as [E12051 E].
 destruct E as [E10378 E].
 destruct E as [E12050 E].
 destruct E as [E79174 E].
 destruct E as [E77888 E].
 destruct E as [E77998 E].
 destruct E as [E77889 E].
 destruct E as [E76678 E].
 have H76901 := alias choices phase te s (76913%num) (76582%num) _ E76901 H76570.
 have H76330 := connect choices phase te s (76342%num) (76913%num) _ E76330 T76330 H76901.
 have H8836 := connect choices phase te s (8836%num) (76342%num) _ E8836 T8836 H76330.
 have H8137 := alias choices phase te s (8137%num) (8836%num) _ E8137 H8836.
 have H8138 := connect choices phase te s (8138%num) (8137%num) _ E8138 T8138 H8137.
 have H9503 := alias choices phase te s (9503%num) (8138%num) _ E9503 H8138.
 have H9504 := connect choices phase te s (9504%num) (9503%num) _ E9504 T9504 H9503.
 have H9888 := connect choices phase te s (9888%num) (9504%num) _ E9888 T9888 H9504.
 have H41352 := leaf choices phase te s (41352%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41400%num)) (@Eref VarOrder.T (41399%num))) E41352 T41352.
 have H41358 := leaf choices phase te s (41358%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41395%num)) (@Eref VarOrder.T (41394%num))) E41358 T41358.
 have H41363 := leaf choices phase te s (41363%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41390%num)) (@Eref VarOrder.T (41389%num))) E41363 T41363.
 have H41369 := leaf choices phase te s (41369%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41385%num)) (@Eref VarOrder.T (41384%num))) E41369 T41369.
 have H41375 := leaf choices phase te s (41375%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41380%num)) (@Eref VarOrder.T (41379%num))) E41375 T41375.
 have H41406 := leaf choices phase te s (41406%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41408%num)) (@Eref VarOrder.T (41407%num))) E41406 T41406.
 have H11502 := connect choices phase te s (11502%num) (11501%num) _ E11502 T11502 H11501.
 have H21505 := alias choices phase te s (21505%num) (11502%num) _ E21505 H11502.
 pose e41378 := choose s (41336%num) (Some (Store.acc (41406%num) s)) None.
 have H41378 := branch choices phase te s (41378%num) (41336%num) (41406%num) (21505%num) (Some (Store.acc (41406%num) s)) None old E41378 H41406 H21505.
 pose e41377 := choose s (30706%num) e41378 None.
 have H41377 := branch choices phase te s (41377%num) (30706%num) (41378%num) (21505%num) e41378 None old E41377 H41378 H21505.
 pose e41376 := choose s (30666%num) e41377 None.
 have H41376 := branch choices phase te s (41376%num) (30666%num) (41377%num) (21505%num) e41377 None old E41376 H41377 H21505.
 pose e41370 := choose s (30588%num) e41376 None.
 have H41370 := branch choices phase te s (41370%num) (30588%num) (41376%num) (21505%num) e41376 None old E41370 H41376 H21505.
 pose e41374 := choose s (29301%num) (Some (Store.acc (41375%num) s)) e41370.
 have H41374 := branch choices phase te s (41374%num) (29301%num) (41375%num) (41370%num) (Some (Store.acc (41375%num) s)) e41370 old E41374 H41375 H41370.
 pose e41373 := choose s (28545%num) e41374 e41370.
 have H41373 := branch choices phase te s (41373%num) (28545%num) (41374%num) (41370%num) e41374 e41370 old E41373 H41374 H41370.
 pose e41372 := choose s (28538%num) e41373 e41370.
 have H41372 := branch choices phase te s (41372%num) (28538%num) (41373%num) (41370%num) e41373 e41370 old E41372 H41373 H41370.
 pose e41371 := choose s (28500%num) e41372 e41370.
 have H41371 := branch choices phase te s (41371%num) (28500%num) (41372%num) (41370%num) e41372 e41370 old E41371 H41372 H41370.
 pose e41364 := choose s (28418%num) e41371 e41370.
 have H41364 := branch choices phase te s (41364%num) (28418%num) (41371%num) (41370%num) e41371 e41370 old E41364 H41371 H41370.
 pose e41368 := choose s (27131%num) (Some (Store.acc (41369%num) s)) e41364.
 have H41368 := branch choices phase te s (41368%num) (27131%num) (41369%num) (41364%num) (Some (Store.acc (41369%num) s)) e41364 old E41368 H41369 H41364.
 pose e41367 := choose s (26375%num) e41368 e41364.
 have H41367 := branch choices phase te s (41367%num) (26375%num) (41368%num) (41364%num) e41368 e41364 old E41367 H41368 H41364.
 pose e41366 := choose s (26368%num) e41367 e41364.
 have H41366 := branch choices phase te s (41366%num) (26368%num) (41367%num) (41364%num) e41367 e41364 old E41366 H41367 H41364.
 pose e41365 := choose s (26329%num) e41366 e41364.
 have H41365 := branch choices phase te s (41365%num) (26329%num) (41366%num) (41364%num) e41366 e41364 old E41365 H41366 H41364.
 pose e41359 := choose s (26247%num) e41365 e41364.
 have H41359 := branch choices phase te s (41359%num) (26247%num) (41365%num) (41364%num) e41365 e41364 old E41359 H41365 H41364.
 pose e41362 := choose s (24926%num) (Some (Store.acc (41363%num) s)) e41359.
 have H41362 := branch choices phase te s (41362%num) (24926%num) (41363%num) (41359%num) (Some (Store.acc (41363%num) s)) e41359 old E41362 H41363 H41359.
 pose e41361 := choose s (24168%num) e41362 e41359.
 have H41361 := branch choices phase te s (41361%num) (24168%num) (41362%num) (41359%num) e41362 e41359 old E41361 H41362 H41359.
 pose e41360 := choose s (24129%num) e41361 e41359.
 have H41360 := branch choices phase te s (41360%num) (24129%num) (41361%num) (41359%num) e41361 e41359 old E41360 H41361 H41359.
 pose e41353 := choose s (24051%num) e41360 e41359.
 have H41353 := branch choices phase te s (41353%num) (24051%num) (41360%num) (41359%num) e41360 e41359 old E41353 H41360 H41359.
 pose e41357 := choose s (22764%num) (Some (Store.acc (41358%num) s)) e41353.
 have H41357 := branch choices phase te s (41357%num) (22764%num) (41358%num) (41353%num) (Some (Store.acc (41358%num) s)) e41353 old E41357 H41358 H41353.
 pose e41356 := choose s (22008%num) e41357 e41353.
 have H41356 := branch choices phase te s (41356%num) (22008%num) (41357%num) (41353%num) e41357 e41353 old E41356 H41357 H41353.
 pose e41355 := choose s (22003%num) e41356 e41353.
 have H41355 := branch choices phase te s (41355%num) (22003%num) (41356%num) (41353%num) e41356 e41353 old E41355 H41356 H41353.
 pose e41354 := choose s (21965%num) e41355 e41353.
 have H41354 := branch choices phase te s (41354%num) (21965%num) (41355%num) (41353%num) e41355 e41353 old E41354 H41355 H41353.
 pose e41347 := choose s (21887%num) e41354 e41353.
 have H41347 := branch choices phase te s (41347%num) (21887%num) (41354%num) (41353%num) e41354 e41353 old E41347 H41354 H41353.
 pose e41351 := choose s (20432%num) (Some (Store.acc (41352%num) s)) e41347.
 have H41351 := branch choices phase te s (41351%num) (20432%num) (41352%num) (41347%num) (Some (Store.acc (41352%num) s)) e41347 old E41351 H41352 H41347.
 pose e41350 := choose s (19676%num) e41351 e41347.
 have H41350 := branch choices phase te s (41350%num) (19676%num) (41351%num) (41347%num) e41351 e41347 old E41350 H41351 H41347.
 pose e41349 := choose s (19670%num) e41350 e41347.
 have H41349 := branch choices phase te s (41349%num) (19670%num) (41350%num) (41347%num) e41350 e41347 old E41349 H41350 H41347.
 pose e41348 := choose s (19631%num) e41349 e41347.
 have H41348 := branch choices phase te s (41348%num) (19631%num) (41349%num) (41347%num) e41349 e41347 old E41348 H41349 H41347.
 pose e41339 := choose s (19553%num) e41348 e41347.
 have H41339 := branch choices phase te s (41339%num) (19553%num) (41348%num) (41347%num) e41348 e41347 old E41339 H41348 H41347.
 have H41344 := leaf choices phase te s (41344%num) (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (41345%num))) E41344 T41344.
 pose e41342 := choose s (19334%num) (Some (Store.acc (41344%num) s)) e41339.
 have H41342 := branch choices phase te s (41342%num) (19334%num) (41344%num) (41339%num) (Some (Store.acc (41344%num) s)) e41339 old E41342 H41344 H41339.
 pose e41341 := choose s (19328%num) (Some (zext 32 (Store.acc (41343%num) s))) e41342.
 have H41341 := branch32 choices phase te s (41341%num) (19328%num) (41343%num) (41342%num) e41342 old E41341 T41343 H41342.
 pose e41340 := choose s (19320%num) e41339 e41341.
 have H41340 := branch choices phase te s (41340%num) (19320%num) (41339%num) (41341%num) e41339 e41341 old E41340 H41339 H41341.
 pose e41338 := choose s (19315%num) e41340 e41339.
 have H41338 := branch choices phase te s (41338%num) (19315%num) (41340%num) (41339%num) e41340 e41339 old E41338 H41340 H41339.
 pose e41337 := choose s (11610%num) e41338 None.
 have H41337 := branch choices phase te s (41337%num) (11610%num) (41338%num) (21505%num) e41338 None old E41337 H41338 H21505.
 change (wire te s (41337%num) (resolve (mcause_write s) old)) in H41337.
 rewrite -Match in H41337.
 have H13754 := alias choices phase te s (13754%num) (41337%num) _ E13754 H41337.
 have H12571 := connect choices phase te s (12571%num) (13754%num) _ E12571 T12571 H13754.
 have H10526 := connect choices phase te s (10526%num) (12571%num) _ E10526 T10526 H12571.
 have H10000 := compare choices phase te s (10000%num) (9888%num) (10526%num) _ _ E10000 H9888 H10526 Logic.eq_refl.
 have H13466 : wire te s (13466%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13466%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13466 Logic.eq_refl.
 have H13465 := alias choices phase te s (13465%num) (13466%num) _ E13465 H13466.
 have H12051 := alias choices phase te s (12051%num) (13465%num) _ E12051 H13465.
 have H10378 := connect choices phase te s (10378%num) (9888%num) _ E10378 T10378 H9888.
 have H12050 := select choices phase te s (12050%num) (10430%num) (10378%num) (12571%num) _ _ E12050 H10378 H12571.
 have H79174 := leaf choices phase te s (79186%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79189%num)) (@Eref VarOrder.T (79188%num))) E79174 T79174.
 have H77888 := select choices phase te s (77900%num) (79187%num) (79186%num) (76581%num) _ _ E77888 H79174 H76569.
 have H77998 := leaf choices phase te s (78010%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (78463%num)) (@Eref VarOrder.T (78462%num))) E77998 T77998.
 have H77889 := select choices phase te s (77901%num) (77999%num) (77900%num) (78010%num) _ _ E77889 H77888 H77998.
 have H76678 := select choices phase te s (76690%num) (77895%num) (77901%num) (77900%num) _ _ E76678 H77889 H77888.
 split; first exact H10000. split; first exact H12051. split; last first.
 { change (wire te s (76690%num) (resolve (choose s (77895%num) (choose s (77999%num) (choose s (79187%num) (Some (Store.acc (79186%num) s)) None) (Some (Store.acc (78010%num) s))) (choose s (79187%num) (Some (Store.acc (79186%num) s)) None)) (Store.acc (76581%num) s))).
   rewrite !distribute.
   exact H76678. }

 destruct H12050 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition mcounteren_write (s : Store.t) : option bits :=
 let e31590 := choose s (31556%num) (Some (Store.acc (31618%num) s)) None in
 let e31589 := choose s (30706%num) e31590 None in
 let e31588 := choose s (30666%num) e31589 None in
 let e31582 := choose s (30588%num) e31588 None in
 let e31586 := choose s (28619%num) (Some (Store.acc (31587%num) s)) e31582 in
 let e31585 := choose s (28545%num) e31586 e31582 in
 let e31584 := choose s (28538%num) e31585 e31582 in
 let e31583 := choose s (28500%num) e31584 e31582 in
 let e31576 := choose s (28418%num) e31583 e31582 in
 let e31580 := choose s (26449%num) (Some (Store.acc (31581%num) s)) e31576 in
 let e31579 := choose s (26375%num) e31580 e31576 in
 let e31578 := choose s (26368%num) e31579 e31576 in
 let e31577 := choose s (26329%num) e31578 e31576 in
 let e31571 := choose s (26247%num) e31577 e31576 in
 let e31574 := choose s (24244%num) (Some (Store.acc (31575%num) s)) e31571 in
 let e31573 := choose s (24168%num) e31574 e31571 in
 let e31572 := choose s (24129%num) e31573 e31571 in
 let e31565 := choose s (24051%num) e31572 e31571 in
 let e31569 := choose s (22082%num) (Some (Store.acc (31570%num) s)) e31565 in
 let e31568 := choose s (22008%num) e31569 e31565 in
 let e31567 := choose s (22003%num) e31568 e31565 in
 let e31566 := choose s (21965%num) e31567 e31565 in
 let e31559 := choose s (21887%num) e31566 e31565 in
 let e31563 := choose s (19750%num) (Some (Store.acc (31564%num) s)) e31559 in
 let e31562 := choose s (19676%num) e31563 e31559 in
 let e31561 := choose s (19670%num) e31562 e31559 in
 let e31560 := choose s (19631%num) e31561 e31559 in
 let e31558 := choose s (19553%num) e31560 e31559 in
 let e31557 := choose s (11610%num) e31558 None in
 e31557.
Lemma mcounteren_paths choices phase te s prior recent :
 equations choices phase te s mcounteren_slice -> widths te mcounteren_widths ->
 TE.vtyp (76593%num) te = Fuint 64 -> TE.vtyp (76594%num) te = Fuint 64 ->
 TE.vtyp (11511%num) te = Fuint 64 ->
 related prior recent s (76593%num) (76594%num) (11511%num) (79180%num) (79179%num) ->
 aligns prior s (79180%num) (79179%num) (mcounteren_write s) ->
 Store.acc (10008%num) s = [::true] /\
 wire te s (12061%num) (zeros 64) /\
 wire te s (12060%num) (Store.acc (76594%num) s) /\
 wire te s (76691%num) (resolve (priority s (79180%num) (79179%num)) (Store.acc (76593%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76581 : wire te s (76593%num) (Store.acc (76593%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76582 : wire te s (76594%num) (resolve (pending prior (79180%num) (79179%num)) old) := conj Td Delay.
 have H11511 : wire te s (11511%num) old := conj Tr Ref.
 destruct T as [T9893 T].
 destruct T as [T9514 T].
 destruct T as [T8148 T].
 destruct T as [T8841 T].
 destruct T as [T76335 T].
 destruct T as [T10536 T].
 destruct T as [T12578 T].
 destruct T as [T31564 T].
 destruct T as [T31570 T].
 destruct T as [T31575 T].
 destruct T as [T31581 T].
 destruct T as [T31587 T].
 destruct T as [T31618 T].
 destruct T as [T11512 T].
 destruct T as [T10383 T].
 destruct T as [T79167 T].
 destruct E as [E76906 E].
 destruct E as [E76335 E].
 destruct E as [E8841 E].
 destruct E as [E8147 E].
 destruct E as [E8148 E].
 destruct E as [E9513 E].
 destruct E as [E9514 E].
 destruct E as [E9893 E].
 destruct E as [E31564 E].
 destruct E as [E31570 E].
 destruct E as [E31575 E].
 destruct E as [E31581 E].
 destruct E as [E31587 E].
 destruct E as [E31618 E].
 destruct E as [E11512 E].
 destruct E as [E21064 E].
 destruct E as [E31590 E].
 destruct E as [E31589 E].
 destruct E as [E31588 E].
 destruct E as [E31582 E].
 destruct E as [E31586 E].
 destruct E as [E31585 E].
 destruct E as [E31584 E].
 destruct E as [E31583 E].
 destruct E as [E31576 E].
 destruct E as [E31580 E].
 destruct E as [E31579 E].
 destruct E as [E31578 E].
 destruct E as [E31577 E].
 destruct E as [E31571 E].
 destruct E as [E31574 E].
 destruct E as [E31573 E].
 destruct E as [E31572 E].
 destruct E as [E31565 E].
 destruct E as [E31569 E].
 destruct E as [E31568 E].
 destruct E as [E31567 E].
 destruct E as [E31566 E].
 destruct E as [E31559 E].
 destruct E as [E31563 E].
 destruct E as [E31562 E].
 destruct E as [E31561 E].
 destruct E as [E31560 E].
 destruct E as [E31558 E].
 destruct E as [E31557 E].
 destruct E as [E13759 E].
 destruct E as [E12578 E].
 destruct E as [E10536 E].
 destruct E as [E10008 E].
 destruct E as [E13476 E].
 destruct E as [E13475 E].
 destruct E as [E12061 E].
 destruct E as [E10383 E].
 destruct E as [E12060 E].
 destruct E as [E79167 E].
 destruct E as [E76679 E].
 have H76906 := alias choices phase te s (76918%num) (76594%num) _ E76906 H76582.
 have H76335 := connect choices phase te s (76347%num) (76918%num) _ E76335 T76335 H76906.
 have H8841 := connect choices phase te s (8841%num) (76347%num) _ E8841 T8841 H76335.
 have H8147 := alias choices phase te s (8147%num) (8841%num) _ E8147 H8841.
 have H8148 := connect choices phase te s (8148%num) (8147%num) _ E8148 T8148 H8147.
 have H9513 := alias choices phase te s (9513%num) (8148%num) _ E9513 H8148.
 have H9514 := connect choices phase te s (9514%num) (9513%num) _ E9514 T9514 H9513.
 have H9893 := connect choices phase te s (9893%num) (9514%num) _ E9893 T9893 H9514.
 have H31564 := leaf choices phase te s (31564%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31612%num)) (@Eref VarOrder.T (31611%num))) E31564 T31564.
 have H31570 := leaf choices phase te s (31570%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31607%num)) (@Eref VarOrder.T (31606%num))) E31570 T31570.
 have H31575 := leaf choices phase te s (31575%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31602%num)) (@Eref VarOrder.T (31601%num))) E31575 T31575.
 have H31581 := leaf choices phase te s (31581%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31597%num)) (@Eref VarOrder.T (31596%num))) E31581 T31581.
 have H31587 := leaf choices phase te s (31587%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31592%num)) (@Eref VarOrder.T (31591%num))) E31587 T31587.
 have H31618 := leaf choices phase te s (31618%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (31620%num)) (@Eref VarOrder.T (31619%num))) E31618 T31618.
 have H11512 := connect choices phase te s (11512%num) (11511%num) _ E11512 T11512 H11511.
 have H21064 := alias choices phase te s (21064%num) (11512%num) _ E21064 H11512.
 pose e31590 := choose s (31556%num) (Some (Store.acc (31618%num) s)) None.
 have H31590 := branch choices phase te s (31590%num) (31556%num) (31618%num) (21064%num) (Some (Store.acc (31618%num) s)) None old E31590 H31618 H21064.
 pose e31589 := choose s (30706%num) e31590 None.
 have H31589 := branch choices phase te s (31589%num) (30706%num) (31590%num) (21064%num) e31590 None old E31589 H31590 H21064.
 pose e31588 := choose s (30666%num) e31589 None.
 have H31588 := branch choices phase te s (31588%num) (30666%num) (31589%num) (21064%num) e31589 None old E31588 H31589 H21064.
 pose e31582 := choose s (30588%num) e31588 None.
 have H31582 := branch choices phase te s (31582%num) (30588%num) (31588%num) (21064%num) e31588 None old E31582 H31588 H21064.
 pose e31586 := choose s (28619%num) (Some (Store.acc (31587%num) s)) e31582.
 have H31586 := branch choices phase te s (31586%num) (28619%num) (31587%num) (31582%num) (Some (Store.acc (31587%num) s)) e31582 old E31586 H31587 H31582.
 pose e31585 := choose s (28545%num) e31586 e31582.
 have H31585 := branch choices phase te s (31585%num) (28545%num) (31586%num) (31582%num) e31586 e31582 old E31585 H31586 H31582.
 pose e31584 := choose s (28538%num) e31585 e31582.
 have H31584 := branch choices phase te s (31584%num) (28538%num) (31585%num) (31582%num) e31585 e31582 old E31584 H31585 H31582.
 pose e31583 := choose s (28500%num) e31584 e31582.
 have H31583 := branch choices phase te s (31583%num) (28500%num) (31584%num) (31582%num) e31584 e31582 old E31583 H31584 H31582.
 pose e31576 := choose s (28418%num) e31583 e31582.
 have H31576 := branch choices phase te s (31576%num) (28418%num) (31583%num) (31582%num) e31583 e31582 old E31576 H31583 H31582.
 pose e31580 := choose s (26449%num) (Some (Store.acc (31581%num) s)) e31576.
 have H31580 := branch choices phase te s (31580%num) (26449%num) (31581%num) (31576%num) (Some (Store.acc (31581%num) s)) e31576 old E31580 H31581 H31576.
 pose e31579 := choose s (26375%num) e31580 e31576.
 have H31579 := branch choices phase te s (31579%num) (26375%num) (31580%num) (31576%num) e31580 e31576 old E31579 H31580 H31576.
 pose e31578 := choose s (26368%num) e31579 e31576.
 have H31578 := branch choices phase te s (31578%num) (26368%num) (31579%num) (31576%num) e31579 e31576 old E31578 H31579 H31576.
 pose e31577 := choose s (26329%num) e31578 e31576.
 have H31577 := branch choices phase te s (31577%num) (26329%num) (31578%num) (31576%num) e31578 e31576 old E31577 H31578 H31576.
 pose e31571 := choose s (26247%num) e31577 e31576.
 have H31571 := branch choices phase te s (31571%num) (26247%num) (31577%num) (31576%num) e31577 e31576 old E31571 H31577 H31576.
 pose e31574 := choose s (24244%num) (Some (Store.acc (31575%num) s)) e31571.
 have H31574 := branch choices phase te s (31574%num) (24244%num) (31575%num) (31571%num) (Some (Store.acc (31575%num) s)) e31571 old E31574 H31575 H31571.
 pose e31573 := choose s (24168%num) e31574 e31571.
 have H31573 := branch choices phase te s (31573%num) (24168%num) (31574%num) (31571%num) e31574 e31571 old E31573 H31574 H31571.
 pose e31572 := choose s (24129%num) e31573 e31571.
 have H31572 := branch choices phase te s (31572%num) (24129%num) (31573%num) (31571%num) e31573 e31571 old E31572 H31573 H31571.
 pose e31565 := choose s (24051%num) e31572 e31571.
 have H31565 := branch choices phase te s (31565%num) (24051%num) (31572%num) (31571%num) e31572 e31571 old E31565 H31572 H31571.
 pose e31569 := choose s (22082%num) (Some (Store.acc (31570%num) s)) e31565.
 have H31569 := branch choices phase te s (31569%num) (22082%num) (31570%num) (31565%num) (Some (Store.acc (31570%num) s)) e31565 old E31569 H31570 H31565.
 pose e31568 := choose s (22008%num) e31569 e31565.
 have H31568 := branch choices phase te s (31568%num) (22008%num) (31569%num) (31565%num) e31569 e31565 old E31568 H31569 H31565.
 pose e31567 := choose s (22003%num) e31568 e31565.
 have H31567 := branch choices phase te s (31567%num) (22003%num) (31568%num) (31565%num) e31568 e31565 old E31567 H31568 H31565.
 pose e31566 := choose s (21965%num) e31567 e31565.
 have H31566 := branch choices phase te s (31566%num) (21965%num) (31567%num) (31565%num) e31567 e31565 old E31566 H31567 H31565.
 pose e31559 := choose s (21887%num) e31566 e31565.
 have H31559 := branch choices phase te s (31559%num) (21887%num) (31566%num) (31565%num) e31566 e31565 old E31559 H31566 H31565.
 pose e31563 := choose s (19750%num) (Some (Store.acc (31564%num) s)) e31559.
 have H31563 := branch choices phase te s (31563%num) (19750%num) (31564%num) (31559%num) (Some (Store.acc (31564%num) s)) e31559 old E31563 H31564 H31559.
 pose e31562 := choose s (19676%num) e31563 e31559.
 have H31562 := branch choices phase te s (31562%num) (19676%num) (31563%num) (31559%num) e31563 e31559 old E31562 H31563 H31559.
 pose e31561 := choose s (19670%num) e31562 e31559.
 have H31561 := branch choices phase te s (31561%num) (19670%num) (31562%num) (31559%num) e31562 e31559 old E31561 H31562 H31559.
 pose e31560 := choose s (19631%num) e31561 e31559.
 have H31560 := branch choices phase te s (31560%num) (19631%num) (31561%num) (31559%num) e31561 e31559 old E31560 H31561 H31559.
 pose e31558 := choose s (19553%num) e31560 e31559.
 have H31558 := branch choices phase te s (31558%num) (19553%num) (31560%num) (31559%num) e31560 e31559 old E31558 H31560 H31559.
 pose e31557 := choose s (11610%num) e31558 None.
 have H31557 := branch choices phase te s (31557%num) (11610%num) (31558%num) (21064%num) e31558 None old E31557 H31558 H21064.
 change (wire te s (31557%num) (resolve (mcounteren_write s) old)) in H31557.
 rewrite -Match in H31557.
 have H13759 := alias choices phase te s (13759%num) (31557%num) _ E13759 H31557.
 have H12578 := connect choices phase te s (12578%num) (13759%num) _ E12578 T12578 H13759.
 have H10536 := connect choices phase te s (10536%num) (12578%num) _ E10536 T10536 H12578.
 have H10008 := compare choices phase te s (10008%num) (9893%num) (10536%num) _ _ E10008 H9893 H10536 Logic.eq_refl.
 have H13476 : wire te s (13476%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13476%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13476 Logic.eq_refl.
 have H13475 := alias choices phase te s (13475%num) (13476%num) _ E13475 H13476.
 have H12061 := alias choices phase te s (12061%num) (13475%num) _ E12061 H13475.
 have H10383 := connect choices phase te s (10383%num) (9893%num) _ E10383 T10383 H9893.
 have H12060 := select choices phase te s (12060%num) (10430%num) (10383%num) (12578%num) _ _ E12060 H10383 H12578.
 have H79167 := leaf choices phase te s (79179%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79182%num)) (@Eref VarOrder.T (79181%num))) E79167 T79167.
 have H76679 := select choices phase te s (76691%num) (79180%num) (79179%num) (76593%num) _ _ E76679 H79167 H76581.
 split; first exact H10008. split; first exact H12061. split; last first.
 { change (wire te s (76691%num) (resolve (choose s (77895%num) (choose s (79180%num) (Some (Store.acc (79179%num) s)) None) (choose s (79180%num) (Some (Store.acc (79179%num) s)) None)) (Store.acc (76593%num) s))).
   rewrite !distribute.
   unfold choose. case: (active s (77895%num)); exact H76679. }

 destruct H12060 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

End GroupWrites.

Module CSRPortTrapStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition sepc_zero (s : Store.t) :=
 Store.acc (76571%num) s = zeros 64 /\ Store.acc (76572%num) s = zeros 64 /\
 Store.acc (11075%num) s = zeros 64.

Theorem sepc_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => sepc_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 sepc_zero s' /\ sepc_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.sepc_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.sepc_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.sepc_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition scause_zero (s : Store.t) :=
 Store.acc (76575%num) s = zeros 64 /\ Store.acc (76576%num) s = zeros 64 /\
 Store.acc (11073%num) s = zeros 64.

Theorem scause_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => scause_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 scause_zero s' /\ scause_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.scause_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.scause_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.scause_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition mcause_zero (s : Store.t) :=
 Store.acc (76581%num) s = zeros 64 /\ Store.acc (76582%num) s = zeros 64 /\
 Store.acc (11501%num) s = zeros 64.

Theorem mcause_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mcause_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mcause_zero s' /\ mcause_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.mcause_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.mcause_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.mcause_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition mcounteren_zero (s : Store.t) :=
 Store.acc (76593%num) s = zeros 64 /\ Store.acc (76594%num) s = zeros 64 /\
 Store.acc (11511%num) s = zeros 64.

Theorem mcounteren_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mcounteren_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mcounteren_zero s' /\ mcounteren_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.mcounteren_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.mcounteren_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortTrapBindings.mcounteren_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortTrapStep.
Module CSRPortTrapHistory.
Definition ids s := CSRPortTrapStep.sepc_zero s /\ CSRPortTrapStep.scause_zero s /\ CSRPortTrapStep.mcause_zero s /\ CSRPortTrapStep.mcounteren_zero s.
Definition checks (s : Store.t) :=
 Store.acc (9986%num) s = [::true] /\ Store.acc (9990%num) s = [::true] /\
 Store.acc (10000%num) s = [::true] /\ Store.acc (10008%num) s = [::true].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortTrapStep.sepc_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortTrapStep.scause_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRPortTrapStep.mcause_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRPortTrapStep.mcounteren_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

End CSRPortTrapHistory.

Module CSRPortTrapSilentHistory.
Import CSRPortData.CSRPortData CSRPortSilent.CSRPortSilent CSRPortTrapLogic.CSRPortTrapLogic CSRPortTrapBindings GroupWrites.
(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76571%num) (76572%num) (11075%num) (79194%num) (79193%num) /\
 linked q p s (76575%num) (76576%num) (11073%num) (79013%num) (79012%num) /\
 linked q p s (76581%num) (76582%num) (11501%num) (79187%num) (79186%num) /\
 linked q p s (76593%num) (76594%num) (11511%num) (79180%num) (79179%num).
Definition matched q p s :=
 control q p s /\
 compatible q (76571%num) (79194%num) (79193%num) (sepc_write s) /\
 compatible q (76575%num) (79013%num) (79012%num) (scause_write s) /\
 compatible q (76581%num) (79187%num) (79186%num) (mcause_write s) /\
 compatible q (76593%num) (79180%num) (79179%num) (mcounteren_write s).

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
 CSRPortTrapHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 [A1 [A2 A3]]] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sepc_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sepc_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sepc_spec_binding Init.
 have B0 := move_link q p _ _ (76571%num) (76572%num) (11075%num) (79194%num) (79193%num) F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ scause_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ scause_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ scause_spec_binding Init.
 have B1 := move_link q p _ _ (76575%num) (76576%num) (11073%num) (79013%num) (79012%num) F10 F11 F12 A1.
 have F20 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mcause_dut_binding Init.
 have F21 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mcause_delay_binding Init.
 have F22 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mcause_spec_binding Init.
 have B2 := move_link q p _ _ (76581%num) (76582%num) (11501%num) (79187%num) (79186%num) F20 F21 F22 A2.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mcounteren_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mcounteren_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mcounteren_spec_binding Init.
 have B3 := move_link q p _ _ (76593%num) (76594%num) (11511%num) (79180%num) (79179%num) F30 F31 F32 A3.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Lemma base s : CSRPortTrapHistory.ids s -> relation None None s.
Proof.
 move=> [A [B [D E]]].
 split; first exact (start_link _ _ _ _ _ _ A).
 split; first exact (start_link _ _ _ _ _ _ B).
 split; [exact (start_link _ _ _ _ _ _ D)|exact (start_link _ _ _ _ _ _ E)].
Qed.
Lemma widths_cat te xs ys :
 CSRPortTrapWriteCones.widths te (xs ++ ys) -> CSRPortTrapWriteCones.widths te xs /\ CSRPortTrapWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortTrapWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortTrapHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortTrapHistory.checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] [Control [G0 [G1 [G2 G3]]]] Run.
 have [Types Ws] := widths_cat te CSRPortTrapWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortTrapWriteCones.sepc_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortTrapWriteCones.scause_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortTrapWriteCones.mcause_widths _ Last.

 destruct Types as [T76559 Types].
 destruct Types as [T76560 Types].
 destruct Types as [T76563 Types].
 destruct Types as [T76564 Types].
 destruct Types as [T76569 Types].
 destruct Types as [T76570 Types].
 destruct Types as [T76581 Types].
 destruct Types as [T76582 Types].
 destruct Types as [T11075 Types].
 destruct Types as [T11073 Types].
 destruct Types as [T11501 Types].
 destruct Types as [T11511 Types].
 have A0x := move_link q p start s (76571%num) (76572%num) (11075%num) (79194%num) (79193%num)
  (Frame (76571%num) ltac:(by left))
  (Frame (76572%num) ltac:(do 1 right; by left))
  (Frame (11075%num) ltac:(do 8 right; by left))
  A0.
 have [q0 [Rel0 Eff0]] := effective q p s (76571%num) (76572%num) (11075%num) (79194%num) (79193%num) _ A0x G0.
 have [Check0 [Z0 [Sync0 Gen0]]] := sepc_paths choices phase te s q0 p E0 W0
   T76559 T76560 T11075 Rel0 Eff0.
 have A1x := move_link q p start s (76575%num) (76576%num) (11073%num) (79013%num) (79012%num)
  (Frame (76575%num) ltac:(do 2 right; by left))
  (Frame (76576%num) ltac:(do 3 right; by left))
  (Frame (11073%num) ltac:(do 9 right; by left))
  A1.
 have [q1 [Rel1 Eff1]] := effective q p s (76575%num) (76576%num) (11073%num) (79013%num) (79012%num) _ A1x G1.
 have [Check1 [Z1 [Sync1 Gen1]]] := scause_paths choices phase te s q1 p E1 W1
   T76563 T76564 T11073 Rel1 Eff1.
 have A2x := move_link q p start s (76581%num) (76582%num) (11501%num) (79187%num) (79186%num)
  (Frame (76581%num) ltac:(do 4 right; by left))
  (Frame (76582%num) ltac:(do 5 right; by left))
  (Frame (11501%num) ltac:(do 10 right; by left))
  A2.
 have [q2 [Rel2 Eff2]] := effective q p s (76581%num) (76582%num) (11501%num) (79187%num) (79186%num) _ A2x G2.
 have [Check2 [Z2 [Sync2 Gen2]]] := mcause_paths choices phase te s q2 p E2 W2
   T76569 T76570 T11501 Rel2 Eff2.
 have A3x := move_link q p start s (76593%num) (76594%num) (11511%num) (79180%num) (79179%num)
  (Frame (76593%num) ltac:(do 6 right; by left))
  (Frame (76594%num) ltac:(do 7 right; by left))
  (Frame (11511%num) ltac:(do 11 right; by left))
  A3.
 have [q3 [Rel3 Eff3]] := effective q p s (76593%num) (76594%num) (11511%num) (79180%num) (79179%num) _ A3x G3.
 have [Check3 [Z3 [Sync3 Gen3]]] := mcounteren_paths choices phase te s q3 p E3 W3
   T76581 T76582 T11511 Rel3 Eff3.
 split; last exact (conj Check0 (conj Check1 (conj Check2 Check3))).
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A [B [D E]]].
   exact (conj (init_link _ _ _ _ _ _ _ A0x Reset A)
      (conj (init_link _ _ _ _ _ _ _ A1x Reset B)
      (conj (init_link _ _ _ _ _ _ _ A2x Reset D)
            (init_link _ _ _ _ _ _ _ A3x Reset E)))).
 -
   have B0 := step te q p s final (76571%num) (76572%num) (11075%num) (79194%num) (79193%num) (76668%num) (11625%num) (11624%num)
    Control A0x Z0 Sync0 Gen0
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sepc_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sepc_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sepc_spec_binding Drives Fits Logic.eq_refl).
   have B1 := step te q p s final (76575%num) (76576%num) (11073%num) (79013%num) (79012%num) (76667%num) (11623%num) (11622%num)
    Control A1x Z1 Sync1 Gen1
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ scause_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ scause_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ scause_spec_binding Drives Fits Logic.eq_refl).
   have B2 := step te q p s final (76581%num) (76582%num) (11501%num) (79187%num) (79186%num) (76690%num) (12051%num) (12050%num)
    Control A2x Z2 Sync2 Gen2
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mcause_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mcause_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mcause_spec_binding Drives Fits Logic.eq_refl).
   have B3 := step te q p s final (76593%num) (76594%num) (11511%num) (79180%num) (79179%num) (76691%num) (12061%num) (12060%num)
    Control A3x Z3 Sync3 Gen3
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mcounteren_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mcounteren_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mcounteren_spec_binding Drives Fits Logic.eq_refl).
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
 have View := CSRPortTrapWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortTrapHistory.initialize choices phase None _ _ _ _ _ I Init.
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
End CSRPortTrapSilentHistory.
