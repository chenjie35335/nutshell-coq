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
Module CSRPortStatusWriteCones.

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

Definition sstatus_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22058;
 lo_module_0_stmt_22586;
 lo_module_0_stmt_23232;
 lo_module_0_stmt_93621;
 lo_module_0_stmt_94248;
 lo_module_0_stmt_92770;
 lo_module_0_stmt_93091;
 lo_module_0_stmt_92434;
 lo_module_0_stmt_61704;
 lo_module_0_stmt_61844;
 lo_module_0_stmt_61984;
 lo_module_0_stmt_62124;
 lo_module_0_stmt_62264;
 lo_module_0_stmt_62404;
 lo_module_0_stmt_62544;
 lo_module_0_stmt_62684;
 lo_module_0_stmt_62824;
 lo_module_0_stmt_62964;
 lo_module_0_stmt_63104;
 lo_module_0_stmt_63245;
 lo_module_0_stmt_61544;
 lo_module_0_stmt_59661;
 lo_module_0_stmt_91066;
 lo_module_0_stmt_26245;
 lo_module_0_stmt_54373;
 lo_module_0_stmt_59483;
 lo_module_0_stmt_59490;
 lo_module_0_stmt_59752;
 lo_module_0_stmt_59759;
 lo_module_0_stmt_61545;
 lo_module_0_stmt_63246;
 lo_module_0_stmt_63247;
 lo_module_0_stmt_63248;
 lo_module_0_stmt_63249;
 lo_module_0_stmt_63250;
 lo_module_0_stmt_63251;
 lo_module_0_stmt_63252;
 lo_module_0_stmt_63253;
 lo_module_0_stmt_63254;
 lo_module_0_stmt_63255;
 lo_module_0_stmt_63256;
 lo_module_0_stmt_63257;
 lo_module_0_stmt_63258;
 lo_module_0_stmt_63259;
 lo_module_0_stmt_63260;
 lo_module_0_stmt_63261;
 lo_module_0_stmt_63262;
 lo_module_0_stmt_63263;
 lo_module_0_stmt_63264;
 lo_module_0_stmt_63265;
 lo_module_0_stmt_63266;
 lo_module_0_stmt_63267;
 lo_module_0_stmt_63268;
 lo_module_0_stmt_63269;
 lo_module_0_stmt_63270;
 lo_module_0_stmt_63271;
 lo_module_0_stmt_63272;
 lo_module_0_stmt_63273;
 lo_module_0_stmt_63274;
 lo_module_0_stmt_63275;
 lo_module_0_stmt_63276;
 lo_module_0_stmt_63277;
 lo_module_0_stmt_63278;
 lo_module_0_stmt_63279;
 lo_module_0_stmt_63280;
 lo_module_0_stmt_63281;
 lo_module_0_stmt_88566;
 lo_module_0_stmt_90517;
 lo_module_0_stmt_91999;
 lo_module_0_stmt_88807;
 lo_module_0_stmt_89444;
 lo_module_0_stmt_89445;
 lo_module_0_stmt_92123;
 lo_module_0_stmt_89164;
 lo_module_0_stmt_21487;
 lo_module_0_stmt_21337;
 lo_module_0_stmt_21213;
 lo_module_0_stmt_21085;
 lo_module_0_stmt_20168;
 lo_module_0_stmt_20089;
 lo_module_0_stmt_20090;
 lo_module_0_stmt_20169;
 lo_module_0_stmt_21089;
 lo_module_0_stmt_21215;
 lo_module_0_stmt_21339;
 lo_module_0_stmt_21495].
Definition sstatus_widths : seq (VarOrder.T * nat) := [::
 ((9899%num), 64);
 ((9526%num), 64);
 ((8160%num), 64);
 ((8847%num), 64);
 ((76353%num), 64);
 ((10499%num), 64);
 ((12584%num), 64);
 ((41712%num), 64);
 ((41719%num), 64);
 ((41720%num), 64);
 ((41727%num), 64);
 ((41728%num), 64);
 ((41734%num), 64);
 ((41735%num), 64);
 ((41742%num), 64);
 ((41743%num), 64);
 ((41750%num), 64);
 ((41751%num), 64);
 ((41757%num), 64);
 ((43401%num), 64);
 ((45130%num), 64);
 ((11524%num), 64);
 ((45356%num), 64);
 ((10389%num), 64);
 ((77894%num), 64);
 ((78032%num), 64);
 ((78133%num), 64);
 ((78235%num), 64);
 ((79104%num), 64);
 ((79160%num), 64)].
Definition mstatus_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22058;
 lo_module_0_stmt_22586;
 lo_module_0_stmt_23232;
 lo_module_0_stmt_93621;
 lo_module_0_stmt_94248;
 lo_module_0_stmt_92770;
 lo_module_0_stmt_93091;
 lo_module_0_stmt_92434;
 lo_module_0_stmt_61704;
 lo_module_0_stmt_61844;
 lo_module_0_stmt_61984;
 lo_module_0_stmt_62124;
 lo_module_0_stmt_62264;
 lo_module_0_stmt_62404;
 lo_module_0_stmt_62544;
 lo_module_0_stmt_62684;
 lo_module_0_stmt_62824;
 lo_module_0_stmt_62964;
 lo_module_0_stmt_63104;
 lo_module_0_stmt_63245;
 lo_module_0_stmt_61544;
 lo_module_0_stmt_59661;
 lo_module_0_stmt_91066;
 lo_module_0_stmt_26245;
 lo_module_0_stmt_54373;
 lo_module_0_stmt_59483;
 lo_module_0_stmt_59490;
 lo_module_0_stmt_59752;
 lo_module_0_stmt_59759;
 lo_module_0_stmt_61545;
 lo_module_0_stmt_63246;
 lo_module_0_stmt_63247;
 lo_module_0_stmt_63248;
 lo_module_0_stmt_63249;
 lo_module_0_stmt_63250;
 lo_module_0_stmt_63251;
 lo_module_0_stmt_63252;
 lo_module_0_stmt_63253;
 lo_module_0_stmt_63254;
 lo_module_0_stmt_63255;
 lo_module_0_stmt_63256;
 lo_module_0_stmt_63257;
 lo_module_0_stmt_63258;
 lo_module_0_stmt_63259;
 lo_module_0_stmt_63260;
 lo_module_0_stmt_63261;
 lo_module_0_stmt_63262;
 lo_module_0_stmt_63263;
 lo_module_0_stmt_63264;
 lo_module_0_stmt_63265;
 lo_module_0_stmt_63266;
 lo_module_0_stmt_63267;
 lo_module_0_stmt_63268;
 lo_module_0_stmt_63269;
 lo_module_0_stmt_63270;
 lo_module_0_stmt_63271;
 lo_module_0_stmt_63272;
 lo_module_0_stmt_63273;
 lo_module_0_stmt_63274;
 lo_module_0_stmt_63275;
 lo_module_0_stmt_63276;
 lo_module_0_stmt_63277;
 lo_module_0_stmt_63278;
 lo_module_0_stmt_63279;
 lo_module_0_stmt_63280;
 lo_module_0_stmt_63281;
 lo_module_0_stmt_88566;
 lo_module_0_stmt_90517;
 lo_module_0_stmt_91935;
 lo_module_0_stmt_88807;
 lo_module_0_stmt_89444;
 lo_module_0_stmt_89445;
 lo_module_0_stmt_92123;
 lo_module_0_stmt_89164;
 lo_module_0_stmt_21487;
 lo_module_0_stmt_21337;
 lo_module_0_stmt_21213;
 lo_module_0_stmt_21085;
 lo_module_0_stmt_20168;
 lo_module_0_stmt_20089;
 lo_module_0_stmt_20090;
 lo_module_0_stmt_20169;
 lo_module_0_stmt_21089;
 lo_module_0_stmt_21215;
 lo_module_0_stmt_21339;
 lo_module_0_stmt_21495].
Definition mstatus_widths : seq (VarOrder.T * nat) := [::
 ((9899%num), 64);
 ((9526%num), 64);
 ((8160%num), 64);
 ((8847%num), 64);
 ((76353%num), 64);
 ((10499%num), 64);
 ((12584%num), 64);
 ((41712%num), 64);
 ((41719%num), 64);
 ((41720%num), 64);
 ((41727%num), 64);
 ((41728%num), 64);
 ((41734%num), 64);
 ((41735%num), 64);
 ((41742%num), 64);
 ((41743%num), 64);
 ((41750%num), 64);
 ((41751%num), 64);
 ((41757%num), 64);
 ((43401%num), 64);
 ((45130%num), 64);
 ((11524%num), 64);
 ((45356%num), 64);
 ((10389%num), 64);
 ((77894%num), 64);
 ((78032%num), 64);
 ((78133%num), 64);
 ((78235%num), 64);
 ((79104%num), 64);
 ((79160%num), 64)].
End CSRPortStatusWriteCones.

Module CSRPortStatusWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (8160%num); (8847%num); (9526%num); (9899%num); (10389%num); (10499%num); (11523%num); (11524%num);
 (11536%num); (12584%num); (76353%num); (76599%num); (76600%num); (76658%num)].
Definition regs : seq VarOrder.T := [::
 (76599%num); (76600%num); (76599%num); (76600%num); (11523%num); (11523%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_61549; lo_module_0_stmt_61550; lo_module_0_stmt_61551; lo_module_0_stmt_61552; lo_module_0_stmt_61553; lo_module_0_stmt_61554; lo_module_0_stmt_61555; lo_module_0_stmt_61556;
 lo_module_0_stmt_61557; lo_module_0_stmt_61558; lo_module_0_stmt_61559; lo_module_0_stmt_61560; lo_module_0_stmt_61561; lo_module_0_stmt_61562; lo_module_0_stmt_61563; lo_module_0_stmt_61564;
 lo_module_0_stmt_61565; lo_module_0_stmt_61566; lo_module_0_stmt_61567; lo_module_0_stmt_61568; lo_module_0_stmt_61569; lo_module_0_stmt_61570; lo_module_0_stmt_61571; lo_module_0_stmt_61572;
 lo_module_0_stmt_61573; lo_module_0_stmt_61574; lo_module_0_stmt_61575; lo_module_0_stmt_61576; lo_module_0_stmt_61577; lo_module_0_stmt_61578; lo_module_0_stmt_61579; lo_module_0_stmt_61580;
 lo_module_0_stmt_61581; lo_module_0_stmt_61582; lo_module_0_stmt_61583; lo_module_0_stmt_61584; lo_module_0_stmt_61585; lo_module_0_stmt_61586; lo_module_0_stmt_61587; lo_module_0_stmt_61588;
 lo_module_0_stmt_61589; lo_module_0_stmt_61590; lo_module_0_stmt_61591; lo_module_0_stmt_61592; lo_module_0_stmt_61593; lo_module_0_stmt_61594; lo_module_0_stmt_61595; lo_module_0_stmt_61596;
 lo_module_0_stmt_61597; lo_module_0_stmt_61598; lo_module_0_stmt_61599; lo_module_0_stmt_61600; lo_module_0_stmt_61601; lo_module_0_stmt_61602; lo_module_0_stmt_61603; lo_module_0_stmt_61604;
 lo_module_0_stmt_61605; lo_module_0_stmt_61606; lo_module_0_stmt_61607; lo_module_0_stmt_61608; lo_module_0_stmt_61609; lo_module_0_stmt_61610; lo_module_0_stmt_61611; lo_module_0_stmt_61612;
 lo_module_0_stmt_61613; lo_module_0_stmt_61614; lo_module_0_stmt_61615; lo_module_0_stmt_61616; lo_module_0_stmt_61617; lo_module_0_stmt_61618; lo_module_0_stmt_61619; lo_module_0_stmt_61620;
 lo_module_0_stmt_61621; lo_module_0_stmt_61622; lo_module_0_stmt_61623; lo_module_0_stmt_61624; lo_module_0_stmt_61625; lo_module_0_stmt_61626; lo_module_0_stmt_61627; lo_module_0_stmt_61628;
 lo_module_0_stmt_61629; lo_module_0_stmt_61630; lo_module_0_stmt_61631; lo_module_0_stmt_61632; lo_module_0_stmt_61633; lo_module_0_stmt_61634; lo_module_0_stmt_61635; lo_module_0_stmt_26155;
 lo_module_0_stmt_61636; lo_module_0_stmt_61637; lo_module_0_stmt_61638; lo_module_0_stmt_61639; lo_module_0_stmt_61640; lo_module_0_stmt_61641; lo_module_0_stmt_61642; lo_module_0_stmt_61643;
 lo_module_0_stmt_61649; lo_module_0_stmt_61650; lo_module_0_stmt_61651; lo_module_0_stmt_61652; lo_module_0_stmt_61653; lo_module_0_stmt_61654; lo_module_0_stmt_61656; lo_module_0_stmt_61657;
 lo_module_0_stmt_61658; lo_module_0_stmt_61659; lo_module_0_stmt_61660; lo_module_0_stmt_61661; lo_module_0_stmt_61662; lo_module_0_stmt_61663; lo_module_0_stmt_61664; lo_module_0_stmt_61665;
 lo_module_0_stmt_61666; lo_module_0_stmt_61667; lo_module_0_stmt_61668; lo_module_0_stmt_61669; lo_module_0_stmt_61670; lo_module_0_stmt_61671; lo_module_0_stmt_61672; lo_module_0_stmt_61673;
 lo_module_0_stmt_61674; lo_module_0_stmt_61675; lo_module_0_stmt_61676; lo_module_0_stmt_61677; lo_module_0_stmt_61678; lo_module_0_stmt_61679; lo_module_0_stmt_61680; lo_module_0_stmt_61681;
 lo_module_0_stmt_61682; lo_module_0_stmt_61683; lo_module_0_stmt_61684; lo_module_0_stmt_61685; lo_module_0_stmt_61686; lo_module_0_stmt_61687; lo_module_0_stmt_61688; lo_module_0_stmt_61689;
 lo_module_0_stmt_61690; lo_module_0_stmt_61691; lo_module_0_stmt_61692; lo_module_0_stmt_61693; lo_module_0_stmt_61694; lo_module_0_stmt_61695; lo_module_0_stmt_61696; lo_module_0_stmt_61697;
 lo_module_0_stmt_61698; lo_module_0_stmt_61699; lo_module_0_stmt_61700; lo_module_0_stmt_61701; lo_module_0_stmt_61702; lo_module_0_stmt_61703; lo_module_0_stmt_61704; lo_module_0_stmt_61711;
 lo_module_0_stmt_61712; lo_module_0_stmt_61713; lo_module_0_stmt_61714; lo_module_0_stmt_61843; lo_module_0_stmt_61844; lo_module_0_stmt_61851; lo_module_0_stmt_61852; lo_module_0_stmt_61853;
 lo_module_0_stmt_61854; lo_module_0_stmt_61983; lo_module_0_stmt_61984; lo_module_0_stmt_61991; lo_module_0_stmt_61992; lo_module_0_stmt_61993; lo_module_0_stmt_61994; lo_module_0_stmt_62123;
 lo_module_0_stmt_62124; lo_module_0_stmt_62131; lo_module_0_stmt_62132; lo_module_0_stmt_62133; lo_module_0_stmt_62134; lo_module_0_stmt_62263; lo_module_0_stmt_62264; lo_module_0_stmt_62271;
 lo_module_0_stmt_62272; lo_module_0_stmt_62273; lo_module_0_stmt_62274; lo_module_0_stmt_62403; lo_module_0_stmt_62404; lo_module_0_stmt_62411; lo_module_0_stmt_62412; lo_module_0_stmt_62413;
 lo_module_0_stmt_62414; lo_module_0_stmt_62543; lo_module_0_stmt_62544; lo_module_0_stmt_62551; lo_module_0_stmt_62552; lo_module_0_stmt_62553; lo_module_0_stmt_62554; lo_module_0_stmt_62683;
 lo_module_0_stmt_62684; lo_module_0_stmt_62691; lo_module_0_stmt_62692; lo_module_0_stmt_62693; lo_module_0_stmt_62694; lo_module_0_stmt_62823; lo_module_0_stmt_62824; lo_module_0_stmt_62831;
 lo_module_0_stmt_62832; lo_module_0_stmt_62833; lo_module_0_stmt_62834; lo_module_0_stmt_62963; lo_module_0_stmt_62964; lo_module_0_stmt_62971; lo_module_0_stmt_62972; lo_module_0_stmt_62973;
 lo_module_0_stmt_62974; lo_module_0_stmt_63103; lo_module_0_stmt_63104; lo_module_0_stmt_63112; lo_module_0_stmt_63113; lo_module_0_stmt_63114; lo_module_0_stmt_63115; lo_module_0_stmt_63244;
 lo_module_0_stmt_63245; lo_module_0_stmt_61422; lo_module_0_stmt_61444; lo_module_0_stmt_61445; lo_module_0_stmt_61446; lo_module_0_stmt_61543; lo_module_0_stmt_61544; lo_module_0_stmt_59563;
 lo_module_0_stmt_59650; lo_module_0_stmt_59651; lo_module_0_stmt_59562; lo_module_0_stmt_59652; lo_module_0_stmt_59653; lo_module_0_stmt_59654; lo_module_0_stmt_59561; lo_module_0_stmt_59655;
 lo_module_0_stmt_59656; lo_module_0_stmt_59657; lo_module_0_stmt_59560; lo_module_0_stmt_59645; lo_module_0_stmt_59646; lo_module_0_stmt_59559; lo_module_0_stmt_59647; lo_module_0_stmt_59648;
 lo_module_0_stmt_59649; lo_module_0_stmt_59658; lo_module_0_stmt_59558; lo_module_0_stmt_59639; lo_module_0_stmt_59640; lo_module_0_stmt_59557; lo_module_0_stmt_59641; lo_module_0_stmt_59642;
 lo_module_0_stmt_59643; lo_module_0_stmt_59556; lo_module_0_stmt_59634; lo_module_0_stmt_59635; lo_module_0_stmt_59555; lo_module_0_stmt_59636; lo_module_0_stmt_59637; lo_module_0_stmt_59638;
 lo_module_0_stmt_59644; lo_module_0_stmt_59659; lo_module_0_stmt_59554; lo_module_0_stmt_59627; lo_module_0_stmt_59628; lo_module_0_stmt_59553; lo_module_0_stmt_59629; lo_module_0_stmt_59630;
 lo_module_0_stmt_59631; lo_module_0_stmt_59552; lo_module_0_stmt_59622; lo_module_0_stmt_59623; lo_module_0_stmt_59551; lo_module_0_stmt_59624; lo_module_0_stmt_59625; lo_module_0_stmt_59626;
 lo_module_0_stmt_59632; lo_module_0_stmt_59550; lo_module_0_stmt_59616; lo_module_0_stmt_59617; lo_module_0_stmt_59549; lo_module_0_stmt_59618; lo_module_0_stmt_59619; lo_module_0_stmt_59620;
 lo_module_0_stmt_59548; lo_module_0_stmt_59611; lo_module_0_stmt_59612; lo_module_0_stmt_59547; lo_module_0_stmt_59613; lo_module_0_stmt_59614; lo_module_0_stmt_59615; lo_module_0_stmt_59621;
 lo_module_0_stmt_59633; lo_module_0_stmt_59660; lo_module_0_stmt_59546; lo_module_0_stmt_59603; lo_module_0_stmt_59604; lo_module_0_stmt_59545; lo_module_0_stmt_59605; lo_module_0_stmt_59606;
 lo_module_0_stmt_59607; lo_module_0_stmt_59544; lo_module_0_stmt_59598; lo_module_0_stmt_59599; lo_module_0_stmt_59543; lo_module_0_stmt_59600; lo_module_0_stmt_59601; lo_module_0_stmt_59602;
 lo_module_0_stmt_59608; lo_module_0_stmt_59542; lo_module_0_stmt_59593; lo_module_0_stmt_59594; lo_module_0_stmt_59564; lo_module_0_stmt_59595; lo_module_0_stmt_59596; lo_module_0_stmt_59540;
 lo_module_0_stmt_59588; lo_module_0_stmt_59589; lo_module_0_stmt_59539; lo_module_0_stmt_59590; lo_module_0_stmt_59591; lo_module_0_stmt_59592; lo_module_0_stmt_59597; lo_module_0_stmt_59609;
 lo_module_0_stmt_59582; lo_module_0_stmt_59537; lo_module_0_stmt_59583; lo_module_0_stmt_59584; lo_module_0_stmt_59585; lo_module_0_stmt_59536; lo_module_0_stmt_59577; lo_module_0_stmt_59578;
 lo_module_0_stmt_59535; lo_module_0_stmt_59579; lo_module_0_stmt_59580; lo_module_0_stmt_59581; lo_module_0_stmt_59586; lo_module_0_stmt_59504; lo_module_0_stmt_59570; lo_module_0_stmt_59571;
 lo_module_0_stmt_59572; lo_module_0_stmt_59533; lo_module_0_stmt_59573; lo_module_0_stmt_59574; lo_module_0_stmt_59575; lo_module_0_stmt_59532; lo_module_0_stmt_59565; lo_module_0_stmt_59566;
 lo_module_0_stmt_59531; lo_module_0_stmt_59567; lo_module_0_stmt_59568; lo_module_0_stmt_59569; lo_module_0_stmt_59576; lo_module_0_stmt_59587; lo_module_0_stmt_59610; lo_module_0_stmt_59661;
 lo_module_0_stmt_54265; lo_module_0_stmt_54362; lo_module_0_stmt_54363; lo_module_0_stmt_54264; lo_module_0_stmt_54364; lo_module_0_stmt_54365; lo_module_0_stmt_54366; lo_module_0_stmt_54263;
 lo_module_0_stmt_54367; lo_module_0_stmt_54368; lo_module_0_stmt_54369; lo_module_0_stmt_54262; lo_module_0_stmt_54357; lo_module_0_stmt_54358; lo_module_0_stmt_54261; lo_module_0_stmt_54359;
 lo_module_0_stmt_54360; lo_module_0_stmt_54361; lo_module_0_stmt_54370; lo_module_0_stmt_54260; lo_module_0_stmt_54351; lo_module_0_stmt_54352; lo_module_0_stmt_54259; lo_module_0_stmt_54353;
 lo_module_0_stmt_54354; lo_module_0_stmt_54355; lo_module_0_stmt_54258; lo_module_0_stmt_54346; lo_module_0_stmt_54347; lo_module_0_stmt_54257; lo_module_0_stmt_54348; lo_module_0_stmt_54349;
 lo_module_0_stmt_54350; lo_module_0_stmt_54356; lo_module_0_stmt_54371; lo_module_0_stmt_54256; lo_module_0_stmt_54339; lo_module_0_stmt_54340; lo_module_0_stmt_54255; lo_module_0_stmt_54341;
 lo_module_0_stmt_54342; lo_module_0_stmt_54343; lo_module_0_stmt_54254; lo_module_0_stmt_54334; lo_module_0_stmt_54335; lo_module_0_stmt_54253; lo_module_0_stmt_54336; lo_module_0_stmt_54337;
 lo_module_0_stmt_54338; lo_module_0_stmt_54344; lo_module_0_stmt_54252; lo_module_0_stmt_54328; lo_module_0_stmt_54329; lo_module_0_stmt_54251; lo_module_0_stmt_54330; lo_module_0_stmt_54331;
 lo_module_0_stmt_54332; lo_module_0_stmt_54250; lo_module_0_stmt_54323; lo_module_0_stmt_54324; lo_module_0_stmt_54249; lo_module_0_stmt_54325; lo_module_0_stmt_54326; lo_module_0_stmt_54327;
 lo_module_0_stmt_54333; lo_module_0_stmt_54345; lo_module_0_stmt_54372; lo_module_0_stmt_54248; lo_module_0_stmt_54315; lo_module_0_stmt_54316; lo_module_0_stmt_54247; lo_module_0_stmt_54317;
 lo_module_0_stmt_54318; lo_module_0_stmt_54319; lo_module_0_stmt_54246; lo_module_0_stmt_54309; lo_module_0_stmt_54310; lo_module_0_stmt_54311; lo_module_0_stmt_54245; lo_module_0_stmt_54312;
 lo_module_0_stmt_54313; lo_module_0_stmt_54314; lo_module_0_stmt_54320; lo_module_0_stmt_54244; lo_module_0_stmt_54303; lo_module_0_stmt_54304; lo_module_0_stmt_54243; lo_module_0_stmt_54305;
 lo_module_0_stmt_54306; lo_module_0_stmt_54307; lo_module_0_stmt_54242; lo_module_0_stmt_54297; lo_module_0_stmt_54298; lo_module_0_stmt_54241; lo_module_0_stmt_54299; lo_module_0_stmt_54269;
 lo_module_0_stmt_54300; lo_module_0_stmt_54301; lo_module_0_stmt_54302; lo_module_0_stmt_54308; lo_module_0_stmt_54321; lo_module_0_stmt_54240; lo_module_0_stmt_54290; lo_module_0_stmt_54291;
 lo_module_0_stmt_54239; lo_module_0_stmt_54292; lo_module_0_stmt_54293; lo_module_0_stmt_54294; lo_module_0_stmt_54238; lo_module_0_stmt_54284; lo_module_0_stmt_54285; lo_module_0_stmt_54286;
 lo_module_0_stmt_54237; lo_module_0_stmt_54287; lo_module_0_stmt_54288; lo_module_0_stmt_54289; lo_module_0_stmt_54295; lo_module_0_stmt_54236; lo_module_0_stmt_54278; lo_module_0_stmt_54279;
 lo_module_0_stmt_54235; lo_module_0_stmt_54280; lo_module_0_stmt_54281; lo_module_0_stmt_54282; lo_module_0_stmt_54234; lo_module_0_stmt_54270; lo_module_0_stmt_54205; lo_module_0_stmt_54271;
 lo_module_0_stmt_54272; lo_module_0_stmt_54273; lo_module_0_stmt_54274; lo_module_0_stmt_54233; lo_module_0_stmt_54275; lo_module_0_stmt_54276; lo_module_0_stmt_54277; lo_module_0_stmt_54283;
 lo_module_0_stmt_54296; lo_module_0_stmt_54322; lo_module_0_stmt_54373; lo_module_0_stmt_21389; lo_module_0_stmt_21477; lo_module_0_stmt_21478; lo_module_0_stmt_21388; lo_module_0_stmt_21479;
 lo_module_0_stmt_21480; lo_module_0_stmt_21481; lo_module_0_stmt_21387; lo_module_0_stmt_21482; lo_module_0_stmt_21483; lo_module_0_stmt_21484; lo_module_0_stmt_21386; lo_module_0_stmt_21469;
 lo_module_0_stmt_21470; lo_module_0_stmt_21385; lo_module_0_stmt_21471; lo_module_0_stmt_21472; lo_module_0_stmt_21473; lo_module_0_stmt_21384; lo_module_0_stmt_21474; lo_module_0_stmt_21475;
 lo_module_0_stmt_21476; lo_module_0_stmt_21485; lo_module_0_stmt_21383; lo_module_0_stmt_21460; lo_module_0_stmt_21461; lo_module_0_stmt_21382; lo_module_0_stmt_21462; lo_module_0_stmt_21463;
 lo_module_0_stmt_21464; lo_module_0_stmt_21381; lo_module_0_stmt_21465; lo_module_0_stmt_21466; lo_module_0_stmt_21467; lo_module_0_stmt_21380; lo_module_0_stmt_21452; lo_module_0_stmt_21453;
 lo_module_0_stmt_21379; lo_module_0_stmt_21454; lo_module_0_stmt_21455; lo_module_0_stmt_21456; lo_module_0_stmt_21378; lo_module_0_stmt_21457; lo_module_0_stmt_21458; lo_module_0_stmt_21459;
 lo_module_0_stmt_21468; lo_module_0_stmt_21486; lo_module_0_stmt_21377; lo_module_0_stmt_21443; lo_module_0_stmt_21444; lo_module_0_stmt_21376; lo_module_0_stmt_21414; lo_module_0_stmt_21415;
 lo_module_0_stmt_21445; lo_module_0_stmt_21446; lo_module_0_stmt_21375; lo_module_0_stmt_21447; lo_module_0_stmt_21448; lo_module_0_stmt_21449; lo_module_0_stmt_21437; lo_module_0_stmt_21373;
 lo_module_0_stmt_21416; lo_module_0_stmt_21344; lo_module_0_stmt_21417; lo_module_0_stmt_21418; lo_module_0_stmt_21419; lo_module_0_stmt_21438; lo_module_0_stmt_21439; lo_module_0_stmt_21372;
 lo_module_0_stmt_21440; lo_module_0_stmt_21441; lo_module_0_stmt_21442; lo_module_0_stmt_21450; lo_module_0_stmt_21342; lo_module_0_stmt_21404; lo_module_0_stmt_21405; lo_module_0_stmt_21371;
 lo_module_0_stmt_21406; lo_module_0_stmt_21407; lo_module_0_stmt_21430; lo_module_0_stmt_21370; lo_module_0_stmt_21431; lo_module_0_stmt_21432; lo_module_0_stmt_21433; lo_module_0_stmt_21369;
 lo_module_0_stmt_21420; lo_module_0_stmt_21421; lo_module_0_stmt_21434; lo_module_0_stmt_21435; lo_module_0_stmt_21368; lo_module_0_stmt_21423; lo_module_0_stmt_21424; lo_module_0_stmt_21367;
 lo_module_0_stmt_21408; lo_module_0_stmt_21409; lo_module_0_stmt_21425; lo_module_0_stmt_21426; lo_module_0_stmt_21366; lo_module_0_stmt_21427; lo_module_0_stmt_21428; lo_module_0_stmt_21429;
 lo_module_0_stmt_21436; lo_module_0_stmt_21451; lo_module_0_stmt_21487; lo_module_0_stmt_21266; lo_module_0_stmt_21327; lo_module_0_stmt_21328; lo_module_0_stmt_21265; lo_module_0_stmt_21329;
 lo_module_0_stmt_21330; lo_module_0_stmt_21331; lo_module_0_stmt_21264; lo_module_0_stmt_21332; lo_module_0_stmt_21333; lo_module_0_stmt_21334; lo_module_0_stmt_21263; lo_module_0_stmt_21319;
 lo_module_0_stmt_21320; lo_module_0_stmt_21262; lo_module_0_stmt_21321; lo_module_0_stmt_21322; lo_module_0_stmt_21323; lo_module_0_stmt_21261; lo_module_0_stmt_21324; lo_module_0_stmt_21325;
 lo_module_0_stmt_21326; lo_module_0_stmt_21335; lo_module_0_stmt_21260; lo_module_0_stmt_21310; lo_module_0_stmt_21311; lo_module_0_stmt_21259; lo_module_0_stmt_21312; lo_module_0_stmt_21313;
 lo_module_0_stmt_21314; lo_module_0_stmt_21258; lo_module_0_stmt_21315; lo_module_0_stmt_21316; lo_module_0_stmt_21317; lo_module_0_stmt_21257; lo_module_0_stmt_21302; lo_module_0_stmt_21303;
 lo_module_0_stmt_21256; lo_module_0_stmt_21304; lo_module_0_stmt_21305; lo_module_0_stmt_21306; lo_module_0_stmt_21255; lo_module_0_stmt_21307; lo_module_0_stmt_21308; lo_module_0_stmt_21309;
 lo_module_0_stmt_21318; lo_module_0_stmt_21336; lo_module_0_stmt_21254; lo_module_0_stmt_21292; lo_module_0_stmt_21293; lo_module_0_stmt_21253; lo_module_0_stmt_21294; lo_module_0_stmt_21295;
 lo_module_0_stmt_21296; lo_module_0_stmt_21252; lo_module_0_stmt_21297; lo_module_0_stmt_21298; lo_module_0_stmt_21299; lo_module_0_stmt_21251; lo_module_0_stmt_21284; lo_module_0_stmt_21285;
 lo_module_0_stmt_21250; lo_module_0_stmt_21286; lo_module_0_stmt_21287; lo_module_0_stmt_21288; lo_module_0_stmt_21249; lo_module_0_stmt_21289; lo_module_0_stmt_21290; lo_module_0_stmt_21291;
 lo_module_0_stmt_21300; lo_module_0_stmt_21248; lo_module_0_stmt_21276; lo_module_0_stmt_21277; lo_module_0_stmt_21278; lo_module_0_stmt_21279; lo_module_0_stmt_21246; lo_module_0_stmt_21280;
 lo_module_0_stmt_21281; lo_module_0_stmt_21282; lo_module_0_stmt_21245; lo_module_0_stmt_21267; lo_module_0_stmt_21268; lo_module_0_stmt_21244; lo_module_0_stmt_21269; lo_module_0_stmt_21270;
 lo_module_0_stmt_21271; lo_module_0_stmt_21222; lo_module_0_stmt_21272; lo_module_0_stmt_21273; lo_module_0_stmt_21274; lo_module_0_stmt_21275; lo_module_0_stmt_21283; lo_module_0_stmt_21301;
 lo_module_0_stmt_21337; lo_module_0_stmt_21140; lo_module_0_stmt_21203; lo_module_0_stmt_21204; lo_module_0_stmt_21139; lo_module_0_stmt_21205; lo_module_0_stmt_21206; lo_module_0_stmt_21207;
 lo_module_0_stmt_21138; lo_module_0_stmt_21208; lo_module_0_stmt_21209; lo_module_0_stmt_21210; lo_module_0_stmt_21137; lo_module_0_stmt_21195; lo_module_0_stmt_21196; lo_module_0_stmt_21136;
 lo_module_0_stmt_21197; lo_module_0_stmt_21198; lo_module_0_stmt_21199; lo_module_0_stmt_21135; lo_module_0_stmt_21200; lo_module_0_stmt_21201; lo_module_0_stmt_21202; lo_module_0_stmt_21211;
 lo_module_0_stmt_21134; lo_module_0_stmt_21186; lo_module_0_stmt_21187; lo_module_0_stmt_21133; lo_module_0_stmt_21188; lo_module_0_stmt_21189; lo_module_0_stmt_21190; lo_module_0_stmt_21132;
 lo_module_0_stmt_21191; lo_module_0_stmt_21192; lo_module_0_stmt_21193; lo_module_0_stmt_21131; lo_module_0_stmt_21178; lo_module_0_stmt_21179; lo_module_0_stmt_21130; lo_module_0_stmt_21180;
 lo_module_0_stmt_21181; lo_module_0_stmt_21182; lo_module_0_stmt_21129; lo_module_0_stmt_21183; lo_module_0_stmt_21184; lo_module_0_stmt_21185; lo_module_0_stmt_21194; lo_module_0_stmt_21212;
 lo_module_0_stmt_21128; lo_module_0_stmt_21168; lo_module_0_stmt_21169; lo_module_0_stmt_21127; lo_module_0_stmt_21170; lo_module_0_stmt_21171; lo_module_0_stmt_21172; lo_module_0_stmt_21126;
 lo_module_0_stmt_21173; lo_module_0_stmt_21174; lo_module_0_stmt_21175; lo_module_0_stmt_21161; lo_module_0_stmt_21124; lo_module_0_stmt_21162; lo_module_0_stmt_21163; lo_module_0_stmt_21164;
 lo_module_0_stmt_21123; lo_module_0_stmt_21165; lo_module_0_stmt_21166; lo_module_0_stmt_21167; lo_module_0_stmt_21176; lo_module_0_stmt_21153; lo_module_0_stmt_21121; lo_module_0_stmt_21154;
 lo_module_0_stmt_21155; lo_module_0_stmt_21156; lo_module_0_stmt_21120; lo_module_0_stmt_21157; lo_module_0_stmt_21158; lo_module_0_stmt_21159; lo_module_0_stmt_21119; lo_module_0_stmt_21144;
 lo_module_0_stmt_21145; lo_module_0_stmt_21097; lo_module_0_stmt_21146; lo_module_0_stmt_21147; lo_module_0_stmt_21148; lo_module_0_stmt_21149; lo_module_0_stmt_21117; lo_module_0_stmt_21150;
 lo_module_0_stmt_21151; lo_module_0_stmt_21152; lo_module_0_stmt_21160; lo_module_0_stmt_21177; lo_module_0_stmt_21213; lo_module_0_stmt_21015; lo_module_0_stmt_21075; lo_module_0_stmt_21076;
 lo_module_0_stmt_21014; lo_module_0_stmt_21077; lo_module_0_stmt_21078; lo_module_0_stmt_21079; lo_module_0_stmt_21013; lo_module_0_stmt_21080; lo_module_0_stmt_21081; lo_module_0_stmt_21082;
 lo_module_0_stmt_21012; lo_module_0_stmt_21067; lo_module_0_stmt_21068; lo_module_0_stmt_21011; lo_module_0_stmt_21069; lo_module_0_stmt_21070; lo_module_0_stmt_21071; lo_module_0_stmt_21010;
 lo_module_0_stmt_21072; lo_module_0_stmt_21073; lo_module_0_stmt_21074; lo_module_0_stmt_21083; lo_module_0_stmt_21009; lo_module_0_stmt_21058; lo_module_0_stmt_21059; lo_module_0_stmt_21008;
 lo_module_0_stmt_21060; lo_module_0_stmt_21061; lo_module_0_stmt_21062; lo_module_0_stmt_21007; lo_module_0_stmt_21063; lo_module_0_stmt_21064; lo_module_0_stmt_21065; lo_module_0_stmt_21006;
 lo_module_0_stmt_21050; lo_module_0_stmt_21051; lo_module_0_stmt_21005; lo_module_0_stmt_21052; lo_module_0_stmt_21053; lo_module_0_stmt_21054; lo_module_0_stmt_21004; lo_module_0_stmt_21055;
 lo_module_0_stmt_21056; lo_module_0_stmt_21057; lo_module_0_stmt_21066; lo_module_0_stmt_21084; lo_module_0_stmt_21003; lo_module_0_stmt_21041; lo_module_0_stmt_21042; lo_module_0_stmt_21043;
 lo_module_0_stmt_21044; lo_module_0_stmt_21001; lo_module_0_stmt_21045; lo_module_0_stmt_21046; lo_module_0_stmt_21047; lo_module_0_stmt_21000; lo_module_0_stmt_21034; lo_module_0_stmt_21035;
 lo_module_0_stmt_21036; lo_module_0_stmt_21037; lo_module_0_stmt_20998; lo_module_0_stmt_21038; lo_module_0_stmt_21039; lo_module_0_stmt_21040; lo_module_0_stmt_21048; lo_module_0_stmt_20997;
 lo_module_0_stmt_21024; lo_module_0_stmt_21025; lo_module_0_stmt_20996; lo_module_0_stmt_21026; lo_module_0_stmt_21027; lo_module_0_stmt_21028; lo_module_0_stmt_20974; lo_module_0_stmt_21029;
 lo_module_0_stmt_21030; lo_module_0_stmt_21031; lo_module_0_stmt_21032; lo_module_0_stmt_20994; lo_module_0_stmt_21016; lo_module_0_stmt_21017; lo_module_0_stmt_20993; lo_module_0_stmt_21018;
 lo_module_0_stmt_21019; lo_module_0_stmt_21020; lo_module_0_stmt_20992; lo_module_0_stmt_21021; lo_module_0_stmt_21022; lo_module_0_stmt_21023; lo_module_0_stmt_21033; lo_module_0_stmt_21049;
 lo_module_0_stmt_21085; lo_module_0_stmt_20151; lo_module_0_stmt_20164; lo_module_0_stmt_20165; lo_module_0_stmt_20166; lo_module_0_stmt_20167; lo_module_0_stmt_20168; lo_module_0_stmt_20072;
 lo_module_0_stmt_20085; lo_module_0_stmt_20086; lo_module_0_stmt_20087; lo_module_0_stmt_20088; lo_module_0_stmt_20089].
Definition positions : seq nat := [::
 61549; 61550; 61551; 61552; 61553; 61554; 61555; 61556;
 61557; 61558; 61559; 61560; 61561; 61562; 61563; 61564;
 61565; 61566; 61567; 61568; 61569; 61570; 61571; 61572;
 61573; 61574; 61575; 61576; 61577; 61578; 61579; 61580;
 61581; 61582; 61583; 61584; 61585; 61586; 61587; 61588;
 61589; 61590; 61591; 61592; 61593; 61594; 61595; 61596;
 61597; 61598; 61599; 61600; 61601; 61602; 61603; 61604;
 61605; 61606; 61607; 61608; 61609; 61610; 61611; 61612;
 61613; 61614; 61615; 61616; 61617; 61618; 61619; 61620;
 61621; 61622; 61623; 61624; 61625; 61626; 61627; 61628;
 61629; 61630; 61631; 61632; 61633; 61634; 61635; 26155;
 61636; 61637; 61638; 61639; 61640; 61641; 61642; 61643;
 61649; 61650; 61651; 61652; 61653; 61654; 61656; 61657;
 61658; 61659; 61660; 61661; 61662; 61663; 61664; 61665;
 61666; 61667; 61668; 61669; 61670; 61671; 61672; 61673;
 61674; 61675; 61676; 61677; 61678; 61679; 61680; 61681;
 61682; 61683; 61684; 61685; 61686; 61687; 61688; 61689;
 61690; 61691; 61692; 61693; 61694; 61695; 61696; 61697;
 61698; 61699; 61700; 61701; 61702; 61703; 61704; 61711;
 61712; 61713; 61714; 61843; 61844; 61851; 61852; 61853;
 61854; 61983; 61984; 61991; 61992; 61993; 61994; 62123;
 62124; 62131; 62132; 62133; 62134; 62263; 62264; 62271;
 62272; 62273; 62274; 62403; 62404; 62411; 62412; 62413;
 62414; 62543; 62544; 62551; 62552; 62553; 62554; 62683;
 62684; 62691; 62692; 62693; 62694; 62823; 62824; 62831;
 62832; 62833; 62834; 62963; 62964; 62971; 62972; 62973;
 62974; 63103; 63104; 63112; 63113; 63114; 63115; 63244;
 63245; 61422; 61444; 61445; 61446; 61543; 61544; 59563;
 59650; 59651; 59562; 59652; 59653; 59654; 59561; 59655;
 59656; 59657; 59560; 59645; 59646; 59559; 59647; 59648;
 59649; 59658; 59558; 59639; 59640; 59557; 59641; 59642;
 59643; 59556; 59634; 59635; 59555; 59636; 59637; 59638;
 59644; 59659; 59554; 59627; 59628; 59553; 59629; 59630;
 59631; 59552; 59622; 59623; 59551; 59624; 59625; 59626;
 59632; 59550; 59616; 59617; 59549; 59618; 59619; 59620;
 59548; 59611; 59612; 59547; 59613; 59614; 59615; 59621;
 59633; 59660; 59546; 59603; 59604; 59545; 59605; 59606;
 59607; 59544; 59598; 59599; 59543; 59600; 59601; 59602;
 59608; 59542; 59593; 59594; 59564; 59595; 59596; 59540;
 59588; 59589; 59539; 59590; 59591; 59592; 59597; 59609;
 59582; 59537; 59583; 59584; 59585; 59536; 59577; 59578;
 59535; 59579; 59580; 59581; 59586; 59504; 59570; 59571;
 59572; 59533; 59573; 59574; 59575; 59532; 59565; 59566;
 59531; 59567; 59568; 59569; 59576; 59587; 59610; 59661;
 54265; 54362; 54363; 54264; 54364; 54365; 54366; 54263;
 54367; 54368; 54369; 54262; 54357; 54358; 54261; 54359;
 54360; 54361; 54370; 54260; 54351; 54352; 54259; 54353;
 54354; 54355; 54258; 54346; 54347; 54257; 54348; 54349;
 54350; 54356; 54371; 54256; 54339; 54340; 54255; 54341;
 54342; 54343; 54254; 54334; 54335; 54253; 54336; 54337;
 54338; 54344; 54252; 54328; 54329; 54251; 54330; 54331;
 54332; 54250; 54323; 54324; 54249; 54325; 54326; 54327;
 54333; 54345; 54372; 54248; 54315; 54316; 54247; 54317;
 54318; 54319; 54246; 54309; 54310; 54311; 54245; 54312;
 54313; 54314; 54320; 54244; 54303; 54304; 54243; 54305;
 54306; 54307; 54242; 54297; 54298; 54241; 54299; 54269;
 54300; 54301; 54302; 54308; 54321; 54240; 54290; 54291;
 54239; 54292; 54293; 54294; 54238; 54284; 54285; 54286;
 54237; 54287; 54288; 54289; 54295; 54236; 54278; 54279;
 54235; 54280; 54281; 54282; 54234; 54270; 54205; 54271;
 54272; 54273; 54274; 54233; 54275; 54276; 54277; 54283;
 54296; 54322; 54373; 21389; 21477; 21478; 21388; 21479;
 21480; 21481; 21387; 21482; 21483; 21484; 21386; 21469;
 21470; 21385; 21471; 21472; 21473; 21384; 21474; 21475;
 21476; 21485; 21383; 21460; 21461; 21382; 21462; 21463;
 21464; 21381; 21465; 21466; 21467; 21380; 21452; 21453;
 21379; 21454; 21455; 21456; 21378; 21457; 21458; 21459;
 21468; 21486; 21377; 21443; 21444; 21376; 21414; 21415;
 21445; 21446; 21375; 21447; 21448; 21449; 21437; 21373;
 21416; 21344; 21417; 21418; 21419; 21438; 21439; 21372;
 21440; 21441; 21442; 21450; 21342; 21404; 21405; 21371;
 21406; 21407; 21430; 21370; 21431; 21432; 21433; 21369;
 21420; 21421; 21434; 21435; 21368; 21423; 21424; 21367;
 21408; 21409; 21425; 21426; 21366; 21427; 21428; 21429;
 21436; 21451; 21487; 21266; 21327; 21328; 21265; 21329;
 21330; 21331; 21264; 21332; 21333; 21334; 21263; 21319;
 21320; 21262; 21321; 21322; 21323; 21261; 21324; 21325;
 21326; 21335; 21260; 21310; 21311; 21259; 21312; 21313;
 21314; 21258; 21315; 21316; 21317; 21257; 21302; 21303;
 21256; 21304; 21305; 21306; 21255; 21307; 21308; 21309;
 21318; 21336; 21254; 21292; 21293; 21253; 21294; 21295;
 21296; 21252; 21297; 21298; 21299; 21251; 21284; 21285;
 21250; 21286; 21287; 21288; 21249; 21289; 21290; 21291;
 21300; 21248; 21276; 21277; 21278; 21279; 21246; 21280;
 21281; 21282; 21245; 21267; 21268; 21244; 21269; 21270;
 21271; 21222; 21272; 21273; 21274; 21275; 21283; 21301;
 21337; 21140; 21203; 21204; 21139; 21205; 21206; 21207;
 21138; 21208; 21209; 21210; 21137; 21195; 21196; 21136;
 21197; 21198; 21199; 21135; 21200; 21201; 21202; 21211;
 21134; 21186; 21187; 21133; 21188; 21189; 21190; 21132;
 21191; 21192; 21193; 21131; 21178; 21179; 21130; 21180;
 21181; 21182; 21129; 21183; 21184; 21185; 21194; 21212;
 21128; 21168; 21169; 21127; 21170; 21171; 21172; 21126;
 21173; 21174; 21175; 21161; 21124; 21162; 21163; 21164;
 21123; 21165; 21166; 21167; 21176; 21153; 21121; 21154;
 21155; 21156; 21120; 21157; 21158; 21159; 21119; 21144;
 21145; 21097; 21146; 21147; 21148; 21149; 21117; 21150;
 21151; 21152; 21160; 21177; 21213; 21015; 21075; 21076;
 21014; 21077; 21078; 21079; 21013; 21080; 21081; 21082;
 21012; 21067; 21068; 21011; 21069; 21070; 21071; 21010;
 21072; 21073; 21074; 21083; 21009; 21058; 21059; 21008;
 21060; 21061; 21062; 21007; 21063; 21064; 21065; 21006;
 21050; 21051; 21005; 21052; 21053; 21054; 21004; 21055;
 21056; 21057; 21066; 21084; 21003; 21041; 21042; 21043;
 21044; 21001; 21045; 21046; 21047; 21000; 21034; 21035;
 21036; 21037; 20998; 21038; 21039; 21040; 21048; 20997;
 21024; 21025; 20996; 21026; 21027; 21028; 20974; 21029;
 21030; 21031; 21032; 20994; 21016; 21017; 20993; 21018;
 21019; 21020; 20992; 21021; 21022; 21023; 21033; 21049;
 21085; 20151; 20164; 20165; 20166; 20167; 20168; 20072;
 20085; 20086; 20087; 20088; 20089; 22058; 22586; 23232;
 93621; 94248; 92770; 93091; 92434; 61704; 61844; 61984;
 62124; 62264; 62404; 62544; 62684; 62824; 62964; 63104;
 63245; 61544; 59661; 91066; 26245; 54373; 59483; 59490;
 59752; 59759; 61545; 63246; 63247; 63248; 63249; 63250;
 63251; 63252; 63253; 63254; 63255; 63256; 63257; 63258;
 63259; 63260; 63261; 63262; 63263; 63264; 63265; 63266;
 63267; 63268; 63269; 63270; 63271; 63272; 63273; 63274;
 63275; 63276; 63277; 63278; 63279; 63280; 63281; 88566;
 90517; 91999; 88807; 89444; 89445; 92123; 89164; 21487;
 21337; 21213; 21085; 20168; 20089; 20090; 20169; 21089;
 21215; 21339; 21495; 22058; 22586; 23232; 93621; 94248;
 92770; 93091; 92434; 61704; 61844; 61984; 62124; 62264;
 62404; 62544; 62684; 62824; 62964; 63104; 63245; 61544;
 59661; 91066; 26245; 54373; 59483; 59490; 59752; 59759;
 61545; 63246; 63247; 63248; 63249; 63250; 63251; 63252;
 63253; 63254; 63255; 63256; 63257; 63258; 63259; 63260;
 63261; 63262; 63263; 63264; 63265; 63266; 63267; 63268;
 63269; 63270; 63271; 63272; 63273; 63274; 63275; 63276;
 63277; 63278; 63279; 63280; 63281; 88566; 90517; 91935;
 88807; 89444; 89445; 92123; 89164; 21487; 21337; 21213;
 21085; 20168; 20089; 20090; 20169; 21089; 21215; 21339;
 21495].
Definition statements := type_slice ++ CSRPortStatusWriteCones.sstatus_slice ++ CSRPortStatusWriteCones.mstatus_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortStatusWriteCones.sstatus_widths ++ CSRPortStatusWriteCones.mstatus_widths.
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
End CSRPortStatusWriteCertificate.

Module CSRPortStatusWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortStatusWriteCertificate.type_slice CSRPortStatusWriteCertificate.leaves CSRPortStatusWriteCertificate.required CSRPortStatusWriteCertificate.positions CSRPortStatusWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortStatusWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortStatusWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortStatusWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortStatusWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortStatusWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortStatusWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortStatusWriteCertificate.leaves te CSRPortStatusWriteCertificate.initial ->
 CSRPortStatusWriteCones.widths te CSRPortStatusWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortStatusWriteCertificate.type_slice CSRPortStatusWriteCertificate.leaves CSRPortStatusWriteCertificate.initial Nodes CSRPortStatusWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortStatusWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortStatusWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortStatusWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortStatusWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortStatusWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortStatusWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortStatusWriteCones.widths te CSRPortStatusWriteCertificate.required /\
 CSRPortStatusWriteCones.equations choices phase te s CSRPortStatusWriteCones.sstatus_slice /\
 CSRPortStatusWriteCones.equations choices phase te s CSRPortStatusWriteCones.mstatus_slice.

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
 have All st : List.In st CSRPortStatusWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortStatusWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortStatusWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortStatusWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortStatusWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortStatusWriteCertificate.initial Frame).
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by left.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by right.
Qed.
Print Assumptions settled.
End CSRPortStatusWriteEvaluation.

Module CSRPortStatusBindings.

Definition sstatus_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 13) [:: false; false; false; false; false; false; false; false; false; false; false; true; true]) (@Eref VarOrder.T (76682%num))).
Lemma sstatus_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76599%num) 64 (76043%num) 19613 22831 sstatus_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sstatus_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76599%num)).
Lemma sstatus_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76600%num) 64 (76043%num) 21591 22885 sstatus_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition sstatus_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12073%num)) (@Eref VarOrder.T (12072%num))).
Lemma sstatus_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11523%num) 64 (10445%num) 88895 90786 sstatus_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mstatus_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 13) [:: false; false; false; false; false; false; false; false; false; false; false; true; true]) (@Eref VarOrder.T (76682%num))).
Lemma mstatus_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76599%num) 64 (76043%num) 19613 22831 mstatus_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mstatus_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76599%num)).
Lemma mstatus_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76600%num) 64 (76043%num) 21591 22885 mstatus_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mstatus_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12073%num)) (@Eref VarOrder.T (12072%num))).
Lemma mstatus_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11523%num) 64 (10445%num) 88895 90786 mstatus_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortStatusBindings.

Module CSRPortStatusStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition sstatus_zero (s : Store.t) :=
 Store.acc (76599%num) s = zeros 64 /\ Store.acc (76600%num) s = zeros 64 /\
 Store.acc (11523%num) s = zeros 64.

Theorem sstatus_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => sstatus_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 sstatus_zero s' /\ sstatus_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortStatusBindings.sstatus_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortStatusBindings.sstatus_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortStatusBindings.sstatus_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition mstatus_zero (s : Store.t) :=
 Store.acc (76599%num) s = zeros 64 /\ Store.acc (76600%num) s = zeros 64 /\
 Store.acc (11523%num) s = zeros 64.

Theorem mstatus_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mstatus_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mstatus_zero s' /\ mstatus_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortStatusBindings.mstatus_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortStatusBindings.mstatus_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortStatusBindings.mstatus_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortStatusStep.
Module CSRPortStatusHistory.
Definition ids s := CSRPortStatusStep.sstatus_zero s /\ CSRPortStatusStep.mstatus_zero s.
Definition selected (s:Store.t) :=
 exists choices phase state, LoCircuit.LoCircuit.current_values state = s /\
 (CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_sstatus choices phase state \/
  CheckerRows.CheckerRows.enabled CheckerRows.CheckerRows.CSR_mstatus choices phase state).
Definition checks (s : Store.t) := selected s ->
 Store.acc (9982%num) s = [::true] /\ Store.acc (10014%num) s = [::true].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortStatusStep.sstatus_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 H1]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortStatusStep.mstatus_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 H1]; exact H1|exact I]) Init.
 exact (conj (conj A0 A1) (conj B0 B1)).
Qed.
End CSRPortStatusHistory.
