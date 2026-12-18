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
Module CSRPortGuardWriteCones.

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

Definition mepc_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22070;
 lo_module_0_stmt_22596;
 lo_module_0_stmt_23242;
 lo_module_0_stmt_93631;
 lo_module_0_stmt_94258;
 lo_module_0_stmt_92780;
 lo_module_0_stmt_93101;
 lo_module_0_stmt_92444;
 lo_module_0_stmt_59668;
 lo_module_0_stmt_59675;
 lo_module_0_stmt_59682;
 lo_module_0_stmt_59689;
 lo_module_0_stmt_59696;
 lo_module_0_stmt_59704;
 lo_module_0_stmt_91076;
 lo_module_0_stmt_54443;
 lo_module_0_stmt_59705;
 lo_module_0_stmt_59706;
 lo_module_0_stmt_59707;
 lo_module_0_stmt_59708;
 lo_module_0_stmt_59709;
 lo_module_0_stmt_59710;
 lo_module_0_stmt_59711;
 lo_module_0_stmt_59712;
 lo_module_0_stmt_59713;
 lo_module_0_stmt_59714;
 lo_module_0_stmt_59715;
 lo_module_0_stmt_59716;
 lo_module_0_stmt_59717;
 lo_module_0_stmt_59718;
 lo_module_0_stmt_59719;
 lo_module_0_stmt_59720;
 lo_module_0_stmt_59721;
 lo_module_0_stmt_59722;
 lo_module_0_stmt_59723;
 lo_module_0_stmt_59724;
 lo_module_0_stmt_59725;
 lo_module_0_stmt_59726;
 lo_module_0_stmt_59727;
 lo_module_0_stmt_59728;
 lo_module_0_stmt_59729;
 lo_module_0_stmt_59730;
 lo_module_0_stmt_59731;
 lo_module_0_stmt_59732;
 lo_module_0_stmt_32493;
 lo_module_0_stmt_59742;
 lo_module_0_stmt_59743;
 lo_module_0_stmt_59744;
 lo_module_0_stmt_59745;
 lo_module_0_stmt_59746;
 lo_module_0_stmt_59747;
 lo_module_0_stmt_88576;
 lo_module_0_stmt_90527;
 lo_module_0_stmt_91959;
 lo_module_0_stmt_89473;
 lo_module_0_stmt_89474;
 lo_module_0_stmt_89475;
 lo_module_0_stmt_92133;
 lo_module_0_stmt_89174;
 lo_module_0_stmt_20231;
 lo_module_0_stmt_20232;
 lo_module_0_stmt_21398;
 lo_module_0_stmt_21413;
 lo_module_0_stmt_21493].
Definition mepc_widths : seq (VarOrder.T * nat) := [::
 ((9889%num), 64);
 ((9506%num), 64);
 ((8140%num), 64);
 ((8837%num), 64);
 ((76343%num), 64);
 ((10529%num), 64);
 ((12572%num), 64);
 ((45151%num), 64);
 ((45157%num), 64);
 ((45162%num), 64);
 ((45168%num), 64);
 ((45174%num), 64);
 ((45178%num), 64);
 ((11504%num), 64);
 ((19147%num), 64);
 ((10379%num), 64);
 ((79041%num), 64);
 ((78009%num), 64)].
Definition mtvec_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22063;
 lo_module_0_stmt_22591;
 lo_module_0_stmt_23237;
 lo_module_0_stmt_93626;
 lo_module_0_stmt_94253;
 lo_module_0_stmt_92775;
 lo_module_0_stmt_93096;
 lo_module_0_stmt_92439;
 lo_module_0_stmt_63474;
 lo_module_0_stmt_63479;
 lo_module_0_stmt_63484;
 lo_module_0_stmt_63489;
 lo_module_0_stmt_63494;
 lo_module_0_stmt_63466;
 lo_module_0_stmt_91071;
 lo_module_0_stmt_55120;
 lo_module_0_stmt_63467;
 lo_module_0_stmt_63495;
 lo_module_0_stmt_63496;
 lo_module_0_stmt_63497;
 lo_module_0_stmt_63498;
 lo_module_0_stmt_63499;
 lo_module_0_stmt_63500;
 lo_module_0_stmt_63501;
 lo_module_0_stmt_63502;
 lo_module_0_stmt_63503;
 lo_module_0_stmt_63504;
 lo_module_0_stmt_63505;
 lo_module_0_stmt_63506;
 lo_module_0_stmt_63507;
 lo_module_0_stmt_63508;
 lo_module_0_stmt_63509;
 lo_module_0_stmt_63510;
 lo_module_0_stmt_63511;
 lo_module_0_stmt_63512;
 lo_module_0_stmt_63513;
 lo_module_0_stmt_63514;
 lo_module_0_stmt_63515;
 lo_module_0_stmt_63516;
 lo_module_0_stmt_63517;
 lo_module_0_stmt_63518;
 lo_module_0_stmt_63519;
 lo_module_0_stmt_63520;
 lo_module_0_stmt_63521;
 lo_module_0_stmt_63522;
 lo_module_0_stmt_63523;
 lo_module_0_stmt_88571;
 lo_module_0_stmt_90522;
 lo_module_0_stmt_91943;
 lo_module_0_stmt_89458;
 lo_module_0_stmt_89459;
 lo_module_0_stmt_89460;
 lo_module_0_stmt_92128;
 lo_module_0_stmt_89169;
 lo_module_0_stmt_20096;
 lo_module_0_stmt_20097].
Definition mtvec_widths : seq (VarOrder.T * nat) := [::
 ((9894%num), 64);
 ((9516%num), 64);
 ((8150%num), 64);
 ((8842%num), 64);
 ((76348%num), 64);
 ((10539%num), 64);
 ((12579%num), 64);
 ((41499%num), 64);
 ((41505%num), 64);
 ((41510%num), 64);
 ((41516%num), 64);
 ((41522%num), 64);
 ((41543%num), 64);
 ((11514%num), 64);
 ((10384%num), 64);
 ((79153%num), 64)].
Definition mideleg_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22061;
 lo_module_0_stmt_22589;
 lo_module_0_stmt_23235;
 lo_module_0_stmt_93624;
 lo_module_0_stmt_94251;
 lo_module_0_stmt_92773;
 lo_module_0_stmt_93094;
 lo_module_0_stmt_92437;
 lo_module_0_stmt_75209;
 lo_module_0_stmt_75214;
 lo_module_0_stmt_75219;
 lo_module_0_stmt_75224;
 lo_module_0_stmt_75229;
 lo_module_0_stmt_75201;
 lo_module_0_stmt_91069;
 lo_module_0_stmt_54797;
 lo_module_0_stmt_75202;
 lo_module_0_stmt_75230;
 lo_module_0_stmt_75231;
 lo_module_0_stmt_75232;
 lo_module_0_stmt_75233;
 lo_module_0_stmt_75234;
 lo_module_0_stmt_75235;
 lo_module_0_stmt_75236;
 lo_module_0_stmt_75237;
 lo_module_0_stmt_75238;
 lo_module_0_stmt_75239;
 lo_module_0_stmt_75240;
 lo_module_0_stmt_75241;
 lo_module_0_stmt_75242;
 lo_module_0_stmt_75243;
 lo_module_0_stmt_75244;
 lo_module_0_stmt_75245;
 lo_module_0_stmt_75246;
 lo_module_0_stmt_75247;
 lo_module_0_stmt_75248;
 lo_module_0_stmt_75249;
 lo_module_0_stmt_75250;
 lo_module_0_stmt_75251;
 lo_module_0_stmt_75252;
 lo_module_0_stmt_75253;
 lo_module_0_stmt_75254;
 lo_module_0_stmt_75255;
 lo_module_0_stmt_75256;
 lo_module_0_stmt_75257;
 lo_module_0_stmt_75258;
 lo_module_0_stmt_88569;
 lo_module_0_stmt_90520;
 lo_module_0_stmt_91975;
 lo_module_0_stmt_89452;
 lo_module_0_stmt_89453;
 lo_module_0_stmt_89454;
 lo_module_0_stmt_92126;
 lo_module_0_stmt_89167;
 lo_module_0_stmt_20203;
 lo_module_0_stmt_20204].
Definition mideleg_widths : seq (VarOrder.T * nat) := [::
 ((9896%num), 64);
 ((9520%num), 64);
 ((8154%num), 64);
 ((8844%num), 64);
 ((76350%num), 64);
 ((10517%num), 64);
 ((12581%num), 64);
 ((30720%num), 64);
 ((30726%num), 64);
 ((30731%num), 64);
 ((30737%num), 64);
 ((30743%num), 64);
 ((30769%num), 64);
 ((11518%num), 64);
 ((10386%num), 64);
 ((79069%num), 64)].
Definition medeleg_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22060;
 lo_module_0_stmt_22588;
 lo_module_0_stmt_23234;
 lo_module_0_stmt_93623;
 lo_module_0_stmt_94250;
 lo_module_0_stmt_92772;
 lo_module_0_stmt_93093;
 lo_module_0_stmt_92436;
 lo_module_0_stmt_75145;
 lo_module_0_stmt_75150;
 lo_module_0_stmt_75155;
 lo_module_0_stmt_75160;
 lo_module_0_stmt_75165;
 lo_module_0_stmt_75137;
 lo_module_0_stmt_91068;
 lo_module_0_stmt_54409;
 lo_module_0_stmt_75138;
 lo_module_0_stmt_75166;
 lo_module_0_stmt_75167;
 lo_module_0_stmt_75168;
 lo_module_0_stmt_75169;
 lo_module_0_stmt_75170;
 lo_module_0_stmt_75171;
 lo_module_0_stmt_75172;
 lo_module_0_stmt_75173;
 lo_module_0_stmt_75174;
 lo_module_0_stmt_75175;
 lo_module_0_stmt_75176;
 lo_module_0_stmt_75177;
 lo_module_0_stmt_75178;
 lo_module_0_stmt_75179;
 lo_module_0_stmt_75180;
 lo_module_0_stmt_75181;
 lo_module_0_stmt_75182;
 lo_module_0_stmt_75183;
 lo_module_0_stmt_75184;
 lo_module_0_stmt_75185;
 lo_module_0_stmt_75186;
 lo_module_0_stmt_75187;
 lo_module_0_stmt_75188;
 lo_module_0_stmt_75189;
 lo_module_0_stmt_75190;
 lo_module_0_stmt_75191;
 lo_module_0_stmt_75192;
 lo_module_0_stmt_75193;
 lo_module_0_stmt_75194;
 lo_module_0_stmt_88568;
 lo_module_0_stmt_90519;
 lo_module_0_stmt_91971;
 lo_module_0_stmt_89449;
 lo_module_0_stmt_89450;
 lo_module_0_stmt_89451;
 lo_module_0_stmt_92125;
 lo_module_0_stmt_89166;
 lo_module_0_stmt_20017;
 lo_module_0_stmt_20018].
Definition medeleg_widths : seq (VarOrder.T * nat) := [::
 ((9897%num), 64);
 ((9522%num), 64);
 ((8156%num), 64);
 ((8845%num), 64);
 ((76351%num), 64);
 ((10520%num), 64);
 ((12582%num), 64);
 ((30784%num), 64);
 ((30790%num), 64);
 ((30795%num), 64);
 ((30801%num), 64);
 ((30807%num), 64);
 ((30828%num), 64);
 ((11520%num), 64);
 ((10387%num), 64);
 ((79207%num), 64)].
End CSRPortGuardWriteCones.

Module CSRPortGuardWriteCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (8140%num); (8150%num); (8154%num); (8156%num); (8837%num); (8842%num); (8844%num); (8845%num);
 (9506%num); (9516%num); (9520%num); (9522%num); (9889%num); (9894%num); (9896%num); (9897%num);
 (10379%num); (10384%num); (10386%num); (10387%num); (10517%num); (10520%num); (10529%num); (10539%num);
 (11503%num); (11504%num); (11513%num); (11514%num); (11517%num); (11518%num); (11519%num); (11520%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (11602%num); (12572%num); (12579%num); (12581%num); (12582%num); (76034%num); (76039%num); (76343%num);
 (76348%num); (76350%num); (76351%num); (76549%num); (76551%num); (76553%num); (76555%num); (76557%num);
 (76559%num); (76561%num); (76563%num); (76565%num); (76567%num); (76569%num); (76571%num); (76573%num);
 (76575%num); (76577%num); (76579%num); (76581%num); (76583%num); (76584%num); (76585%num); (76589%num);
 (76590%num); (76591%num); (76592%num); (76593%num); (76595%num); (76596%num); (76597%num); (76599%num);
 (76601%num); (76603%num); (76605%num); (76607%num); (76609%num); (76652%num); (76654%num); (76656%num)].
Definition regs : seq VarOrder.T := [::
 (76583%num); (76584%num); (76595%num); (76596%num); (76589%num); (76590%num); (76591%num); (76592%num);
 (11503%num); (11513%num); (11517%num); (11519%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_54443; lo_module_0_stmt_59663; lo_module_0_stmt_59664; lo_module_0_stmt_59665; lo_module_0_stmt_55793; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326;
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
 lo_module_0_stmt_59666; lo_module_0_stmt_59667; lo_module_0_stmt_59668; lo_module_0_stmt_59670; lo_module_0_stmt_59671; lo_module_0_stmt_59672; lo_module_0_stmt_57004; lo_module_0_stmt_57005;
 lo_module_0_stmt_57006; lo_module_0_stmt_59673; lo_module_0_stmt_59674; lo_module_0_stmt_59675; lo_module_0_stmt_59677; lo_module_0_stmt_59678; lo_module_0_stmt_59679; lo_module_0_stmt_57014;
 lo_module_0_stmt_59680; lo_module_0_stmt_59681; lo_module_0_stmt_59682; lo_module_0_stmt_59684; lo_module_0_stmt_59685; lo_module_0_stmt_59686; lo_module_0_stmt_58222; lo_module_0_stmt_26415;
 lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423;
 lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431;
 lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439;
 lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_26446; lo_module_0_stmt_28727;
 lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735;
 lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743;
 lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751;
 lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757; lo_module_0_stmt_28758; lo_module_0_stmt_58223;
 lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_59687; lo_module_0_stmt_59688; lo_module_0_stmt_59689; lo_module_0_stmt_59691; lo_module_0_stmt_59692; lo_module_0_stmt_59693;
 lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_59694; lo_module_0_stmt_59695; lo_module_0_stmt_59696; lo_module_0_stmt_59698; lo_module_0_stmt_59699;
 lo_module_0_stmt_59700; lo_module_0_stmt_59701; lo_module_0_stmt_59702; lo_module_0_stmt_59703; lo_module_0_stmt_59704; lo_module_0_stmt_32493; lo_module_0_stmt_19937; lo_module_0_stmt_19723;
 lo_module_0_stmt_19777; lo_module_0_stmt_19778; lo_module_0_stmt_19721; lo_module_0_stmt_19780; lo_module_0_stmt_19781; lo_module_0_stmt_19782; lo_module_0_stmt_19768; lo_module_0_stmt_19784;
 lo_module_0_stmt_19785; lo_module_0_stmt_19786; lo_module_0_stmt_19762; lo_module_0_stmt_19788; lo_module_0_stmt_19789; lo_module_0_stmt_19790; lo_module_0_stmt_19690; lo_module_0_stmt_19792;
 lo_module_0_stmt_19793; lo_module_0_stmt_19794; lo_module_0_stmt_19729; lo_module_0_stmt_19796; lo_module_0_stmt_19797; lo_module_0_stmt_19798; lo_module_0_stmt_19686; lo_module_0_stmt_19800;
 lo_module_0_stmt_19801; lo_module_0_stmt_19802; lo_module_0_stmt_19692; lo_module_0_stmt_19804; lo_module_0_stmt_19805; lo_module_0_stmt_19806; lo_module_0_stmt_19742; lo_module_0_stmt_19808;
 lo_module_0_stmt_19809; lo_module_0_stmt_19810; lo_module_0_stmt_19736; lo_module_0_stmt_19812; lo_module_0_stmt_19813; lo_module_0_stmt_19814; lo_module_0_stmt_19722; lo_module_0_stmt_19816;
 lo_module_0_stmt_19817; lo_module_0_stmt_19818; lo_module_0_stmt_19820; lo_module_0_stmt_19821; lo_module_0_stmt_19822; lo_module_0_stmt_19593; lo_module_0_stmt_19713; lo_module_0_stmt_19592;
 lo_module_0_stmt_19714; lo_module_0_stmt_19715; lo_module_0_stmt_19591; lo_module_0_stmt_19716; lo_module_0_stmt_19717; lo_module_0_stmt_19590; lo_module_0_stmt_19708; lo_module_0_stmt_19589;
 lo_module_0_stmt_19709; lo_module_0_stmt_19710; lo_module_0_stmt_19588; lo_module_0_stmt_19711; lo_module_0_stmt_19712; lo_module_0_stmt_19718; lo_module_0_stmt_19587; lo_module_0_stmt_19702;
 lo_module_0_stmt_19586; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19585; lo_module_0_stmt_19705; lo_module_0_stmt_19706; lo_module_0_stmt_19584; lo_module_0_stmt_19697;
 lo_module_0_stmt_19583; lo_module_0_stmt_19698; lo_module_0_stmt_19699; lo_module_0_stmt_19582; lo_module_0_stmt_19700; lo_module_0_stmt_19701; lo_module_0_stmt_19707; lo_module_0_stmt_19719;
 lo_module_0_stmt_19824; lo_module_0_stmt_19825; lo_module_0_stmt_19826; lo_module_0_stmt_19650; lo_module_0_stmt_19828; lo_module_0_stmt_19829; lo_module_0_stmt_19830; lo_module_0_stmt_19734;
 lo_module_0_stmt_19832; lo_module_0_stmt_19833; lo_module_0_stmt_19834; lo_module_0_stmt_19732; lo_module_0_stmt_19836; lo_module_0_stmt_19837; lo_module_0_stmt_19838; lo_module_0_stmt_19673;
 lo_module_0_stmt_19840; lo_module_0_stmt_19841; lo_module_0_stmt_19842; lo_module_0_stmt_19772; lo_module_0_stmt_19844; lo_module_0_stmt_19845; lo_module_0_stmt_19846; lo_module_0_stmt_19696;
 lo_module_0_stmt_19848; lo_module_0_stmt_19849; lo_module_0_stmt_19850; lo_module_0_stmt_19728; lo_module_0_stmt_19852; lo_module_0_stmt_19853; lo_module_0_stmt_19854; lo_module_0_stmt_19726;
 lo_module_0_stmt_19856; lo_module_0_stmt_19857; lo_module_0_stmt_19858; lo_module_0_stmt_19671; lo_module_0_stmt_19860; lo_module_0_stmt_19861; lo_module_0_stmt_19862; lo_module_0_stmt_19766;
 lo_module_0_stmt_19864; lo_module_0_stmt_19865; lo_module_0_stmt_19866; lo_module_0_stmt_19752; lo_module_0_stmt_19753; lo_module_0_stmt_19750; lo_module_0_stmt_19751; lo_module_0_stmt_19754;
 lo_module_0_stmt_19747; lo_module_0_stmt_19748; lo_module_0_stmt_19745; lo_module_0_stmt_19746; lo_module_0_stmt_19749; lo_module_0_stmt_19755; lo_module_0_stmt_19756; lo_module_0_stmt_19868;
 lo_module_0_stmt_19869; lo_module_0_stmt_19870; lo_module_0_stmt_19675; lo_module_0_stmt_19872; lo_module_0_stmt_19873; lo_module_0_stmt_19874; lo_module_0_stmt_19764; lo_module_0_stmt_19876;
 lo_module_0_stmt_19877; lo_module_0_stmt_19878; lo_module_0_stmt_19730; lo_module_0_stmt_19880; lo_module_0_stmt_19881; lo_module_0_stmt_19882; lo_module_0_stmt_19770; lo_module_0_stmt_19884;
 lo_module_0_stmt_19885; lo_module_0_stmt_19886; lo_module_0_stmt_19724; lo_module_0_stmt_19888; lo_module_0_stmt_19889; lo_module_0_stmt_19890; lo_module_0_stmt_19760; lo_module_0_stmt_19892;
 lo_module_0_stmt_19893; lo_module_0_stmt_19894; lo_module_0_stmt_19738; lo_module_0_stmt_19896; lo_module_0_stmt_19897; lo_module_0_stmt_19898; lo_module_0_stmt_19725; lo_module_0_stmt_19900;
 lo_module_0_stmt_19901; lo_module_0_stmt_19902; lo_module_0_stmt_19740; lo_module_0_stmt_19904; lo_module_0_stmt_19905; lo_module_0_stmt_19906; lo_module_0_stmt_19744; lo_module_0_stmt_19908;
 lo_module_0_stmt_19909; lo_module_0_stmt_19910; lo_module_0_stmt_19688; lo_module_0_stmt_19912; lo_module_0_stmt_19913; lo_module_0_stmt_19914; lo_module_0_stmt_19758; lo_module_0_stmt_19916;
 lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19694; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19922; lo_module_0_stmt_19923; lo_module_0_stmt_19924;
 lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939; lo_module_0_stmt_19944; lo_module_0_stmt_19774;
 lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946; lo_module_0_stmt_19929; lo_module_0_stmt_19930;
 lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19739; lo_module_0_stmt_20228; lo_module_0_stmt_20229; lo_module_0_stmt_20230; lo_module_0_stmt_20231;
 lo_module_0_stmt_21397; lo_module_0_stmt_21398; lo_module_0_stmt_55120; lo_module_0_stmt_63471; lo_module_0_stmt_63472; lo_module_0_stmt_63473; lo_module_0_stmt_63474; lo_module_0_stmt_63476;
 lo_module_0_stmt_63477; lo_module_0_stmt_63478; lo_module_0_stmt_63479; lo_module_0_stmt_63481; lo_module_0_stmt_63482; lo_module_0_stmt_63483; lo_module_0_stmt_63484; lo_module_0_stmt_63486;
 lo_module_0_stmt_63487; lo_module_0_stmt_63488; lo_module_0_stmt_63489; lo_module_0_stmt_63491; lo_module_0_stmt_63492; lo_module_0_stmt_63493; lo_module_0_stmt_63494; lo_module_0_stmt_63462;
 lo_module_0_stmt_63463; lo_module_0_stmt_63464; lo_module_0_stmt_63465; lo_module_0_stmt_63466; lo_module_0_stmt_19733; lo_module_0_stmt_20093; lo_module_0_stmt_20094; lo_module_0_stmt_20095;
 lo_module_0_stmt_20096; lo_module_0_stmt_54797; lo_module_0_stmt_75206; lo_module_0_stmt_75207; lo_module_0_stmt_75208; lo_module_0_stmt_75209; lo_module_0_stmt_75211; lo_module_0_stmt_75212;
 lo_module_0_stmt_75213; lo_module_0_stmt_75214; lo_module_0_stmt_75216; lo_module_0_stmt_75217; lo_module_0_stmt_75218; lo_module_0_stmt_75219; lo_module_0_stmt_75221; lo_module_0_stmt_75222;
 lo_module_0_stmt_75223; lo_module_0_stmt_75224; lo_module_0_stmt_75226; lo_module_0_stmt_75227; lo_module_0_stmt_75228; lo_module_0_stmt_75229; lo_module_0_stmt_75197; lo_module_0_stmt_75198;
 lo_module_0_stmt_75199; lo_module_0_stmt_75200; lo_module_0_stmt_75201; lo_module_0_stmt_20200; lo_module_0_stmt_20201; lo_module_0_stmt_20202; lo_module_0_stmt_20203; lo_module_0_stmt_54409;
 lo_module_0_stmt_75142; lo_module_0_stmt_75143; lo_module_0_stmt_75144; lo_module_0_stmt_75145; lo_module_0_stmt_75147; lo_module_0_stmt_75148; lo_module_0_stmt_75149; lo_module_0_stmt_75150;
 lo_module_0_stmt_75152; lo_module_0_stmt_75153; lo_module_0_stmt_75154; lo_module_0_stmt_75155; lo_module_0_stmt_75157; lo_module_0_stmt_75158; lo_module_0_stmt_75159; lo_module_0_stmt_75160;
 lo_module_0_stmt_75162; lo_module_0_stmt_75163; lo_module_0_stmt_75164; lo_module_0_stmt_75165; lo_module_0_stmt_75133; lo_module_0_stmt_75134; lo_module_0_stmt_75135; lo_module_0_stmt_75136;
 lo_module_0_stmt_75137; lo_module_0_stmt_20014; lo_module_0_stmt_20015; lo_module_0_stmt_20016; lo_module_0_stmt_20017].
Definition positions : seq nat := [::
 54443; 59663; 59664; 59665; 55793; 28322; 28324; 28326;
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
 59666; 59667; 59668; 59670; 59671; 59672; 57004; 57005;
 57006; 59673; 59674; 59675; 59677; 59678; 59679; 57014;
 59680; 59681; 59682; 59684; 59685; 59686; 58222; 26415;
 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423;
 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431;
 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439;
 26440; 26441; 26442; 26443; 26444; 26445; 26446; 28727;
 28728; 28729; 28730; 28731; 28732; 28733; 28734; 28735;
 28736; 28737; 28738; 28739; 28740; 28741; 28742; 28743;
 28744; 28745; 28746; 28747; 28748; 28749; 28750; 28751;
 28752; 28753; 28754; 28755; 28756; 28757; 28758; 58223;
 58224; 58225; 59687; 59688; 59689; 59691; 59692; 59693;
 59433; 59434; 59435; 59694; 59695; 59696; 59698; 59699;
 59700; 59701; 59702; 59703; 59704; 32493; 19937; 19723;
 19777; 19778; 19721; 19780; 19781; 19782; 19768; 19784;
 19785; 19786; 19762; 19788; 19789; 19790; 19690; 19792;
 19793; 19794; 19729; 19796; 19797; 19798; 19686; 19800;
 19801; 19802; 19692; 19804; 19805; 19806; 19742; 19808;
 19809; 19810; 19736; 19812; 19813; 19814; 19722; 19816;
 19817; 19818; 19820; 19821; 19822; 19593; 19713; 19592;
 19714; 19715; 19591; 19716; 19717; 19590; 19708; 19589;
 19709; 19710; 19588; 19711; 19712; 19718; 19587; 19702;
 19586; 19703; 19704; 19585; 19705; 19706; 19584; 19697;
 19583; 19698; 19699; 19582; 19700; 19701; 19707; 19719;
 19824; 19825; 19826; 19650; 19828; 19829; 19830; 19734;
 19832; 19833; 19834; 19732; 19836; 19837; 19838; 19673;
 19840; 19841; 19842; 19772; 19844; 19845; 19846; 19696;
 19848; 19849; 19850; 19728; 19852; 19853; 19854; 19726;
 19856; 19857; 19858; 19671; 19860; 19861; 19862; 19766;
 19864; 19865; 19866; 19752; 19753; 19750; 19751; 19754;
 19747; 19748; 19745; 19746; 19749; 19755; 19756; 19868;
 19869; 19870; 19675; 19872; 19873; 19874; 19764; 19876;
 19877; 19878; 19730; 19880; 19881; 19882; 19770; 19884;
 19885; 19886; 19724; 19888; 19889; 19890; 19760; 19892;
 19893; 19894; 19738; 19896; 19897; 19898; 19725; 19900;
 19901; 19902; 19740; 19904; 19905; 19906; 19744; 19908;
 19909; 19910; 19688; 19912; 19913; 19914; 19758; 19916;
 19917; 19918; 19694; 19920; 19921; 19922; 19923; 19924;
 19925; 19938; 19943; 19926; 19927; 19939; 19944; 19774;
 19775; 19940; 19945; 19928; 19941; 19946; 19929; 19930;
 19942; 19947; 19948; 19739; 20228; 20229; 20230; 20231;
 21397; 21398; 55120; 63471; 63472; 63473; 63474; 63476;
 63477; 63478; 63479; 63481; 63482; 63483; 63484; 63486;
 63487; 63488; 63489; 63491; 63492; 63493; 63494; 63462;
 63463; 63464; 63465; 63466; 19733; 20093; 20094; 20095;
 20096; 54797; 75206; 75207; 75208; 75209; 75211; 75212;
 75213; 75214; 75216; 75217; 75218; 75219; 75221; 75222;
 75223; 75224; 75226; 75227; 75228; 75229; 75197; 75198;
 75199; 75200; 75201; 20200; 20201; 20202; 20203; 54409;
 75142; 75143; 75144; 75145; 75147; 75148; 75149; 75150;
 75152; 75153; 75154; 75155; 75157; 75158; 75159; 75160;
 75162; 75163; 75164; 75165; 75133; 75134; 75135; 75136;
 75137; 20014; 20015; 20016; 20017; 22070; 22596; 23242;
 93631; 94258; 92780; 93101; 92444; 59668; 59675; 59682;
 59689; 59696; 59704; 91076; 54443; 59705; 59706; 59707;
 59708; 59709; 59710; 59711; 59712; 59713; 59714; 59715;
 59716; 59717; 59718; 59719; 59720; 59721; 59722; 59723;
 59724; 59725; 59726; 59727; 59728; 59729; 59730; 59731;
 59732; 32493; 59742; 59743; 59744; 59745; 59746; 59747;
 88576; 90527; 91959; 89473; 89474; 89475; 92133; 89174;
 20231; 20232; 21398; 21413; 21493; 22063; 22591; 23237;
 93626; 94253; 92775; 93096; 92439; 63474; 63479; 63484;
 63489; 63494; 63466; 91071; 55120; 63467; 63495; 63496;
 63497; 63498; 63499; 63500; 63501; 63502; 63503; 63504;
 63505; 63506; 63507; 63508; 63509; 63510; 63511; 63512;
 63513; 63514; 63515; 63516; 63517; 63518; 63519; 63520;
 63521; 63522; 63523; 88571; 90522; 91943; 89458; 89459;
 89460; 92128; 89169; 20096; 20097; 22061; 22589; 23235;
 93624; 94251; 92773; 93094; 92437; 75209; 75214; 75219;
 75224; 75229; 75201; 91069; 54797; 75202; 75230; 75231;
 75232; 75233; 75234; 75235; 75236; 75237; 75238; 75239;
 75240; 75241; 75242; 75243; 75244; 75245; 75246; 75247;
 75248; 75249; 75250; 75251; 75252; 75253; 75254; 75255;
 75256; 75257; 75258; 88569; 90520; 91975; 89452; 89453;
 89454; 92126; 89167; 20203; 20204; 22060; 22588; 23234;
 93623; 94250; 92772; 93093; 92436; 75145; 75150; 75155;
 75160; 75165; 75137; 91068; 54409; 75138; 75166; 75167;
 75168; 75169; 75170; 75171; 75172; 75173; 75174; 75175;
 75176; 75177; 75178; 75179; 75180; 75181; 75182; 75183;
 75184; 75185; 75186; 75187; 75188; 75189; 75190; 75191;
 75192; 75193; 75194; 88568; 90519; 91971; 89449; 89450;
 89451; 92125; 89166; 20017; 20018].
Definition statements := type_slice ++ CSRPortGuardWriteCones.mepc_slice ++ CSRPortGuardWriteCones.mtvec_slice ++ CSRPortGuardWriteCones.mideleg_slice ++ CSRPortGuardWriteCones.medeleg_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortGuardWriteCones.mepc_widths ++ CSRPortGuardWriteCones.mtvec_widths ++ CSRPortGuardWriteCones.mideleg_widths ++ CSRPortGuardWriteCones.medeleg_widths.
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
End CSRPortGuardWriteCertificate.

Module CSRPortGuardWriteEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortGuardWriteCertificate.type_slice CSRPortGuardWriteCertificate.leaves CSRPortGuardWriteCertificate.required CSRPortGuardWriteCertificate.positions CSRPortGuardWriteCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortGuardWriteCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortGuardWriteCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortGuardWriteCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortGuardWriteCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortGuardWriteCertificate.leaves te CSRPortGuardWriteCertificate.initial ->
 CSRPortGuardWriteCones.widths te CSRPortGuardWriteCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortGuardWriteCertificate.type_slice CSRPortGuardWriteCertificate.leaves CSRPortGuardWriteCertificate.initial Nodes CSRPortGuardWriteCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortGuardWriteCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortGuardWriteCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortGuardWriteCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortGuardWriteCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortGuardWriteCones.widths te CSRPortGuardWriteCertificate.required /\
 CSRPortGuardWriteCones.equations choices phase te s CSRPortGuardWriteCones.mepc_slice /\
 CSRPortGuardWriteCones.equations choices phase te s CSRPortGuardWriteCones.mtvec_slice /\
 CSRPortGuardWriteCones.equations choices phase te s CSRPortGuardWriteCones.mideleg_slice /\
 CSRPortGuardWriteCones.equations choices phase te s CSRPortGuardWriteCones.medeleg_slice.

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
 have All st : List.In st CSRPortGuardWriteCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortGuardWriteCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortGuardWriteCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortGuardWriteCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortGuardWriteCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortGuardWriteCertificate.initial Frame).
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
End CSRPortGuardWriteEvaluation.

Module CSRPortGuardBindings.

Definition mepc_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76688%num))).
Lemma mepc_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76583%num) 64 (76043%num) 19519 22823 mepc_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mepc_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76583%num)).
Lemma mepc_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76584%num) 64 (76043%num) 21599 22893 mepc_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mepc_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12053%num)) (@Eref VarOrder.T (12052%num))).
Lemma mepc_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11503%num) 64 (10445%num) 88905 90796 mepc_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtvec_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76692%num))).
Lemma mtvec_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76595%num) 64 (76043%num) 19515 22819 mtvec_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtvec_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76595%num)).
Lemma mtvec_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76596%num) 64 (76043%num) 21593 22887 mtvec_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mtvec_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12063%num)) (@Eref VarOrder.T (12062%num))).
Lemma mtvec_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11513%num) 64 (10445%num) 88900 90791 mtvec_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mideleg_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76680%num))).
Lemma mideleg_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76589%num) 64 (76043%num) 19640 22833 mideleg_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mideleg_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76589%num)).
Lemma mideleg_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76590%num) 64 (76043%num) 21596 22890 mideleg_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition mideleg_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12067%num)) (@Eref VarOrder.T (12066%num))).
Lemma mideleg_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11517%num) 64 (10445%num) 88898 90789 mideleg_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition medeleg_dut_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (76681%num))).
Lemma medeleg_dut_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76591%num) 64 (76043%num) 19639 22832 medeleg_dut_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition medeleg_delay_expr : fexpr VarOrder.T := (@Eref VarOrder.T (76591%num)).
Lemma medeleg_delay_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76592%num) 64 (76043%num) 21595 22889 medeleg_delay_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Definition medeleg_spec_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (10444%num)) (@Eref VarOrder.T (12069%num)) (@Eref VarOrder.T (12068%num))).
Lemma medeleg_spec_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (11519%num) 64 (10445%num) 88897 90788 medeleg_spec_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
End CSRPortGuardBindings.

Module GroupWrites.
Import CSRPortData.CSRPortData CSRPortGuardWriteCones CSRPortTrapLogic.CSRPortTrapLogic.
(* The reference effect is selected from six masked write ports by the
   generated decode tree. None means the old register value is selected. *)
Definition mepc_write (s : Store.t) : option bits :=
 let e45177 := choose s (41415%num) (Some (Store.acc (45178%num) s)) None in
 let e45176 := choose s (30706%num) e45177 None in
 let e45175 := choose s (30666%num) e45176 None in
 let e45169 := choose s (30588%num) e45175 None in
 let e45173 := choose s (29306%num) (Some (Store.acc (45174%num) s)) e45169 in
 let e45172 := choose s (28545%num) e45173 e45169 in
 let e45171 := choose s (28538%num) e45172 e45169 in
 let e45170 := choose s (28500%num) e45171 e45169 in
 let e45163 := choose s (28418%num) e45170 e45169 in
 let e45167 := choose s (27136%num) (Some (Store.acc (45168%num) s)) e45163 in
 let e45166 := choose s (26375%num) e45167 e45163 in
 let e45165 := choose s (26368%num) e45166 e45163 in
 let e45164 := choose s (26329%num) e45165 e45163 in
 let e45158 := choose s (26247%num) e45164 e45163 in
 let e45161 := choose s (24931%num) (Some (Store.acc (45162%num) s)) e45158 in
 let e45160 := choose s (24168%num) e45161 e45158 in
 let e45159 := choose s (24129%num) e45160 e45158 in
 let e45152 := choose s (24051%num) e45159 e45158 in
 let e45156 := choose s (22769%num) (Some (Store.acc (45157%num) s)) e45152 in
 let e45155 := choose s (22008%num) e45156 e45152 in
 let e45154 := choose s (22003%num) e45155 e45152 in
 let e45153 := choose s (21965%num) e45154 e45152 in
 let e45146 := choose s (21887%num) e45153 e45152 in
 let e45150 := choose s (20437%num) (Some (Store.acc (45151%num) s)) e45146 in
 let e45149 := choose s (19676%num) e45150 e45146 in
 let e45148 := choose s (19670%num) e45149 e45146 in
 let e45147 := choose s (19631%num) e45148 e45146 in
 let e45136 := choose s (19553%num) e45147 e45146 in
 let e45139 := choose s (19334%num) (Some (Store.acc (19147%num) s)) e45136 in
 let e45138 := choose s (19328%num) (Some (Store.acc (19147%num) s)) e45139 in
 let e45137 := choose s (19320%num) e45136 e45138 in
 let e45135 := choose s (19315%num) e45137 e45136 in
 let e45134 := choose s (11610%num) e45135 None in
 e45134.
Lemma mepc_paths choices phase te s prior recent :
 equations choices phase te s mepc_slice -> widths te mepc_widths ->
 TE.vtyp (76583%num) te = Fuint 64 -> TE.vtyp (76584%num) te = Fuint 64 ->
 TE.vtyp (11503%num) te = Fuint 64 ->
 related prior recent s (76583%num) (76584%num) (11503%num) (79042%num) (79041%num) ->
 aligns prior s (79042%num) (79041%num) (mepc_write s) ->
 Store.acc (10002%num) s = [::true] /\
 wire te s (12053%num) (zeros 64) /\
 wire te s (12052%num) (Store.acc (76584%num) s) /\
 wire te s (76688%num) (resolve (priority s (79042%num) (79041%num)) (Store.acc (76583%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76571 : wire te s (76583%num) (Store.acc (76583%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76572 : wire te s (76584%num) (resolve (pending prior (79042%num) (79041%num)) old) := conj Td Delay.
 have H11503 : wire te s (11503%num) old := conj Tr Ref.
 destruct T as [T9889 T].
 destruct T as [T9506 T].
 destruct T as [T8140 T].
 destruct T as [T8837 T].
 destruct T as [T76331 T].
 destruct T as [T10529 T].
 destruct T as [T12572 T].
 destruct T as [T45151 T].
 destruct T as [T45157 T].
 destruct T as [T45162 T].
 destruct T as [T45168 T].
 destruct T as [T45174 T].
 destruct T as [T45178 T].
 destruct T as [T11504 T].
 destruct T as [T19147 T].
 destruct T as [T10379 T].
 destruct T as [T79029 T].
 destruct T as [T77997 T].
 destruct E as [E76902 E].
 destruct E as [E76331 E].
 destruct E as [E8837 E].
 destruct E as [E8139 E].
 destruct E as [E8140 E].
 destruct E as [E9505 E].
 destruct E as [E9506 E].
 destruct E as [E9889 E].
 destruct E as [E45151 E].
 destruct E as [E45157 E].
 destruct E as [E45162 E].
 destruct E as [E45168 E].
 destruct E as [E45174 E].
 destruct E as [E45178 E].
 destruct E as [E11504 E].
 destruct E as [E20529 E].
 destruct E as [E45177 E].
 destruct E as [E45176 E].
 destruct E as [E45175 E].
 destruct E as [E45169 E].
 destruct E as [E45173 E].
 destruct E as [E45172 E].
 destruct E as [E45171 E].
 destruct E as [E45170 E].
 destruct E as [E45163 E].
 destruct E as [E45167 E].
 destruct E as [E45166 E].
 destruct E as [E45165 E].
 destruct E as [E45164 E].
 destruct E as [E45158 E].
 destruct E as [E45161 E].
 destruct E as [E45160 E].
 destruct E as [E45159 E].
 destruct E as [E45152 E].
 destruct E as [E45156 E].
 destruct E as [E45155 E].
 destruct E as [E45154 E].
 destruct E as [E45153 E].
 destruct E as [E45146 E].
 destruct E as [E45150 E].
 destruct E as [E45149 E].
 destruct E as [E45148 E].
 destruct E as [E45147 E].
 destruct E as [E45136 E].
 destruct E as [E19147 E].
 destruct E as [E45139 E].
 destruct E as [E45138 E].
 destruct E as [E45137 E].
 destruct E as [E45135 E].
 destruct E as [E45134 E].
 destruct E as [E13755 E].
 destruct E as [E12572 E].
 destruct E as [E10529 E].
 destruct E as [E10002 E].
 destruct E as [E13468 E].
 destruct E as [E13467 E].
 destruct E as [E12053 E].
 destruct E as [E10379 E].
 destruct E as [E12052 E].
 destruct E as [E79029 E].
 destruct E as [E77886 E].
 destruct E as [E77997 E].
 destruct E as [E77887 E].
 destruct E as [E76676 E].
 have H76902 := alias choices phase te s (76914%num) (76584%num) _ E76902 H76572.
 have H76331 := connect choices phase te s (76343%num) (76914%num) _ E76331 T76331 H76902.
 have H8837 := connect choices phase te s (8837%num) (76343%num) _ E8837 T8837 H76331.
 have H8139 := alias choices phase te s (8139%num) (8837%num) _ E8139 H8837.
 have H8140 := connect choices phase te s (8140%num) (8139%num) _ E8140 T8140 H8139.
 have H9505 := alias choices phase te s (9505%num) (8140%num) _ E9505 H8140.
 have H9506 := connect choices phase te s (9506%num) (9505%num) _ E9506 T9506 H9505.
 have H9889 := connect choices phase te s (9889%num) (9506%num) _ E9889 T9889 H9506.
 have H45151 := leaf choices phase te s (45151%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45206%num)) (@Eref VarOrder.T (45205%num))) E45151 T45151.
 have H45157 := leaf choices phase te s (45157%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45201%num)) (@Eref VarOrder.T (45200%num))) E45157 T45157.
 have H45162 := leaf choices phase te s (45162%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45196%num)) (@Eref VarOrder.T (45195%num))) E45162 T45162.
 have H45168 := leaf choices phase te s (45168%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45191%num)) (@Eref VarOrder.T (45190%num))) E45168 T45168.
 have H45174 := leaf choices phase te s (45174%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45186%num)) (@Eref VarOrder.T (45185%num))) E45174 T45174.
 have H45178 := leaf choices phase te s (45178%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45180%num)) (@Eref VarOrder.T (45179%num))) E45178 T45178.
 have H11504 := connect choices phase te s (11504%num) (11503%num) _ E11504 T11504 H11503.
 have H20529 := alias choices phase te s (20529%num) (11504%num) _ E20529 H11504.
 pose e45177 := choose s (41415%num) (Some (Store.acc (45178%num) s)) None.
 have H45177 := branch choices phase te s (45177%num) (41415%num) (45178%num) (20529%num) (Some (Store.acc (45178%num) s)) None old E45177 H45178 H20529.
 pose e45176 := choose s (30706%num) e45177 None.
 have H45176 := branch choices phase te s (45176%num) (30706%num) (45177%num) (20529%num) e45177 None old E45176 H45177 H20529.
 pose e45175 := choose s (30666%num) e45176 None.
 have H45175 := branch choices phase te s (45175%num) (30666%num) (45176%num) (20529%num) e45176 None old E45175 H45176 H20529.
 pose e45169 := choose s (30588%num) e45175 None.
 have H45169 := branch choices phase te s (45169%num) (30588%num) (45175%num) (20529%num) e45175 None old E45169 H45175 H20529.
 pose e45173 := choose s (29306%num) (Some (Store.acc (45174%num) s)) e45169.
 have H45173 := branch choices phase te s (45173%num) (29306%num) (45174%num) (45169%num) (Some (Store.acc (45174%num) s)) e45169 old E45173 H45174 H45169.
 pose e45172 := choose s (28545%num) e45173 e45169.
 have H45172 := branch choices phase te s (45172%num) (28545%num) (45173%num) (45169%num) e45173 e45169 old E45172 H45173 H45169.
 pose e45171 := choose s (28538%num) e45172 e45169.
 have H45171 := branch choices phase te s (45171%num) (28538%num) (45172%num) (45169%num) e45172 e45169 old E45171 H45172 H45169.
 pose e45170 := choose s (28500%num) e45171 e45169.
 have H45170 := branch choices phase te s (45170%num) (28500%num) (45171%num) (45169%num) e45171 e45169 old E45170 H45171 H45169.
 pose e45163 := choose s (28418%num) e45170 e45169.
 have H45163 := branch choices phase te s (45163%num) (28418%num) (45170%num) (45169%num) e45170 e45169 old E45163 H45170 H45169.
 pose e45167 := choose s (27136%num) (Some (Store.acc (45168%num) s)) e45163.
 have H45167 := branch choices phase te s (45167%num) (27136%num) (45168%num) (45163%num) (Some (Store.acc (45168%num) s)) e45163 old E45167 H45168 H45163.
 pose e45166 := choose s (26375%num) e45167 e45163.
 have H45166 := branch choices phase te s (45166%num) (26375%num) (45167%num) (45163%num) e45167 e45163 old E45166 H45167 H45163.
 pose e45165 := choose s (26368%num) e45166 e45163.
 have H45165 := branch choices phase te s (45165%num) (26368%num) (45166%num) (45163%num) e45166 e45163 old E45165 H45166 H45163.
 pose e45164 := choose s (26329%num) e45165 e45163.
 have H45164 := branch choices phase te s (45164%num) (26329%num) (45165%num) (45163%num) e45165 e45163 old E45164 H45165 H45163.
 pose e45158 := choose s (26247%num) e45164 e45163.
 have H45158 := branch choices phase te s (45158%num) (26247%num) (45164%num) (45163%num) e45164 e45163 old E45158 H45164 H45163.
 pose e45161 := choose s (24931%num) (Some (Store.acc (45162%num) s)) e45158.
 have H45161 := branch choices phase te s (45161%num) (24931%num) (45162%num) (45158%num) (Some (Store.acc (45162%num) s)) e45158 old E45161 H45162 H45158.
 pose e45160 := choose s (24168%num) e45161 e45158.
 have H45160 := branch choices phase te s (45160%num) (24168%num) (45161%num) (45158%num) e45161 e45158 old E45160 H45161 H45158.
 pose e45159 := choose s (24129%num) e45160 e45158.
 have H45159 := branch choices phase te s (45159%num) (24129%num) (45160%num) (45158%num) e45160 e45158 old E45159 H45160 H45158.
 pose e45152 := choose s (24051%num) e45159 e45158.
 have H45152 := branch choices phase te s (45152%num) (24051%num) (45159%num) (45158%num) e45159 e45158 old E45152 H45159 H45158.
 pose e45156 := choose s (22769%num) (Some (Store.acc (45157%num) s)) e45152.
 have H45156 := branch choices phase te s (45156%num) (22769%num) (45157%num) (45152%num) (Some (Store.acc (45157%num) s)) e45152 old E45156 H45157 H45152.
 pose e45155 := choose s (22008%num) e45156 e45152.
 have H45155 := branch choices phase te s (45155%num) (22008%num) (45156%num) (45152%num) e45156 e45152 old E45155 H45156 H45152.
 pose e45154 := choose s (22003%num) e45155 e45152.
 have H45154 := branch choices phase te s (45154%num) (22003%num) (45155%num) (45152%num) e45155 e45152 old E45154 H45155 H45152.
 pose e45153 := choose s (21965%num) e45154 e45152.
 have H45153 := branch choices phase te s (45153%num) (21965%num) (45154%num) (45152%num) e45154 e45152 old E45153 H45154 H45152.
 pose e45146 := choose s (21887%num) e45153 e45152.
 have H45146 := branch choices phase te s (45146%num) (21887%num) (45153%num) (45152%num) e45153 e45152 old E45146 H45153 H45152.
 pose e45150 := choose s (20437%num) (Some (Store.acc (45151%num) s)) e45146.
 have H45150 := branch choices phase te s (45150%num) (20437%num) (45151%num) (45146%num) (Some (Store.acc (45151%num) s)) e45146 old E45150 H45151 H45146.
 pose e45149 := choose s (19676%num) e45150 e45146.
 have H45149 := branch choices phase te s (45149%num) (19676%num) (45150%num) (45146%num) e45150 e45146 old E45149 H45150 H45146.
 pose e45148 := choose s (19670%num) e45149 e45146.
 have H45148 := branch choices phase te s (45148%num) (19670%num) (45149%num) (45146%num) e45149 e45146 old E45148 H45149 H45146.
 pose e45147 := choose s (19631%num) e45148 e45146.
 have H45147 := branch choices phase te s (45147%num) (19631%num) (45148%num) (45146%num) e45148 e45146 old E45147 H45148 H45146.
 pose e45136 := choose s (19553%num) e45147 e45146.
 have H45136 := branch choices phase te s (45136%num) (19553%num) (45147%num) (45146%num) e45147 e45146 old E45136 H45147 H45146.
 have H19147 := leaf choices phase te s (19147%num) (@Eref VarOrder.T (11602%num)) E19147 T19147.
 pose e45139 := choose s (19334%num) (Some (Store.acc (19147%num) s)) e45136.
 have H45139 := branch choices phase te s (45139%num) (19334%num) (19147%num) (45136%num) (Some (Store.acc (19147%num) s)) e45136 old E45139 H19147 H45136.
 pose e45138 := choose s (19328%num) (Some (Store.acc (19147%num) s)) e45139.
 have H45138 := branch choices phase te s (45138%num) (19328%num) (19147%num) (45139%num) (Some (Store.acc (19147%num) s)) e45139 old E45138 H19147 H45139.
 pose e45137 := choose s (19320%num) e45136 e45138.
 have H45137 := branch choices phase te s (45137%num) (19320%num) (45136%num) (45138%num) e45136 e45138 old E45137 H45136 H45138.
 pose e45135 := choose s (19315%num) e45137 e45136.
 have H45135 := branch choices phase te s (45135%num) (19315%num) (45137%num) (45136%num) e45137 e45136 old E45135 H45137 H45136.
 pose e45134 := choose s (11610%num) e45135 None.
 have H45134 := branch choices phase te s (45134%num) (11610%num) (45135%num) (20529%num) e45135 None old E45134 H45135 H20529.
 change (wire te s (45134%num) (resolve (mepc_write s) old)) in H45134.
 rewrite -Match in H45134.
 have H13755 := alias choices phase te s (13755%num) (45134%num) _ E13755 H45134.
 have H12572 := connect choices phase te s (12572%num) (13755%num) _ E12572 T12572 H13755.
 have H10529 := connect choices phase te s (10529%num) (12572%num) _ E10529 T10529 H12572.
 have H10002 := compare choices phase te s (10002%num) (9889%num) (10529%num) _ _ E10002 H9889 H10529 Logic.eq_refl.
 have H13468 : wire te s (13468%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13468%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13468 Logic.eq_refl.
 have H13467 := alias choices phase te s (13467%num) (13468%num) _ E13467 H13468.
 have H12053 := alias choices phase te s (12053%num) (13467%num) _ E12053 H13467.
 have H10379 := connect choices phase te s (10379%num) (9889%num) _ E10379 T10379 H9889.
 have H12052 := select choices phase te s (12052%num) (10430%num) (10379%num) (12572%num) _ _ E12052 H10379 H12572.
 have H79029 := leaf choices phase te s (79041%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79044%num)) (@Eref VarOrder.T (79043%num))) E79029 T79029.
 have H77886 := select choices phase te s (77898%num) (79042%num) (79041%num) (76583%num) _ _ E77886 H79029 H76571.
 have H77997 := leaf choices phase te s (78009%num) (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (78023%num)) (@Eref VarOrder.T (76034%num))) E77997 T77997.
 have H77887 := select choices phase te s (77899%num) (77999%num) (77898%num) (78009%num) _ _ E77887 H77886 H77997.
 have H76676 := select choices phase te s (76688%num) (77895%num) (77899%num) (77898%num) _ _ E76676 H77887 H77886.
 split; first exact H10002. split; first exact H12053. split; last first.
 { change (wire te s (76688%num) (resolve (choose s (77895%num) (choose s (77999%num) (choose s (79042%num) (Some (Store.acc (79041%num) s)) None) (Some (Store.acc (78009%num) s))) (choose s (79042%num) (Some (Store.acc (79041%num) s)) None)) (Store.acc (76583%num) s))).
   rewrite !distribute.
   exact H76676. }

 destruct H12052 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition mtvec_write (s : Store.t) : option bits :=
 let e41525 := choose s (41491%num) (Some (Store.acc (41543%num) s)) None in
 let e41524 := choose s (30706%num) e41525 None in
 let e41523 := choose s (30666%num) e41524 None in
 let e41517 := choose s (30588%num) e41523 None in
 let e41521 := choose s (29316%num) (Some (Store.acc (41522%num) s)) e41517 in
 let e41520 := choose s (28545%num) e41521 e41517 in
 let e41519 := choose s (28538%num) e41520 e41517 in
 let e41518 := choose s (28500%num) e41519 e41517 in
 let e41511 := choose s (28418%num) e41518 e41517 in
 let e41515 := choose s (27146%num) (Some (Store.acc (41516%num) s)) e41511 in
 let e41514 := choose s (26375%num) e41515 e41511 in
 let e41513 := choose s (26368%num) e41514 e41511 in
 let e41512 := choose s (26329%num) e41513 e41511 in
 let e41506 := choose s (26247%num) e41512 e41511 in
 let e41509 := choose s (24941%num) (Some (Store.acc (41510%num) s)) e41506 in
 let e41508 := choose s (24168%num) e41509 e41506 in
 let e41507 := choose s (24129%num) e41508 e41506 in
 let e41500 := choose s (24051%num) e41507 e41506 in
 let e41504 := choose s (22779%num) (Some (Store.acc (41505%num) s)) e41500 in
 let e41503 := choose s (22008%num) e41504 e41500 in
 let e41502 := choose s (22003%num) e41503 e41500 in
 let e41501 := choose s (21965%num) e41502 e41500 in
 let e41494 := choose s (21887%num) e41501 e41500 in
 let e41498 := choose s (20447%num) (Some (Store.acc (41499%num) s)) e41494 in
 let e41497 := choose s (19676%num) e41498 e41494 in
 let e41496 := choose s (19670%num) e41497 e41494 in
 let e41495 := choose s (19631%num) e41496 e41494 in
 let e41493 := choose s (19553%num) e41495 e41494 in
 let e41492 := choose s (11610%num) e41493 None in
 e41492.
Lemma mtvec_paths choices phase te s prior recent :
 equations choices phase te s mtvec_slice -> widths te mtvec_widths ->
 TE.vtyp (76595%num) te = Fuint 64 -> TE.vtyp (76596%num) te = Fuint 64 ->
 TE.vtyp (11513%num) te = Fuint 64 ->
 related prior recent s (76595%num) (76596%num) (11513%num) (79154%num) (79153%num) ->
 aligns prior s (79154%num) (79153%num) (mtvec_write s) ->
 Store.acc (10010%num) s = [::true] /\
 wire te s (12063%num) (zeros 64) /\
 wire te s (12062%num) (Store.acc (76596%num) s) /\
 wire te s (76692%num) (resolve (priority s (79154%num) (79153%num)) (Store.acc (76595%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76583 : wire te s (76595%num) (Store.acc (76595%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76584 : wire te s (76596%num) (resolve (pending prior (79154%num) (79153%num)) old) := conj Td Delay.
 have H11513 : wire te s (11513%num) old := conj Tr Ref.
 destruct T as [T9894 T].
 destruct T as [T9516 T].
 destruct T as [T8150 T].
 destruct T as [T8842 T].
 destruct T as [T76336 T].
 destruct T as [T10539 T].
 destruct T as [T12579 T].
 destruct T as [T41499 T].
 destruct T as [T41505 T].
 destruct T as [T41510 T].
 destruct T as [T41516 T].
 destruct T as [T41522 T].
 destruct T as [T41543 T].
 destruct T as [T11514 T].
 destruct T as [T10384 T].
 destruct T as [T79141 T].
 destruct E as [E76907 E].
 destruct E as [E76336 E].
 destruct E as [E8842 E].
 destruct E as [E8149 E].
 destruct E as [E8150 E].
 destruct E as [E9515 E].
 destruct E as [E9516 E].
 destruct E as [E9894 E].
 destruct E as [E41499 E].
 destruct E as [E41505 E].
 destruct E as [E41510 E].
 destruct E as [E41516 E].
 destruct E as [E41522 E].
 destruct E as [E41543 E].
 destruct E as [E11514 E].
 destruct E as [E19340 E].
 destruct E as [E41525 E].
 destruct E as [E41524 E].
 destruct E as [E41523 E].
 destruct E as [E41517 E].
 destruct E as [E41521 E].
 destruct E as [E41520 E].
 destruct E as [E41519 E].
 destruct E as [E41518 E].
 destruct E as [E41511 E].
 destruct E as [E41515 E].
 destruct E as [E41514 E].
 destruct E as [E41513 E].
 destruct E as [E41512 E].
 destruct E as [E41506 E].
 destruct E as [E41509 E].
 destruct E as [E41508 E].
 destruct E as [E41507 E].
 destruct E as [E41500 E].
 destruct E as [E41504 E].
 destruct E as [E41503 E].
 destruct E as [E41502 E].
 destruct E as [E41501 E].
 destruct E as [E41494 E].
 destruct E as [E41498 E].
 destruct E as [E41497 E].
 destruct E as [E41496 E].
 destruct E as [E41495 E].
 destruct E as [E41493 E].
 destruct E as [E41492 E].
 destruct E as [E13760 E].
 destruct E as [E12579 E].
 destruct E as [E10539 E].
 destruct E as [E10010 E].
 destruct E as [E13478 E].
 destruct E as [E13477 E].
 destruct E as [E12063 E].
 destruct E as [E10384 E].
 destruct E as [E12062 E].
 destruct E as [E79141 E].
 destruct E as [E76680 E].
 have H76907 := alias choices phase te s (76919%num) (76596%num) _ E76907 H76584.
 have H76336 := connect choices phase te s (76348%num) (76919%num) _ E76336 T76336 H76907.
 have H8842 := connect choices phase te s (8842%num) (76348%num) _ E8842 T8842 H76336.
 have H8149 := alias choices phase te s (8149%num) (8842%num) _ E8149 H8842.
 have H8150 := connect choices phase te s (8150%num) (8149%num) _ E8150 T8150 H8149.
 have H9515 := alias choices phase te s (9515%num) (8150%num) _ E9515 H8150.
 have H9516 := connect choices phase te s (9516%num) (9515%num) _ E9516 T9516 H9515.
 have H9894 := connect choices phase te s (9894%num) (9516%num) _ E9894 T9894 H9516.
 have H41499 := leaf choices phase te s (41499%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41539%num)) (@Eref VarOrder.T (41538%num))) E41499 T41499.
 have H41505 := leaf choices phase te s (41505%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41536%num)) (@Eref VarOrder.T (41535%num))) E41505 T41505.
 have H41510 := leaf choices phase te s (41510%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41533%num)) (@Eref VarOrder.T (41532%num))) E41510 T41510.
 have H41516 := leaf choices phase te s (41516%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41530%num)) (@Eref VarOrder.T (41529%num))) E41516 T41516.
 have H41522 := leaf choices phase te s (41522%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41527%num)) (@Eref VarOrder.T (41526%num))) E41522 T41522.
 have H41543 := leaf choices phase te s (41543%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (41545%num)) (@Eref VarOrder.T (41544%num))) E41543 T41543.
 have H11514 := connect choices phase te s (11514%num) (11513%num) _ E11514 T11514 H11513.
 have H19340 := alias choices phase te s (19340%num) (11514%num) _ E19340 H11514.
 pose e41525 := choose s (41491%num) (Some (Store.acc (41543%num) s)) None.
 have H41525 := branch choices phase te s (41525%num) (41491%num) (41543%num) (19340%num) (Some (Store.acc (41543%num) s)) None old E41525 H41543 H19340.
 pose e41524 := choose s (30706%num) e41525 None.
 have H41524 := branch choices phase te s (41524%num) (30706%num) (41525%num) (19340%num) e41525 None old E41524 H41525 H19340.
 pose e41523 := choose s (30666%num) e41524 None.
 have H41523 := branch choices phase te s (41523%num) (30666%num) (41524%num) (19340%num) e41524 None old E41523 H41524 H19340.
 pose e41517 := choose s (30588%num) e41523 None.
 have H41517 := branch choices phase te s (41517%num) (30588%num) (41523%num) (19340%num) e41523 None old E41517 H41523 H19340.
 pose e41521 := choose s (29316%num) (Some (Store.acc (41522%num) s)) e41517.
 have H41521 := branch choices phase te s (41521%num) (29316%num) (41522%num) (41517%num) (Some (Store.acc (41522%num) s)) e41517 old E41521 H41522 H41517.
 pose e41520 := choose s (28545%num) e41521 e41517.
 have H41520 := branch choices phase te s (41520%num) (28545%num) (41521%num) (41517%num) e41521 e41517 old E41520 H41521 H41517.
 pose e41519 := choose s (28538%num) e41520 e41517.
 have H41519 := branch choices phase te s (41519%num) (28538%num) (41520%num) (41517%num) e41520 e41517 old E41519 H41520 H41517.
 pose e41518 := choose s (28500%num) e41519 e41517.
 have H41518 := branch choices phase te s (41518%num) (28500%num) (41519%num) (41517%num) e41519 e41517 old E41518 H41519 H41517.
 pose e41511 := choose s (28418%num) e41518 e41517.
 have H41511 := branch choices phase te s (41511%num) (28418%num) (41518%num) (41517%num) e41518 e41517 old E41511 H41518 H41517.
 pose e41515 := choose s (27146%num) (Some (Store.acc (41516%num) s)) e41511.
 have H41515 := branch choices phase te s (41515%num) (27146%num) (41516%num) (41511%num) (Some (Store.acc (41516%num) s)) e41511 old E41515 H41516 H41511.
 pose e41514 := choose s (26375%num) e41515 e41511.
 have H41514 := branch choices phase te s (41514%num) (26375%num) (41515%num) (41511%num) e41515 e41511 old E41514 H41515 H41511.
 pose e41513 := choose s (26368%num) e41514 e41511.
 have H41513 := branch choices phase te s (41513%num) (26368%num) (41514%num) (41511%num) e41514 e41511 old E41513 H41514 H41511.
 pose e41512 := choose s (26329%num) e41513 e41511.
 have H41512 := branch choices phase te s (41512%num) (26329%num) (41513%num) (41511%num) e41513 e41511 old E41512 H41513 H41511.
 pose e41506 := choose s (26247%num) e41512 e41511.
 have H41506 := branch choices phase te s (41506%num) (26247%num) (41512%num) (41511%num) e41512 e41511 old E41506 H41512 H41511.
 pose e41509 := choose s (24941%num) (Some (Store.acc (41510%num) s)) e41506.
 have H41509 := branch choices phase te s (41509%num) (24941%num) (41510%num) (41506%num) (Some (Store.acc (41510%num) s)) e41506 old E41509 H41510 H41506.
 pose e41508 := choose s (24168%num) e41509 e41506.
 have H41508 := branch choices phase te s (41508%num) (24168%num) (41509%num) (41506%num) e41509 e41506 old E41508 H41509 H41506.
 pose e41507 := choose s (24129%num) e41508 e41506.
 have H41507 := branch choices phase te s (41507%num) (24129%num) (41508%num) (41506%num) e41508 e41506 old E41507 H41508 H41506.
 pose e41500 := choose s (24051%num) e41507 e41506.
 have H41500 := branch choices phase te s (41500%num) (24051%num) (41507%num) (41506%num) e41507 e41506 old E41500 H41507 H41506.
 pose e41504 := choose s (22779%num) (Some (Store.acc (41505%num) s)) e41500.
 have H41504 := branch choices phase te s (41504%num) (22779%num) (41505%num) (41500%num) (Some (Store.acc (41505%num) s)) e41500 old E41504 H41505 H41500.
 pose e41503 := choose s (22008%num) e41504 e41500.
 have H41503 := branch choices phase te s (41503%num) (22008%num) (41504%num) (41500%num) e41504 e41500 old E41503 H41504 H41500.
 pose e41502 := choose s (22003%num) e41503 e41500.
 have H41502 := branch choices phase te s (41502%num) (22003%num) (41503%num) (41500%num) e41503 e41500 old E41502 H41503 H41500.
 pose e41501 := choose s (21965%num) e41502 e41500.
 have H41501 := branch choices phase te s (41501%num) (21965%num) (41502%num) (41500%num) e41502 e41500 old E41501 H41502 H41500.
 pose e41494 := choose s (21887%num) e41501 e41500.
 have H41494 := branch choices phase te s (41494%num) (21887%num) (41501%num) (41500%num) e41501 e41500 old E41494 H41501 H41500.
 pose e41498 := choose s (20447%num) (Some (Store.acc (41499%num) s)) e41494.
 have H41498 := branch choices phase te s (41498%num) (20447%num) (41499%num) (41494%num) (Some (Store.acc (41499%num) s)) e41494 old E41498 H41499 H41494.
 pose e41497 := choose s (19676%num) e41498 e41494.
 have H41497 := branch choices phase te s (41497%num) (19676%num) (41498%num) (41494%num) e41498 e41494 old E41497 H41498 H41494.
 pose e41496 := choose s (19670%num) e41497 e41494.
 have H41496 := branch choices phase te s (41496%num) (19670%num) (41497%num) (41494%num) e41497 e41494 old E41496 H41497 H41494.
 pose e41495 := choose s (19631%num) e41496 e41494.
 have H41495 := branch choices phase te s (41495%num) (19631%num) (41496%num) (41494%num) e41496 e41494 old E41495 H41496 H41494.
 pose e41493 := choose s (19553%num) e41495 e41494.
 have H41493 := branch choices phase te s (41493%num) (19553%num) (41495%num) (41494%num) e41495 e41494 old E41493 H41495 H41494.
 pose e41492 := choose s (11610%num) e41493 None.
 have H41492 := branch choices phase te s (41492%num) (11610%num) (41493%num) (19340%num) e41493 None old E41492 H41493 H19340.
 change (wire te s (41492%num) (resolve (mtvec_write s) old)) in H41492.
 rewrite -Match in H41492.
 have H13760 := alias choices phase te s (13760%num) (41492%num) _ E13760 H41492.
 have H12579 := connect choices phase te s (12579%num) (13760%num) _ E12579 T12579 H13760.
 have H10539 := connect choices phase te s (10539%num) (12579%num) _ E10539 T10539 H12579.
 have H10010 := compare choices phase te s (10010%num) (9894%num) (10539%num) _ _ E10010 H9894 H10539 Logic.eq_refl.
 have H13478 : wire te s (13478%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13478%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13478 Logic.eq_refl.
 have H13477 := alias choices phase te s (13477%num) (13478%num) _ E13477 H13478.
 have H12063 := alias choices phase te s (12063%num) (13477%num) _ E12063 H13477.
 have H10384 := connect choices phase te s (10384%num) (9894%num) _ E10384 T10384 H9894.
 have H12062 := select choices phase te s (12062%num) (10430%num) (10384%num) (12579%num) _ _ E12062 H10384 H12579.
 have H79141 := leaf choices phase te s (79153%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79156%num)) (@Eref VarOrder.T (79155%num))) E79141 T79141.
 have H76680 := select choices phase te s (76692%num) (79154%num) (79153%num) (76595%num) _ _ E76680 H79141 H76583.
 split; first exact H10010. split; first exact H12063. split; last first.
 { change (wire te s (76692%num) (resolve (choose s (77895%num) (choose s (79154%num) (Some (Store.acc (79153%num) s)) None) (choose s (79154%num) (Some (Store.acc (79153%num) s)) None)) (Store.acc (76595%num) s))).
   rewrite !distribute.
   unfold choose. case: (active s (77895%num)); exact H76680. }

 destruct H12062 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition mideleg_write (s : Store.t) : option bits :=
 let e30746 := choose s (30712%num) (Some (Store.acc (30769%num) s)) None in
 let e30745 := choose s (30706%num) e30746 None in
 let e30744 := choose s (30666%num) e30745 None in
 let e30738 := choose s (30588%num) e30744 None in
 let e30742 := choose s (28549%num) (Some (Store.acc (30743%num) s)) e30738 in
 let e30741 := choose s (28545%num) e30742 e30738 in
 let e30740 := choose s (28538%num) e30741 e30738 in
 let e30739 := choose s (28500%num) e30740 e30738 in
 let e30732 := choose s (28418%num) e30739 e30738 in
 let e30736 := choose s (26379%num) (Some (Store.acc (30737%num) s)) e30732 in
 let e30735 := choose s (26375%num) e30736 e30732 in
 let e30734 := choose s (26368%num) e30735 e30732 in
 let e30733 := choose s (26329%num) e30734 e30732 in
 let e30727 := choose s (26247%num) e30733 e30732 in
 let e30730 := choose s (24174%num) (Some (Store.acc (30731%num) s)) e30727 in
 let e30729 := choose s (24168%num) e30730 e30727 in
 let e30728 := choose s (24129%num) e30729 e30727 in
 let e30721 := choose s (24051%num) e30728 e30727 in
 let e30725 := choose s (22012%num) (Some (Store.acc (30726%num) s)) e30721 in
 let e30724 := choose s (22008%num) e30725 e30721 in
 let e30723 := choose s (22003%num) e30724 e30721 in
 let e30722 := choose s (21965%num) e30723 e30721 in
 let e30715 := choose s (21887%num) e30722 e30721 in
 let e30719 := choose s (19680%num) (Some (Store.acc (30720%num) s)) e30715 in
 let e30718 := choose s (19676%num) e30719 e30715 in
 let e30717 := choose s (19670%num) e30718 e30715 in
 let e30716 := choose s (19631%num) e30717 e30715 in
 let e30714 := choose s (19553%num) e30716 e30715 in
 let e30713 := choose s (11610%num) e30714 None in
 e30713.
Lemma mideleg_paths choices phase te s prior recent :
 equations choices phase te s mideleg_slice -> widths te mideleg_widths ->
 TE.vtyp (76589%num) te = Fuint 64 -> TE.vtyp (76590%num) te = Fuint 64 ->
 TE.vtyp (11517%num) te = Fuint 64 ->
 related prior recent s (76589%num) (76590%num) (11517%num) (79070%num) (79069%num) ->
 aligns prior s (79070%num) (79069%num) (mideleg_write s) ->
 Store.acc (9994%num) s = [::true] /\
 wire te s (12067%num) (zeros 64) /\
 wire te s (12066%num) (Store.acc (76590%num) s) /\
 wire te s (76680%num) (resolve (priority s (79070%num) (79069%num)) (Store.acc (76589%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76577 : wire te s (76589%num) (Store.acc (76589%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76578 : wire te s (76590%num) (resolve (pending prior (79070%num) (79069%num)) old) := conj Td Delay.
 have H11517 : wire te s (11517%num) old := conj Tr Ref.
 destruct T as [T9896 T].
 destruct T as [T9520 T].
 destruct T as [T8154 T].
 destruct T as [T8844 T].
 destruct T as [T76338 T].
 destruct T as [T10517 T].
 destruct T as [T12581 T].
 destruct T as [T30720 T].
 destruct T as [T30726 T].
 destruct T as [T30731 T].
 destruct T as [T30737 T].
 destruct T as [T30743 T].
 destruct T as [T30769 T].
 destruct T as [T11518 T].
 destruct T as [T10386 T].
 destruct T as [T79057 T].
 destruct E as [E76909 E].
 destruct E as [E76338 E].
 destruct E as [E8844 E].
 destruct E as [E8153 E].
 destruct E as [E8154 E].
 destruct E as [E9519 E].
 destruct E as [E9520 E].
 destruct E as [E9896 E].
 destruct E as [E30720 E].
 destruct E as [E30726 E].
 destruct E as [E30731 E].
 destruct E as [E30737 E].
 destruct E as [E30743 E].
 destruct E as [E30769 E].
 destruct E as [E11518 E].
 destruct E as [E21020 E].
 destruct E as [E30746 E].
 destruct E as [E30745 E].
 destruct E as [E30744 E].
 destruct E as [E30738 E].
 destruct E as [E30742 E].
 destruct E as [E30741 E].
 destruct E as [E30740 E].
 destruct E as [E30739 E].
 destruct E as [E30732 E].
 destruct E as [E30736 E].
 destruct E as [E30735 E].
 destruct E as [E30734 E].
 destruct E as [E30733 E].
 destruct E as [E30727 E].
 destruct E as [E30730 E].
 destruct E as [E30729 E].
 destruct E as [E30728 E].
 destruct E as [E30721 E].
 destruct E as [E30725 E].
 destruct E as [E30724 E].
 destruct E as [E30723 E].
 destruct E as [E30722 E].
 destruct E as [E30715 E].
 destruct E as [E30719 E].
 destruct E as [E30718 E].
 destruct E as [E30717 E].
 destruct E as [E30716 E].
 destruct E as [E30714 E].
 destruct E as [E30713 E].
 destruct E as [E13762 E].
 destruct E as [E12581 E].
 destruct E as [E10517 E].
 destruct E as [E9994 E].
 destruct E as [E13482 E].
 destruct E as [E13481 E].
 destruct E as [E12067 E].
 destruct E as [E10386 E].
 destruct E as [E12066 E].
 destruct E as [E79057 E].
 destruct E as [E76668 E].
 have H76909 := alias choices phase te s (76921%num) (76590%num) _ E76909 H76578.
 have H76338 := connect choices phase te s (76350%num) (76921%num) _ E76338 T76338 H76909.
 have H8844 := connect choices phase te s (8844%num) (76350%num) _ E8844 T8844 H76338.
 have H8153 := alias choices phase te s (8153%num) (8844%num) _ E8153 H8844.
 have H8154 := connect choices phase te s (8154%num) (8153%num) _ E8154 T8154 H8153.
 have H9519 := alias choices phase te s (9519%num) (8154%num) _ E9519 H8154.
 have H9520 := connect choices phase te s (9520%num) (9519%num) _ E9520 T9520 H9519.
 have H9896 := connect choices phase te s (9896%num) (9520%num) _ E9896 T9896 H9520.
 have H30720 := leaf choices phase te s (30720%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30764%num)) (@Eref VarOrder.T (30763%num))) E30720 T30720.
 have H30726 := leaf choices phase te s (30726%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30760%num)) (@Eref VarOrder.T (30759%num))) E30726 T30726.
 have H30731 := leaf choices phase te s (30731%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30756%num)) (@Eref VarOrder.T (30755%num))) E30731 T30731.
 have H30737 := leaf choices phase te s (30737%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30752%num)) (@Eref VarOrder.T (30751%num))) E30737 T30737.
 have H30743 := leaf choices phase te s (30743%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30748%num)) (@Eref VarOrder.T (30747%num))) E30743 T30743.
 have H30769 := leaf choices phase te s (30769%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30771%num)) (@Eref VarOrder.T (30770%num))) E30769 T30769.
 have H11518 := connect choices phase te s (11518%num) (11517%num) _ E11518 T11518 H11517.
 have H21020 := alias choices phase te s (21020%num) (11518%num) _ E21020 H11518.
 pose e30746 := choose s (30712%num) (Some (Store.acc (30769%num) s)) None.
 have H30746 := branch choices phase te s (30746%num) (30712%num) (30769%num) (21020%num) (Some (Store.acc (30769%num) s)) None old E30746 H30769 H21020.
 pose e30745 := choose s (30706%num) e30746 None.
 have H30745 := branch choices phase te s (30745%num) (30706%num) (30746%num) (21020%num) e30746 None old E30745 H30746 H21020.
 pose e30744 := choose s (30666%num) e30745 None.
 have H30744 := branch choices phase te s (30744%num) (30666%num) (30745%num) (21020%num) e30745 None old E30744 H30745 H21020.
 pose e30738 := choose s (30588%num) e30744 None.
 have H30738 := branch choices phase te s (30738%num) (30588%num) (30744%num) (21020%num) e30744 None old E30738 H30744 H21020.
 pose e30742 := choose s (28549%num) (Some (Store.acc (30743%num) s)) e30738.
 have H30742 := branch choices phase te s (30742%num) (28549%num) (30743%num) (30738%num) (Some (Store.acc (30743%num) s)) e30738 old E30742 H30743 H30738.
 pose e30741 := choose s (28545%num) e30742 e30738.
 have H30741 := branch choices phase te s (30741%num) (28545%num) (30742%num) (30738%num) e30742 e30738 old E30741 H30742 H30738.
 pose e30740 := choose s (28538%num) e30741 e30738.
 have H30740 := branch choices phase te s (30740%num) (28538%num) (30741%num) (30738%num) e30741 e30738 old E30740 H30741 H30738.
 pose e30739 := choose s (28500%num) e30740 e30738.
 have H30739 := branch choices phase te s (30739%num) (28500%num) (30740%num) (30738%num) e30740 e30738 old E30739 H30740 H30738.
 pose e30732 := choose s (28418%num) e30739 e30738.
 have H30732 := branch choices phase te s (30732%num) (28418%num) (30739%num) (30738%num) e30739 e30738 old E30732 H30739 H30738.
 pose e30736 := choose s (26379%num) (Some (Store.acc (30737%num) s)) e30732.
 have H30736 := branch choices phase te s (30736%num) (26379%num) (30737%num) (30732%num) (Some (Store.acc (30737%num) s)) e30732 old E30736 H30737 H30732.
 pose e30735 := choose s (26375%num) e30736 e30732.
 have H30735 := branch choices phase te s (30735%num) (26375%num) (30736%num) (30732%num) e30736 e30732 old E30735 H30736 H30732.
 pose e30734 := choose s (26368%num) e30735 e30732.
 have H30734 := branch choices phase te s (30734%num) (26368%num) (30735%num) (30732%num) e30735 e30732 old E30734 H30735 H30732.
 pose e30733 := choose s (26329%num) e30734 e30732.
 have H30733 := branch choices phase te s (30733%num) (26329%num) (30734%num) (30732%num) e30734 e30732 old E30733 H30734 H30732.
 pose e30727 := choose s (26247%num) e30733 e30732.
 have H30727 := branch choices phase te s (30727%num) (26247%num) (30733%num) (30732%num) e30733 e30732 old E30727 H30733 H30732.
 pose e30730 := choose s (24174%num) (Some (Store.acc (30731%num) s)) e30727.
 have H30730 := branch choices phase te s (30730%num) (24174%num) (30731%num) (30727%num) (Some (Store.acc (30731%num) s)) e30727 old E30730 H30731 H30727.
 pose e30729 := choose s (24168%num) e30730 e30727.
 have H30729 := branch choices phase te s (30729%num) (24168%num) (30730%num) (30727%num) e30730 e30727 old E30729 H30730 H30727.
 pose e30728 := choose s (24129%num) e30729 e30727.
 have H30728 := branch choices phase te s (30728%num) (24129%num) (30729%num) (30727%num) e30729 e30727 old E30728 H30729 H30727.
 pose e30721 := choose s (24051%num) e30728 e30727.
 have H30721 := branch choices phase te s (30721%num) (24051%num) (30728%num) (30727%num) e30728 e30727 old E30721 H30728 H30727.
 pose e30725 := choose s (22012%num) (Some (Store.acc (30726%num) s)) e30721.
 have H30725 := branch choices phase te s (30725%num) (22012%num) (30726%num) (30721%num) (Some (Store.acc (30726%num) s)) e30721 old E30725 H30726 H30721.
 pose e30724 := choose s (22008%num) e30725 e30721.
 have H30724 := branch choices phase te s (30724%num) (22008%num) (30725%num) (30721%num) e30725 e30721 old E30724 H30725 H30721.
 pose e30723 := choose s (22003%num) e30724 e30721.
 have H30723 := branch choices phase te s (30723%num) (22003%num) (30724%num) (30721%num) e30724 e30721 old E30723 H30724 H30721.
 pose e30722 := choose s (21965%num) e30723 e30721.
 have H30722 := branch choices phase te s (30722%num) (21965%num) (30723%num) (30721%num) e30723 e30721 old E30722 H30723 H30721.
 pose e30715 := choose s (21887%num) e30722 e30721.
 have H30715 := branch choices phase te s (30715%num) (21887%num) (30722%num) (30721%num) e30722 e30721 old E30715 H30722 H30721.
 pose e30719 := choose s (19680%num) (Some (Store.acc (30720%num) s)) e30715.
 have H30719 := branch choices phase te s (30719%num) (19680%num) (30720%num) (30715%num) (Some (Store.acc (30720%num) s)) e30715 old E30719 H30720 H30715.
 pose e30718 := choose s (19676%num) e30719 e30715.
 have H30718 := branch choices phase te s (30718%num) (19676%num) (30719%num) (30715%num) e30719 e30715 old E30718 H30719 H30715.
 pose e30717 := choose s (19670%num) e30718 e30715.
 have H30717 := branch choices phase te s (30717%num) (19670%num) (30718%num) (30715%num) e30718 e30715 old E30717 H30718 H30715.
 pose e30716 := choose s (19631%num) e30717 e30715.
 have H30716 := branch choices phase te s (30716%num) (19631%num) (30717%num) (30715%num) e30717 e30715 old E30716 H30717 H30715.
 pose e30714 := choose s (19553%num) e30716 e30715.
 have H30714 := branch choices phase te s (30714%num) (19553%num) (30716%num) (30715%num) e30716 e30715 old E30714 H30716 H30715.
 pose e30713 := choose s (11610%num) e30714 None.
 have H30713 := branch choices phase te s (30713%num) (11610%num) (30714%num) (21020%num) e30714 None old E30713 H30714 H21020.
 change (wire te s (30713%num) (resolve (mideleg_write s) old)) in H30713.
 rewrite -Match in H30713.
 have H13762 := alias choices phase te s (13762%num) (30713%num) _ E13762 H30713.
 have H12581 := connect choices phase te s (12581%num) (13762%num) _ E12581 T12581 H13762.
 have H10517 := connect choices phase te s (10517%num) (12581%num) _ E10517 T10517 H12581.
 have H9994 := compare choices phase te s (9994%num) (9896%num) (10517%num) _ _ E9994 H9896 H10517 Logic.eq_refl.
 have H13482 : wire te s (13482%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13482%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13482 Logic.eq_refl.
 have H13481 := alias choices phase te s (13481%num) (13482%num) _ E13481 H13482.
 have H12067 := alias choices phase te s (12067%num) (13481%num) _ E12067 H13481.
 have H10386 := connect choices phase te s (10386%num) (9896%num) _ E10386 T10386 H9896.
 have H12066 := select choices phase te s (12066%num) (10430%num) (10386%num) (12581%num) _ _ E12066 H10386 H12581.
 have H79057 := leaf choices phase te s (79069%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79072%num)) (@Eref VarOrder.T (79071%num))) E79057 T79057.
 have H76668 := select choices phase te s (76680%num) (79070%num) (79069%num) (76589%num) _ _ E76668 H79057 H76577.
 split; first exact H9994. split; first exact H12067. split; last first.
 { change (wire te s (76680%num) (resolve (choose s (77895%num) (choose s (79070%num) (Some (Store.acc (79069%num) s)) None) (choose s (79070%num) (Some (Store.acc (79069%num) s)) None)) (Store.acc (76589%num) s))).
   rewrite !distribute.
   unfold choose. case: (active s (77895%num)); exact H76668. }

 destruct H12066 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

Definition medeleg_write (s : Store.t) : option bits :=
 let e30810 := choose s (30776%num) (Some (Store.acc (30828%num) s)) None in
 let e30809 := choose s (30706%num) e30810 None in
 let e30808 := choose s (30666%num) e30809 None in
 let e30802 := choose s (30588%num) e30808 None in
 let e30806 := choose s (28553%num) (Some (Store.acc (30807%num) s)) e30802 in
 let e30805 := choose s (28545%num) e30806 e30802 in
 let e30804 := choose s (28538%num) e30805 e30802 in
 let e30803 := choose s (28500%num) e30804 e30802 in
 let e30796 := choose s (28418%num) e30803 e30802 in
 let e30800 := choose s (26383%num) (Some (Store.acc (30801%num) s)) e30796 in
 let e30799 := choose s (26375%num) e30800 e30796 in
 let e30798 := choose s (26368%num) e30799 e30796 in
 let e30797 := choose s (26329%num) e30798 e30796 in
 let e30791 := choose s (26247%num) e30797 e30796 in
 let e30794 := choose s (24178%num) (Some (Store.acc (30795%num) s)) e30791 in
 let e30793 := choose s (24168%num) e30794 e30791 in
 let e30792 := choose s (24129%num) e30793 e30791 in
 let e30785 := choose s (24051%num) e30792 e30791 in
 let e30789 := choose s (22016%num) (Some (Store.acc (30790%num) s)) e30785 in
 let e30788 := choose s (22008%num) e30789 e30785 in
 let e30787 := choose s (22003%num) e30788 e30785 in
 let e30786 := choose s (21965%num) e30787 e30785 in
 let e30779 := choose s (21887%num) e30786 e30785 in
 let e30783 := choose s (19684%num) (Some (Store.acc (30784%num) s)) e30779 in
 let e30782 := choose s (19676%num) e30783 e30779 in
 let e30781 := choose s (19670%num) e30782 e30779 in
 let e30780 := choose s (19631%num) e30781 e30779 in
 let e30778 := choose s (19553%num) e30780 e30779 in
 let e30777 := choose s (11610%num) e30778 None in
 e30777.
Lemma medeleg_paths choices phase te s prior recent :
 equations choices phase te s medeleg_slice -> widths te medeleg_widths ->
 TE.vtyp (76591%num) te = Fuint 64 -> TE.vtyp (76592%num) te = Fuint 64 ->
 TE.vtyp (11519%num) te = Fuint 64 ->
 related prior recent s (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) ->
 aligns prior s (79208%num) (79207%num) (medeleg_write s) ->
 Store.acc (9996%num) s = [::true] /\
 wire te s (12069%num) (zeros 64) /\
 wire te s (12068%num) (Store.acc (76592%num) s) /\
 wire te s (76681%num) (resolve (priority s (79208%num) (79207%num)) (Store.acc (76591%num) s)).
Proof.
 move=> E T Tv Td Tr [old [Cold [V [Delay Ref]]]] Match.
 have H76579 : wire te s (76591%num) (Store.acc (76591%num) s).
 { split; first exact Tv. by rewrite V twice. }
 have H76580 : wire te s (76592%num) (resolve (pending prior (79208%num) (79207%num)) old) := conj Td Delay.
 have H11519 : wire te s (11519%num) old := conj Tr Ref.
 destruct T as [T9897 T].
 destruct T as [T9522 T].
 destruct T as [T8156 T].
 destruct T as [T8845 T].
 destruct T as [T76339 T].
 destruct T as [T10520 T].
 destruct T as [T12582 T].
 destruct T as [T30784 T].
 destruct T as [T30790 T].
 destruct T as [T30795 T].
 destruct T as [T30801 T].
 destruct T as [T30807 T].
 destruct T as [T30828 T].
 destruct T as [T11520 T].
 destruct T as [T10387 T].
 destruct T as [T79195 T].
 destruct E as [E76910 E].
 destruct E as [E76339 E].
 destruct E as [E8845 E].
 destruct E as [E8155 E].
 destruct E as [E8156 E].
 destruct E as [E9521 E].
 destruct E as [E9522 E].
 destruct E as [E9897 E].
 destruct E as [E30784 E].
 destruct E as [E30790 E].
 destruct E as [E30795 E].
 destruct E as [E30801 E].
 destruct E as [E30807 E].
 destruct E as [E30828 E].
 destruct E as [E11520 E].
 destruct E as [E21023 E].
 destruct E as [E30810 E].
 destruct E as [E30809 E].
 destruct E as [E30808 E].
 destruct E as [E30802 E].
 destruct E as [E30806 E].
 destruct E as [E30805 E].
 destruct E as [E30804 E].
 destruct E as [E30803 E].
 destruct E as [E30796 E].
 destruct E as [E30800 E].
 destruct E as [E30799 E].
 destruct E as [E30798 E].
 destruct E as [E30797 E].
 destruct E as [E30791 E].
 destruct E as [E30794 E].
 destruct E as [E30793 E].
 destruct E as [E30792 E].
 destruct E as [E30785 E].
 destruct E as [E30789 E].
 destruct E as [E30788 E].
 destruct E as [E30787 E].
 destruct E as [E30786 E].
 destruct E as [E30779 E].
 destruct E as [E30783 E].
 destruct E as [E30782 E].
 destruct E as [E30781 E].
 destruct E as [E30780 E].
 destruct E as [E30778 E].
 destruct E as [E30777 E].
 destruct E as [E13763 E].
 destruct E as [E12582 E].
 destruct E as [E10520 E].
 destruct E as [E9996 E].
 destruct E as [E13484 E].
 destruct E as [E13483 E].
 destruct E as [E12069 E].
 destruct E as [E10387 E].
 destruct E as [E12068 E].
 destruct E as [E79195 E].
 destruct E as [E76669 E].
 have H76910 := alias choices phase te s (76922%num) (76592%num) _ E76910 H76580.
 have H76339 := connect choices phase te s (76351%num) (76922%num) _ E76339 T76339 H76910.
 have H8845 := connect choices phase te s (8845%num) (76351%num) _ E8845 T8845 H76339.
 have H8155 := alias choices phase te s (8155%num) (8845%num) _ E8155 H8845.
 have H8156 := connect choices phase te s (8156%num) (8155%num) _ E8156 T8156 H8155.
 have H9521 := alias choices phase te s (9521%num) (8156%num) _ E9521 H8156.
 have H9522 := connect choices phase te s (9522%num) (9521%num) _ E9522 T9522 H9521.
 have H9897 := connect choices phase te s (9897%num) (9522%num) _ E9897 T9897 H9522.
 have H30784 := leaf choices phase te s (30784%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30824%num)) (@Eref VarOrder.T (30823%num))) E30784 T30784.
 have H30790 := leaf choices phase te s (30790%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30821%num)) (@Eref VarOrder.T (30820%num))) E30790 T30790.
 have H30795 := leaf choices phase te s (30795%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30818%num)) (@Eref VarOrder.T (30817%num))) E30795 T30795.
 have H30801 := leaf choices phase te s (30801%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30815%num)) (@Eref VarOrder.T (30814%num))) E30801 T30801.
 have H30807 := leaf choices phase te s (30807%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30812%num)) (@Eref VarOrder.T (30811%num))) E30807 T30807.
 have H30828 := leaf choices phase te s (30828%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (30830%num)) (@Eref VarOrder.T (30829%num))) E30828 T30828.
 have H11520 := connect choices phase te s (11520%num) (11519%num) _ E11520 T11520 H11519.
 have H21023 := alias choices phase te s (21023%num) (11520%num) _ E21023 H11520.
 pose e30810 := choose s (30776%num) (Some (Store.acc (30828%num) s)) None.
 have H30810 := branch choices phase te s (30810%num) (30776%num) (30828%num) (21023%num) (Some (Store.acc (30828%num) s)) None old E30810 H30828 H21023.
 pose e30809 := choose s (30706%num) e30810 None.
 have H30809 := branch choices phase te s (30809%num) (30706%num) (30810%num) (21023%num) e30810 None old E30809 H30810 H21023.
 pose e30808 := choose s (30666%num) e30809 None.
 have H30808 := branch choices phase te s (30808%num) (30666%num) (30809%num) (21023%num) e30809 None old E30808 H30809 H21023.
 pose e30802 := choose s (30588%num) e30808 None.
 have H30802 := branch choices phase te s (30802%num) (30588%num) (30808%num) (21023%num) e30808 None old E30802 H30808 H21023.
 pose e30806 := choose s (28553%num) (Some (Store.acc (30807%num) s)) e30802.
 have H30806 := branch choices phase te s (30806%num) (28553%num) (30807%num) (30802%num) (Some (Store.acc (30807%num) s)) e30802 old E30806 H30807 H30802.
 pose e30805 := choose s (28545%num) e30806 e30802.
 have H30805 := branch choices phase te s (30805%num) (28545%num) (30806%num) (30802%num) e30806 e30802 old E30805 H30806 H30802.
 pose e30804 := choose s (28538%num) e30805 e30802.
 have H30804 := branch choices phase te s (30804%num) (28538%num) (30805%num) (30802%num) e30805 e30802 old E30804 H30805 H30802.
 pose e30803 := choose s (28500%num) e30804 e30802.
 have H30803 := branch choices phase te s (30803%num) (28500%num) (30804%num) (30802%num) e30804 e30802 old E30803 H30804 H30802.
 pose e30796 := choose s (28418%num) e30803 e30802.
 have H30796 := branch choices phase te s (30796%num) (28418%num) (30803%num) (30802%num) e30803 e30802 old E30796 H30803 H30802.
 pose e30800 := choose s (26383%num) (Some (Store.acc (30801%num) s)) e30796.
 have H30800 := branch choices phase te s (30800%num) (26383%num) (30801%num) (30796%num) (Some (Store.acc (30801%num) s)) e30796 old E30800 H30801 H30796.
 pose e30799 := choose s (26375%num) e30800 e30796.
 have H30799 := branch choices phase te s (30799%num) (26375%num) (30800%num) (30796%num) e30800 e30796 old E30799 H30800 H30796.
 pose e30798 := choose s (26368%num) e30799 e30796.
 have H30798 := branch choices phase te s (30798%num) (26368%num) (30799%num) (30796%num) e30799 e30796 old E30798 H30799 H30796.
 pose e30797 := choose s (26329%num) e30798 e30796.
 have H30797 := branch choices phase te s (30797%num) (26329%num) (30798%num) (30796%num) e30798 e30796 old E30797 H30798 H30796.
 pose e30791 := choose s (26247%num) e30797 e30796.
 have H30791 := branch choices phase te s (30791%num) (26247%num) (30797%num) (30796%num) e30797 e30796 old E30791 H30797 H30796.
 pose e30794 := choose s (24178%num) (Some (Store.acc (30795%num) s)) e30791.
 have H30794 := branch choices phase te s (30794%num) (24178%num) (30795%num) (30791%num) (Some (Store.acc (30795%num) s)) e30791 old E30794 H30795 H30791.
 pose e30793 := choose s (24168%num) e30794 e30791.
 have H30793 := branch choices phase te s (30793%num) (24168%num) (30794%num) (30791%num) e30794 e30791 old E30793 H30794 H30791.
 pose e30792 := choose s (24129%num) e30793 e30791.
 have H30792 := branch choices phase te s (30792%num) (24129%num) (30793%num) (30791%num) e30793 e30791 old E30792 H30793 H30791.
 pose e30785 := choose s (24051%num) e30792 e30791.
 have H30785 := branch choices phase te s (30785%num) (24051%num) (30792%num) (30791%num) e30792 e30791 old E30785 H30792 H30791.
 pose e30789 := choose s (22016%num) (Some (Store.acc (30790%num) s)) e30785.
 have H30789 := branch choices phase te s (30789%num) (22016%num) (30790%num) (30785%num) (Some (Store.acc (30790%num) s)) e30785 old E30789 H30790 H30785.
 pose e30788 := choose s (22008%num) e30789 e30785.
 have H30788 := branch choices phase te s (30788%num) (22008%num) (30789%num) (30785%num) e30789 e30785 old E30788 H30789 H30785.
 pose e30787 := choose s (22003%num) e30788 e30785.
 have H30787 := branch choices phase te s (30787%num) (22003%num) (30788%num) (30785%num) e30788 e30785 old E30787 H30788 H30785.
 pose e30786 := choose s (21965%num) e30787 e30785.
 have H30786 := branch choices phase te s (30786%num) (21965%num) (30787%num) (30785%num) e30787 e30785 old E30786 H30787 H30785.
 pose e30779 := choose s (21887%num) e30786 e30785.
 have H30779 := branch choices phase te s (30779%num) (21887%num) (30786%num) (30785%num) e30786 e30785 old E30779 H30786 H30785.
 pose e30783 := choose s (19684%num) (Some (Store.acc (30784%num) s)) e30779.
 have H30783 := branch choices phase te s (30783%num) (19684%num) (30784%num) (30779%num) (Some (Store.acc (30784%num) s)) e30779 old E30783 H30784 H30779.
 pose e30782 := choose s (19676%num) e30783 e30779.
 have H30782 := branch choices phase te s (30782%num) (19676%num) (30783%num) (30779%num) e30783 e30779 old E30782 H30783 H30779.
 pose e30781 := choose s (19670%num) e30782 e30779.
 have H30781 := branch choices phase te s (30781%num) (19670%num) (30782%num) (30779%num) e30782 e30779 old E30781 H30782 H30779.
 pose e30780 := choose s (19631%num) e30781 e30779.
 have H30780 := branch choices phase te s (30780%num) (19631%num) (30781%num) (30779%num) e30781 e30779 old E30780 H30781 H30779.
 pose e30778 := choose s (19553%num) e30780 e30779.
 have H30778 := branch choices phase te s (30778%num) (19553%num) (30780%num) (30779%num) e30780 e30779 old E30778 H30780 H30779.
 pose e30777 := choose s (11610%num) e30778 None.
 have H30777 := branch choices phase te s (30777%num) (11610%num) (30778%num) (21023%num) e30778 None old E30777 H30778 H21023.
 change (wire te s (30777%num) (resolve (medeleg_write s) old)) in H30777.
 rewrite -Match in H30777.
 have H13763 := alias choices phase te s (13763%num) (30777%num) _ E13763 H30777.
 have H12582 := connect choices phase te s (12582%num) (13763%num) _ E12582 T12582 H13763.
 have H10520 := connect choices phase te s (10520%num) (12582%num) _ E10520 T10520 H12582.
 have H9996 := compare choices phase te s (9996%num) (9897%num) (10520%num) _ _ E9996 H9897 H10520 Logic.eq_refl.
 have H13484 : wire te s (13484%num) (zeros 64) := CSRZero.CSRZero.node choices phase [::] te s (13484%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13484 Logic.eq_refl.
 have H13483 := alias choices phase te s (13483%num) (13484%num) _ E13483 H13484.
 have H12069 := alias choices phase te s (12069%num) (13483%num) _ E12069 H13483.
 have H10387 := connect choices phase te s (10387%num) (9897%num) _ E10387 T10387 H9897.
 have H12068 := select choices phase te s (12068%num) (10430%num) (10387%num) (12582%num) _ _ E12068 H10387 H12582.
 have H79195 := leaf choices phase te s (79207%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79210%num)) (@Eref VarOrder.T (79209%num))) E79195 T79195.
 have H76669 := select choices phase te s (76681%num) (79208%num) (79207%num) (76591%num) _ _ E76669 H79195 H76579.
 split; first exact H9996. split; first exact H12069. split; last first.
 { change (wire te s (76681%num) (resolve (choose s (77895%num) (choose s (79208%num) (Some (Store.acc (79207%num) s)) None) (choose s (79208%num) (Some (Store.acc (79207%num) s)) None)) (Store.acc (76591%num) s))).
   rewrite !distribute.
   unfold choose. case: (active s (77895%num)); exact H76669. }

 destruct H12068 as [Ty Value]. split; first exact Ty.
 rewrite Delay twice Value. unfold choose. by case: (active s (10430%num)).
Qed.

End GroupWrites.

Module CSRPortGuardStep.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition mepc_zero (s : Store.t) :=
 Store.acc (76583%num) s = zeros 64 /\ Store.acc (76584%num) s = zeros 64 /\
 Store.acc (11503%num) s = zeros 64.

Theorem mepc_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mepc_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mepc_zero s' /\ mepc_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mepc_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mepc_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mepc_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition mtvec_zero (s : Store.t) :=
 Store.acc (76595%num) s = zeros 64 /\ Store.acc (76596%num) s = zeros 64 /\
 Store.acc (11513%num) s = zeros 64.

Theorem mtvec_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mtvec_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mtvec_zero s' /\ mtvec_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mtvec_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mtvec_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mtvec_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition mideleg_zero (s : Store.t) :=
 Store.acc (76589%num) s = zeros 64 /\ Store.acc (76590%num) s = zeros 64 /\
 Store.acc (11517%num) s = zeros 64.

Theorem mideleg_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => mideleg_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 mideleg_zero s' /\ mideleg_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mideleg_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mideleg_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.mideleg_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

Definition medeleg_zero (s : Store.t) :=
 Store.acc (76591%num) s = zeros 64 /\ Store.acc (76592%num) s = zeros 64 /\
 Store.acc (11519%num) s = zeros 64.

Theorem medeleg_initialize choices phase previous te s rs s' rs' :
 (match previous with None => True | Some p => medeleg_zero (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts previous te s rs = Some (s',rs') ->
 medeleg_zero s' /\ medeleg_zero rs'.
Proof.
 move=> Prev Init.
 have A := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.medeleg_dut_binding.
 have B0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.medeleg_delay_binding.
 have C0 := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ previous te s rs s' rs' _ _ _ _ _ _ CSRPortGuardBindings.medeleg_spec_binding.
 destruct previous.
 - destruct Prev as [P1 [P2 P3]].
   have [X X'] := A P1 Init. have [Y Y'] := B0 P2 Init. have [Z0 Z'] := C0 P3 Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
 - have [X X'] := A I Init. have [Y Y'] := B0 I Init. have [Z0 Z'] := C0 I Init.
   exact (conj (conj X (conj Y Z0)) (conj X' (conj Y' Z'))).
Qed.

End CSRPortGuardStep.
Module CSRPortGuardHistory.
Definition ids s := CSRPortGuardStep.mepc_zero s /\ CSRPortGuardStep.mtvec_zero s /\ CSRPortGuardStep.mideleg_zero s /\ CSRPortGuardStep.medeleg_zero s.
Definition checks (s : Store.t) :=
 Store.acc (10002%num) s = [::true] /\ Store.acc (10010%num) s = [::true] /\
 Store.acc (9994%num) s = [::true] /\ Store.acc (9996%num) s = [::true].
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRPortGuardStep.mepc_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortGuardStep.mtvec_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRPortGuardStep.mideleg_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRPortGuardStep.medeleg_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

End CSRPortGuardHistory.

Module CSRPortGuardSilentHistory.
Import CSRPortData.CSRPortData CSRPortSilent.CSRPortSilent CSRPortTrapLogic.CSRPortTrapLogic CSRPortGuardBindings GroupWrites.
(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76583%num) (76584%num) (11503%num) (79042%num) (79041%num) /\
 linked q p s (76595%num) (76596%num) (11513%num) (79154%num) (79153%num) /\
 linked q p s (76589%num) (76590%num) (11517%num) (79070%num) (79069%num) /\
 linked q p s (76591%num) (76592%num) (11519%num) (79208%num) (79207%num).
Definition matched q p s :=
 control q p s /\
 compatible q (76583%num) (79042%num) (79041%num) (mepc_write s) /\
 compatible q (76595%num) (79154%num) (79153%num) (mtvec_write s) /\
 compatible q (76589%num) (79070%num) (79069%num) (mideleg_write s) /\
 compatible q (76591%num) (79208%num) (79207%num) (medeleg_write s).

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
 CSRPortGuardHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 [A1 [A2 A3]]] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mepc_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mepc_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mepc_spec_binding Init.
 have B0 := move_link q p _ _ (76583%num) (76584%num) (11503%num) (79042%num) (79041%num) F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mtvec_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mtvec_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mtvec_spec_binding Init.
 have B1 := move_link q p _ _ (76595%num) (76596%num) (11513%num) (79154%num) (79153%num) F10 F11 F12 A1.
 have F20 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mideleg_dut_binding Init.
 have F21 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mideleg_delay_binding Init.
 have F22 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mideleg_spec_binding Init.
 have B2 := move_link q p _ _ (76589%num) (76590%num) (11517%num) (79070%num) (79069%num) F20 F21 F22 A2.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ medeleg_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ medeleg_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ medeleg_spec_binding Init.
 have B3 := move_link q p _ _ (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) F30 F31 F32 A3.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Lemma base s : CSRPortGuardHistory.ids s -> relation None None s.
Proof.
 move=> [A [B [D E]]].
 split; first exact (start_link _ _ _ _ _ _ A).
 split; first exact (start_link _ _ _ _ _ _ B).
 split; [exact (start_link _ _ _ _ _ _ D)|exact (start_link _ _ _ _ _ _ E)].
Qed.
Lemma widths_cat te xs ys :
 CSRPortGuardWriteCones.widths te (xs ++ ys) -> CSRPortGuardWriteCones.widths te xs /\ CSRPortGuardWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortGuardWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortGuardHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortGuardHistory.checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] [Control [G0 [G1 [G2 G3]]]] Run.
 have [Types Ws] := widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortGuardWriteCones.mideleg_widths _ Last.

 destruct Types as [T76571 Types].
 destruct Types as [T76572 Types].
 destruct Types as [T76583 Types].
 destruct Types as [T76584 Types].
 destruct Types as [T76577 Types].
 destruct Types as [T76578 Types].
 destruct Types as [T76579 Types].
 destruct Types as [T76580 Types].
 destruct Types as [T11503 Types].
 destruct Types as [T11513 Types].
 destruct Types as [T11517 Types].
 destruct Types as [T11519 Types].
 have A0x := move_link q p start s (76583%num) (76584%num) (11503%num) (79042%num) (79041%num)
  (Frame (76583%num) ltac:(by left))
  (Frame (76584%num) ltac:(do 1 right; by left))
  (Frame (11503%num) ltac:(do 8 right; by left))
  A0.
 have [q0 [Rel0 Eff0]] := effective q p s (76583%num) (76584%num) (11503%num) (79042%num) (79041%num) _ A0x G0.
 have [Check0 [Z0 [Sync0 Gen0]]] := mepc_paths choices phase te s q0 p E0 W0
   T76571 T76572 T11503 Rel0 Eff0.
 have A1x := move_link q p start s (76595%num) (76596%num) (11513%num) (79154%num) (79153%num)
  (Frame (76595%num) ltac:(do 2 right; by left))
  (Frame (76596%num) ltac:(do 3 right; by left))
  (Frame (11513%num) ltac:(do 9 right; by left))
  A1.
 have [q1 [Rel1 Eff1]] := effective q p s (76595%num) (76596%num) (11513%num) (79154%num) (79153%num) _ A1x G1.
 have [Check1 [Z1 [Sync1 Gen1]]] := mtvec_paths choices phase te s q1 p E1 W1
   T76583 T76584 T11513 Rel1 Eff1.
 have A2x := move_link q p start s (76589%num) (76590%num) (11517%num) (79070%num) (79069%num)
  (Frame (76589%num) ltac:(do 4 right; by left))
  (Frame (76590%num) ltac:(do 5 right; by left))
  (Frame (11517%num) ltac:(do 10 right; by left))
  A2.
 have [q2 [Rel2 Eff2]] := effective q p s (76589%num) (76590%num) (11517%num) (79070%num) (79069%num) _ A2x G2.
 have [Check2 [Z2 [Sync2 Gen2]]] := mideleg_paths choices phase te s q2 p E2 W2
   T76577 T76578 T11517 Rel2 Eff2.
 have A3x := move_link q p start s (76591%num) (76592%num) (11519%num) (79208%num) (79207%num)
  (Frame (76591%num) ltac:(do 6 right; by left))
  (Frame (76592%num) ltac:(do 7 right; by left))
  (Frame (11519%num) ltac:(do 11 right; by left))
  A3.
 have [q3 [Rel3 Eff3]] := effective q p s (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) _ A3x G3.
 have [Check3 [Z3 [Sync3 Gen3]]] := medeleg_paths choices phase te s q3 p E3 W3
   T76579 T76580 T11519 Rel3 Eff3.
 split; last exact (conj Check0 (conj Check1 (conj Check2 Check3))).
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A [B [D E]]].
   exact (conj (init_link _ _ _ _ _ _ _ A0x Reset A)
      (conj (init_link _ _ _ _ _ _ _ A1x Reset B)
      (conj (init_link _ _ _ _ _ _ _ A2x Reset D)
            (init_link _ _ _ _ _ _ _ A3x Reset E)))).
 -
   have B0 := step te q p s final (76583%num) (76584%num) (11503%num) (79042%num) (79041%num) (76688%num) (12053%num) (12052%num)
    Control A0x Z0 Sync0 Gen0
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mepc_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mepc_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mepc_spec_binding Drives Fits Logic.eq_refl).
   have B1 := step te q p s final (76595%num) (76596%num) (11513%num) (79154%num) (79153%num) (76692%num) (12063%num) (12062%num)
    Control A1x Z1 Sync1 Gen1
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mtvec_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mtvec_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mtvec_spec_binding Drives Fits Logic.eq_refl).
   have B2 := step te q p s final (76589%num) (76590%num) (11517%num) (79070%num) (79069%num) (76680%num) (12067%num) (12066%num)
    Control A2x Z2 Sync2 Gen2
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mideleg_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mideleg_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mideleg_spec_binding Drives Fits Logic.eq_refl).
   have B3 := step te q p s final (76591%num) (76592%num) (11519%num) (79208%num) (79207%num) (76681%num) (12069%num) (12068%num)
    Control A3x Z3 Sync3 Gen3
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_spec_binding Drives Fits Logic.eq_refl).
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
 have View := CSRPortGuardWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortGuardHistory.initialize choices phase None _ _ _ _ _ I Init.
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
End CSRPortGuardSilentHistory.
