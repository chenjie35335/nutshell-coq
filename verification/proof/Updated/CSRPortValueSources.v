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
Module CSRPortValueSourceCones.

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

Definition stval_slice : seq LoCircuit.LoCircuit.stmt := [::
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
 lo_module_0_stmt_74837;
 lo_module_0_stmt_74838;
 lo_module_0_stmt_74839;
 lo_module_0_stmt_74843;
 lo_module_0_stmt_74844;
 lo_module_0_stmt_74845;
 lo_module_0_stmt_74849;
 lo_module_0_stmt_74850;
 lo_module_0_stmt_74851;
 lo_module_0_stmt_74864;
 lo_module_0_stmt_74865;
 lo_module_0_stmt_74866;
 lo_module_0_stmt_74870;
 lo_module_0_stmt_74871;
 lo_module_0_stmt_74872;
 lo_module_0_stmt_74876;
 lo_module_0_stmt_74877;
 lo_module_0_stmt_74878;
 lo_module_0_stmt_74892;
 lo_module_0_stmt_74889;
 lo_module_0_stmt_74890;
 lo_module_0_stmt_74891;
 lo_module_0_stmt_74893;
 lo_module_0_stmt_74894;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_74899;
 lo_module_0_stmt_74896;
 lo_module_0_stmt_74897;
 lo_module_0_stmt_74898;
 lo_module_0_stmt_74900;
 lo_module_0_stmt_74901;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_74906;
 lo_module_0_stmt_74903;
 lo_module_0_stmt_74904;
 lo_module_0_stmt_74905;
 lo_module_0_stmt_74907;
 lo_module_0_stmt_74908;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_74913;
 lo_module_0_stmt_74910;
 lo_module_0_stmt_74911;
 lo_module_0_stmt_74912;
 lo_module_0_stmt_74914;
 lo_module_0_stmt_74915;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_74920;
 lo_module_0_stmt_74917;
 lo_module_0_stmt_74918;
 lo_module_0_stmt_74919;
 lo_module_0_stmt_74921;
 lo_module_0_stmt_74922;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_74827;
 lo_module_0_stmt_74824;
 lo_module_0_stmt_74825;
 lo_module_0_stmt_74826;
 lo_module_0_stmt_74829;
 lo_module_0_stmt_74830;
 lo_module_0_stmt_74828;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_19689;
 lo_module_0_stmt_20116;
 lo_module_0_stmt_20117;
 lo_module_0_stmt_20115;
 lo_module_0_stmt_20118;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_20434;
 lo_module_0_stmt_20428;
 lo_module_0_stmt_20422;
 lo_module_0_stmt_20427;
 lo_module_0_stmt_20433;
 lo_module_0_stmt_54787;
 lo_module_0_stmt_20114;
 lo_module_0_stmt_20113;
 lo_module_0_stmt_74888;
 lo_module_0_stmt_74895;
 lo_module_0_stmt_74902;
 lo_module_0_stmt_74909;
 lo_module_0_stmt_74916;
 lo_module_0_stmt_74822].
Definition stval_widths : seq (VarOrder.T * nat) := [::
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
 ((76557%num), 64);
 ((21035%num), 64);
 ((31095%num), 16);
 ((31094%num), 32);
 ((31091%num), 16);
 ((31090%num), 32);
 ((31087%num), 16);
 ((31086%num), 32);
 ((31069%num), 16);
 ((31068%num), 32);
 ((31065%num), 16);
 ((31064%num), 32);
 ((31061%num), 16);
 ((31060%num), 32);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((31104%num), 64);
 ((78909%num), 64);
 ((78840%num), 64);
 ((78845%num), 64);
 ((78844%num), 64);
 ((78839%num), 64);
 ((78851%num), 25);
 ((78850%num), 39);
 ((78847%num), 25);
 ((78846%num), 39);
 ((78841%num), 25);
 ((78831%num), 39)].
Definition mtval_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_63803;
 lo_module_0_stmt_63800;
 lo_module_0_stmt_63801;
 lo_module_0_stmt_63802;
 lo_module_0_stmt_63804;
 lo_module_0_stmt_63805;
 lo_module_0_stmt_55778;
 lo_module_0_stmt_63810;
 lo_module_0_stmt_63807;
 lo_module_0_stmt_63808;
 lo_module_0_stmt_63809;
 lo_module_0_stmt_63811;
 lo_module_0_stmt_63812;
 lo_module_0_stmt_56988;
 lo_module_0_stmt_63817;
 lo_module_0_stmt_63814;
 lo_module_0_stmt_63815;
 lo_module_0_stmt_63816;
 lo_module_0_stmt_63818;
 lo_module_0_stmt_63819;
 lo_module_0_stmt_56996;
 lo_module_0_stmt_63824;
 lo_module_0_stmt_63821;
 lo_module_0_stmt_63822;
 lo_module_0_stmt_63823;
 lo_module_0_stmt_63825;
 lo_module_0_stmt_63826;
 lo_module_0_stmt_58207;
 lo_module_0_stmt_63831;
 lo_module_0_stmt_63828;
 lo_module_0_stmt_63829;
 lo_module_0_stmt_63830;
 lo_module_0_stmt_63832;
 lo_module_0_stmt_63833;
 lo_module_0_stmt_59417;
 lo_module_0_stmt_63792;
 lo_module_0_stmt_63789;
 lo_module_0_stmt_63790;
 lo_module_0_stmt_63791;
 lo_module_0_stmt_63794;
 lo_module_0_stmt_63795;
 lo_module_0_stmt_63793;
 lo_module_0_stmt_28752;
 lo_module_0_stmt_32637;
 lo_module_0_stmt_32619;
 lo_module_0_stmt_32598;
 lo_module_0_stmt_32577;
 lo_module_0_stmt_32556;
 lo_module_0_stmt_32533;
 lo_module_0_stmt_32510;
 lo_module_0_stmt_32489;
 lo_module_0_stmt_63865;
 lo_module_0_stmt_63866;
 lo_module_0_stmt_63867;
 lo_module_0_stmt_63884;
 lo_module_0_stmt_63885;
 lo_module_0_stmt_63886;
 lo_module_0_stmt_20464;
 lo_module_0_stmt_20434;
 lo_module_0_stmt_20428;
 lo_module_0_stmt_20422;
 lo_module_0_stmt_20427;
 lo_module_0_stmt_20433;
 lo_module_0_stmt_19737;
 lo_module_0_stmt_20230;
 lo_module_0_stmt_20231;
 lo_module_0_stmt_20229;
 lo_module_0_stmt_20232;
 lo_module_0_stmt_19942;
 lo_module_0_stmt_37881;
 lo_module_0_stmt_20228;
 lo_module_0_stmt_20227;
 lo_module_0_stmt_63799;
 lo_module_0_stmt_63806;
 lo_module_0_stmt_63813;
 lo_module_0_stmt_63820;
 lo_module_0_stmt_63827;
 lo_module_0_stmt_63787].
Definition mtval_widths : seq (VarOrder.T * nat) := [::
 ((76567%num), 64);
 ((21500%num), 64);
 ((19671%num), 12);
 ((78886%num), 12);
 ((79007%num), 1);
 ((19145%num), 32);
 ((30765%num), 64);
 ((30761%num), 64);
 ((30757%num), 64);
 ((30753%num), 64);
 ((30749%num), 64);
 ((41229%num), 64);
 ((30773%num), 64);
 ((70297%num), 65);
 ((70313%num), 63);
 ((70332%num), 65);
 ((70350%num), 65);
 ((70368%num), 65);
 ((70388%num), 65);
 ((70408%num), 65);
 ((70426%num), 65);
 ((41162%num), 16);
 ((41161%num), 32);
 ((41142%num), 16);
 ((41141%num), 32);
 ((78815%num), 25);
 ((78809%num), 39);
 ((78840%num), 64);
 ((78845%num), 64);
 ((78844%num), 64);
 ((78839%num), 64);
 ((78851%num), 25);
 ((78850%num), 39);
 ((78847%num), 25);
 ((78846%num), 39);
 ((78841%num), 25);
 ((78831%num), 39);
 ((78909%num), 64)].
End CSRPortValueSourceCones.

Module CSRPortValueSourceCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11071%num); (11072%num); (11497%num); (11498%num); (11538%num); (11540%num); (11542%num); (11544%num);
 (11546%num); (11548%num); (11550%num); (11552%num); (11554%num); (11556%num); (11558%num); (11560%num);
 (11562%num); (11564%num); (11566%num); (11568%num); (11570%num); (11572%num); (11574%num); (11576%num);
 (11578%num); (11580%num); (11582%num); (11584%num); (11586%num); (11588%num); (11590%num); (11592%num);
 (11594%num); (11596%num); (11598%num); (11600%num); (11602%num); (11611%num); (75974%num); (75980%num);
 (76023%num); (76025%num); (76027%num); (76029%num); (76537%num); (76539%num); (76541%num); (76543%num);
 (76545%num); (76547%num); (76549%num); (76551%num); (76553%num); (76555%num); (76557%num); (76558%num);
 (76559%num); (76561%num); (76563%num); (76565%num); (76567%num); (76568%num); (76569%num); (76571%num);
 (76573%num); (76577%num); (76579%num); (76581%num); (76583%num); (76585%num); (76587%num); (76589%num);
 (76591%num); (76593%num); (76595%num); (76597%num); (76640%num); (76642%num); (76644%num); (76646%num)].
Definition regs : seq VarOrder.T := [::
 (76557%num); (76558%num); (76567%num); (76568%num); (11071%num); (11497%num)].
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
 lo_module_0_stmt_19974; lo_module_0_stmt_19975; lo_module_0_stmt_19976; lo_module_0_stmt_19977; lo_module_0_stmt_54787; lo_module_0_stmt_74837; lo_module_0_stmt_74838; lo_module_0_stmt_74843;
 lo_module_0_stmt_74844; lo_module_0_stmt_74849; lo_module_0_stmt_74850; lo_module_0_stmt_74864; lo_module_0_stmt_74865; lo_module_0_stmt_74870; lo_module_0_stmt_74871; lo_module_0_stmt_74876;
 lo_module_0_stmt_74877; lo_module_0_stmt_55776; lo_module_0_stmt_55777; lo_module_0_stmt_55778; lo_module_0_stmt_56987; lo_module_0_stmt_56988; lo_module_0_stmt_56996; lo_module_0_stmt_58205;
 lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_59416; lo_module_0_stmt_59417; lo_module_0_stmt_74828; lo_module_0_stmt_19931; lo_module_0_stmt_19919; lo_module_0_stmt_19932;
 lo_module_0_stmt_19937; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19933; lo_module_0_stmt_19938; lo_module_0_stmt_19768; lo_module_0_stmt_19769; lo_module_0_stmt_19934;
 lo_module_0_stmt_19939; lo_module_0_stmt_19922; lo_module_0_stmt_19935; lo_module_0_stmt_19940; lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19936; lo_module_0_stmt_19941;
 lo_module_0_stmt_19942; lo_module_0_stmt_20421; lo_module_0_stmt_20418; lo_module_0_stmt_20422; lo_module_0_stmt_20426; lo_module_0_stmt_20423; lo_module_0_stmt_20427; lo_module_0_stmt_20428;
 lo_module_0_stmt_20432; lo_module_0_stmt_20429; lo_module_0_stmt_20433; lo_module_0_stmt_37881; lo_module_0_stmt_63793; lo_module_0_stmt_32487; lo_module_0_stmt_26618; lo_module_0_stmt_26476;
 lo_module_0_stmt_26479; lo_module_0_stmt_26482; lo_module_0_stmt_26485; lo_module_0_stmt_26488; lo_module_0_stmt_26491; lo_module_0_stmt_26494; lo_module_0_stmt_26497; lo_module_0_stmt_26500;
 lo_module_0_stmt_26503; lo_module_0_stmt_26506; lo_module_0_stmt_26509; lo_module_0_stmt_26512; lo_module_0_stmt_26515; lo_module_0_stmt_26518; lo_module_0_stmt_26521; lo_module_0_stmt_26524;
 lo_module_0_stmt_26527; lo_module_0_stmt_26530; lo_module_0_stmt_26533; lo_module_0_stmt_26536; lo_module_0_stmt_26539; lo_module_0_stmt_26542; lo_module_0_stmt_26545; lo_module_0_stmt_26548;
 lo_module_0_stmt_26551; lo_module_0_stmt_26554; lo_module_0_stmt_26557; lo_module_0_stmt_26560; lo_module_0_stmt_26563; lo_module_0_stmt_26566; lo_module_0_stmt_26569; lo_module_0_stmt_26572;
 lo_module_0_stmt_26575; lo_module_0_stmt_26578; lo_module_0_stmt_26579; lo_module_0_stmt_26580; lo_module_0_stmt_26581; lo_module_0_stmt_26582; lo_module_0_stmt_26583; lo_module_0_stmt_26584;
 lo_module_0_stmt_26585; lo_module_0_stmt_26586; lo_module_0_stmt_26587; lo_module_0_stmt_26588; lo_module_0_stmt_26589; lo_module_0_stmt_26590; lo_module_0_stmt_26591; lo_module_0_stmt_26592;
 lo_module_0_stmt_26593; lo_module_0_stmt_26594; lo_module_0_stmt_26595; lo_module_0_stmt_26596; lo_module_0_stmt_26597; lo_module_0_stmt_26598; lo_module_0_stmt_26599; lo_module_0_stmt_26600;
 lo_module_0_stmt_26601; lo_module_0_stmt_26602; lo_module_0_stmt_26603; lo_module_0_stmt_26604; lo_module_0_stmt_26605; lo_module_0_stmt_26606; lo_module_0_stmt_26607; lo_module_0_stmt_26608;
 lo_module_0_stmt_26609; lo_module_0_stmt_26610; lo_module_0_stmt_26611; lo_module_0_stmt_26612; lo_module_0_stmt_26613; lo_module_0_stmt_26614; lo_module_0_stmt_26615; lo_module_0_stmt_26619;
 lo_module_0_stmt_26622; lo_module_0_stmt_26623; lo_module_0_stmt_26626; lo_module_0_stmt_26627; lo_module_0_stmt_26630; lo_module_0_stmt_26631; lo_module_0_stmt_26634; lo_module_0_stmt_26635;
 lo_module_0_stmt_26638; lo_module_0_stmt_26639; lo_module_0_stmt_26642; lo_module_0_stmt_26643; lo_module_0_stmt_26646; lo_module_0_stmt_26647; lo_module_0_stmt_26650; lo_module_0_stmt_26651;
 lo_module_0_stmt_26654; lo_module_0_stmt_26655; lo_module_0_stmt_26658; lo_module_0_stmt_26659; lo_module_0_stmt_26678; lo_module_0_stmt_26665; lo_module_0_stmt_26666; lo_module_0_stmt_26667;
 lo_module_0_stmt_26668; lo_module_0_stmt_26669; lo_module_0_stmt_26670; lo_module_0_stmt_26671; lo_module_0_stmt_26672; lo_module_0_stmt_26673; lo_module_0_stmt_26674; lo_module_0_stmt_26675;
 lo_module_0_stmt_26679; lo_module_0_stmt_26680; lo_module_0_stmt_26681; lo_module_0_stmt_26682; lo_module_0_stmt_26683; lo_module_0_stmt_26684; lo_module_0_stmt_26685; lo_module_0_stmt_26686;
 lo_module_0_stmt_26687; lo_module_0_stmt_26688; lo_module_0_stmt_26689; lo_module_0_stmt_26690; lo_module_0_stmt_26691; lo_module_0_stmt_26692; lo_module_0_stmt_26693; lo_module_0_stmt_26694;
 lo_module_0_stmt_26695; lo_module_0_stmt_26696; lo_module_0_stmt_26697; lo_module_0_stmt_26698; lo_module_0_stmt_26699; lo_module_0_stmt_26700; lo_module_0_stmt_26701; lo_module_0_stmt_26704;
 lo_module_0_stmt_26705; lo_module_0_stmt_26706; lo_module_0_stmt_26707; lo_module_0_stmt_26708; lo_module_0_stmt_26709; lo_module_0_stmt_26710; lo_module_0_stmt_26711; lo_module_0_stmt_26712;
 lo_module_0_stmt_26713; lo_module_0_stmt_26714; lo_module_0_stmt_26715; lo_module_0_stmt_26716; lo_module_0_stmt_26722; lo_module_0_stmt_26723; lo_module_0_stmt_26724; lo_module_0_stmt_26725;
 lo_module_0_stmt_26726; lo_module_0_stmt_26727; lo_module_0_stmt_26728; lo_module_0_stmt_26729; lo_module_0_stmt_26730; lo_module_0_stmt_26731; lo_module_0_stmt_26732; lo_module_0_stmt_26733;
 lo_module_0_stmt_26734; lo_module_0_stmt_26748; lo_module_0_stmt_26735; lo_module_0_stmt_26736; lo_module_0_stmt_26737; lo_module_0_stmt_26738; lo_module_0_stmt_26739; lo_module_0_stmt_26740;
 lo_module_0_stmt_26741; lo_module_0_stmt_26742; lo_module_0_stmt_26743; lo_module_0_stmt_26744; lo_module_0_stmt_26745; lo_module_0_stmt_26749; lo_module_0_stmt_26750; lo_module_0_stmt_26751;
 lo_module_0_stmt_26752; lo_module_0_stmt_26753; lo_module_0_stmt_26754; lo_module_0_stmt_26755; lo_module_0_stmt_26756; lo_module_0_stmt_26757; lo_module_0_stmt_26758; lo_module_0_stmt_26759;
 lo_module_0_stmt_26760; lo_module_0_stmt_26761; lo_module_0_stmt_26762; lo_module_0_stmt_26763; lo_module_0_stmt_26764; lo_module_0_stmt_26765; lo_module_0_stmt_26766; lo_module_0_stmt_26767;
 lo_module_0_stmt_26768; lo_module_0_stmt_26769; lo_module_0_stmt_26770; lo_module_0_stmt_26771; lo_module_0_stmt_26775; lo_module_0_stmt_26776; lo_module_0_stmt_26777; lo_module_0_stmt_26778;
 lo_module_0_stmt_26779; lo_module_0_stmt_26780; lo_module_0_stmt_26781; lo_module_0_stmt_26782; lo_module_0_stmt_26783; lo_module_0_stmt_26784; lo_module_0_stmt_26785; lo_module_0_stmt_26801;
 lo_module_0_stmt_26788; lo_module_0_stmt_26789; lo_module_0_stmt_26790; lo_module_0_stmt_26791; lo_module_0_stmt_26792; lo_module_0_stmt_26793; lo_module_0_stmt_26794; lo_module_0_stmt_26795;
 lo_module_0_stmt_26796; lo_module_0_stmt_26797; lo_module_0_stmt_26798; lo_module_0_stmt_26802; lo_module_0_stmt_26821; lo_module_0_stmt_26803; lo_module_0_stmt_26804; lo_module_0_stmt_26805;
 lo_module_0_stmt_26806; lo_module_0_stmt_26807; lo_module_0_stmt_26808; lo_module_0_stmt_26809; lo_module_0_stmt_26810; lo_module_0_stmt_26811; lo_module_0_stmt_26812; lo_module_0_stmt_26813;
 lo_module_0_stmt_26814; lo_module_0_stmt_26815; lo_module_0_stmt_26816; lo_module_0_stmt_26817; lo_module_0_stmt_26818; lo_module_0_stmt_26822; lo_module_0_stmt_26841; lo_module_0_stmt_26823;
 lo_module_0_stmt_26824; lo_module_0_stmt_26825; lo_module_0_stmt_26826; lo_module_0_stmt_26827; lo_module_0_stmt_26828; lo_module_0_stmt_26829; lo_module_0_stmt_26830; lo_module_0_stmt_26831;
 lo_module_0_stmt_26832; lo_module_0_stmt_26833; lo_module_0_stmt_26834; lo_module_0_stmt_26835; lo_module_0_stmt_26836; lo_module_0_stmt_26837; lo_module_0_stmt_26838; lo_module_0_stmt_26842;
 lo_module_0_stmt_26870; lo_module_0_stmt_26846; lo_module_0_stmt_26847; lo_module_0_stmt_26848; lo_module_0_stmt_26849; lo_module_0_stmt_26850; lo_module_0_stmt_26851; lo_module_0_stmt_26852;
 lo_module_0_stmt_26853; lo_module_0_stmt_26854; lo_module_0_stmt_26855; lo_module_0_stmt_26856; lo_module_0_stmt_26857; lo_module_0_stmt_26858; lo_module_0_stmt_26859; lo_module_0_stmt_26860;
 lo_module_0_stmt_26861; lo_module_0_stmt_26862; lo_module_0_stmt_26863; lo_module_0_stmt_26864; lo_module_0_stmt_26865; lo_module_0_stmt_26866; lo_module_0_stmt_26867; lo_module_0_stmt_26871;
 lo_module_0_stmt_26898; lo_module_0_stmt_26874; lo_module_0_stmt_26875; lo_module_0_stmt_26876; lo_module_0_stmt_26877; lo_module_0_stmt_26878; lo_module_0_stmt_26879; lo_module_0_stmt_26880;
 lo_module_0_stmt_26881; lo_module_0_stmt_26882; lo_module_0_stmt_26883; lo_module_0_stmt_26884; lo_module_0_stmt_26885; lo_module_0_stmt_26886; lo_module_0_stmt_26887; lo_module_0_stmt_26888;
 lo_module_0_stmt_26889; lo_module_0_stmt_26890; lo_module_0_stmt_26891; lo_module_0_stmt_26892; lo_module_0_stmt_26893; lo_module_0_stmt_26894; lo_module_0_stmt_26895; lo_module_0_stmt_26899;
 lo_module_0_stmt_26900; lo_module_0_stmt_26901; lo_module_0_stmt_26902; lo_module_0_stmt_26903; lo_module_0_stmt_26904; lo_module_0_stmt_26905; lo_module_0_stmt_26906; lo_module_0_stmt_26907;
 lo_module_0_stmt_26908; lo_module_0_stmt_26909; lo_module_0_stmt_26910; lo_module_0_stmt_26911; lo_module_0_stmt_26912; lo_module_0_stmt_26913; lo_module_0_stmt_26914; lo_module_0_stmt_26915;
 lo_module_0_stmt_26916; lo_module_0_stmt_26917; lo_module_0_stmt_26918; lo_module_0_stmt_26919; lo_module_0_stmt_26920; lo_module_0_stmt_26921; lo_module_0_stmt_26924; lo_module_0_stmt_26925;
 lo_module_0_stmt_26926; lo_module_0_stmt_26927; lo_module_0_stmt_26928; lo_module_0_stmt_26929; lo_module_0_stmt_26930; lo_module_0_stmt_26931; lo_module_0_stmt_26932; lo_module_0_stmt_26933;
 lo_module_0_stmt_26934; lo_module_0_stmt_26935; lo_module_0_stmt_26936; lo_module_0_stmt_26942; lo_module_0_stmt_26943; lo_module_0_stmt_26944; lo_module_0_stmt_26945; lo_module_0_stmt_26946;
 lo_module_0_stmt_26947; lo_module_0_stmt_26948; lo_module_0_stmt_26949; lo_module_0_stmt_26950; lo_module_0_stmt_26951; lo_module_0_stmt_26952; lo_module_0_stmt_26953; lo_module_0_stmt_26954;
 lo_module_0_stmt_26957; lo_module_0_stmt_26958; lo_module_0_stmt_26961; lo_module_0_stmt_26962; lo_module_0_stmt_26965; lo_module_0_stmt_26966; lo_module_0_stmt_26969; lo_module_0_stmt_26970;
 lo_module_0_stmt_27018; lo_module_0_stmt_26973; lo_module_0_stmt_26976; lo_module_0_stmt_26979; lo_module_0_stmt_26982; lo_module_0_stmt_26983; lo_module_0_stmt_26984; lo_module_0_stmt_26985;
 lo_module_0_stmt_26986; lo_module_0_stmt_26987; lo_module_0_stmt_26988; lo_module_0_stmt_26993; lo_module_0_stmt_26998; lo_module_0_stmt_27003; lo_module_0_stmt_27008; lo_module_0_stmt_27009;
 lo_module_0_stmt_27010; lo_module_0_stmt_27011; lo_module_0_stmt_27012; lo_module_0_stmt_27013; lo_module_0_stmt_27014; lo_module_0_stmt_27015; lo_module_0_stmt_27019; lo_module_0_stmt_27022;
 lo_module_0_stmt_27023; lo_module_0_stmt_27026; lo_module_0_stmt_27027; lo_module_0_stmt_27030; lo_module_0_stmt_27031; lo_module_0_stmt_27034; lo_module_0_stmt_27035; lo_module_0_stmt_27038;
 lo_module_0_stmt_27039; lo_module_0_stmt_27042; lo_module_0_stmt_27043; lo_module_0_stmt_27046; lo_module_0_stmt_27047; lo_module_0_stmt_27050; lo_module_0_stmt_27051; lo_module_0_stmt_27054;
 lo_module_0_stmt_27055; lo_module_0_stmt_27058; lo_module_0_stmt_27059; lo_module_0_stmt_27062; lo_module_0_stmt_27063; lo_module_0_stmt_27066; lo_module_0_stmt_27067; lo_module_0_stmt_27070;
 lo_module_0_stmt_27071; lo_module_0_stmt_27074; lo_module_0_stmt_27075; lo_module_0_stmt_27079; lo_module_0_stmt_27076; lo_module_0_stmt_27080; lo_module_0_stmt_27084; lo_module_0_stmt_27081;
 lo_module_0_stmt_27085; lo_module_0_stmt_27089; lo_module_0_stmt_27086; lo_module_0_stmt_27090; lo_module_0_stmt_27093; lo_module_0_stmt_27094; lo_module_0_stmt_27097; lo_module_0_stmt_27098;
 lo_module_0_stmt_27101; lo_module_0_stmt_27102; lo_module_0_stmt_27105; lo_module_0_stmt_27106; lo_module_0_stmt_27109; lo_module_0_stmt_27110; lo_module_0_stmt_27227; lo_module_0_stmt_27113;
 lo_module_0_stmt_27116; lo_module_0_stmt_27119; lo_module_0_stmt_27122; lo_module_0_stmt_27125; lo_module_0_stmt_27128; lo_module_0_stmt_27129; lo_module_0_stmt_27130; lo_module_0_stmt_27131;
 lo_module_0_stmt_27132; lo_module_0_stmt_27133; lo_module_0_stmt_27134; lo_module_0_stmt_27135; lo_module_0_stmt_27136; lo_module_0_stmt_27143; lo_module_0_stmt_27150; lo_module_0_stmt_27157;
 lo_module_0_stmt_27164; lo_module_0_stmt_27171; lo_module_0_stmt_27178; lo_module_0_stmt_27183; lo_module_0_stmt_27184; lo_module_0_stmt_27185; lo_module_0_stmt_27186; lo_module_0_stmt_27187;
 lo_module_0_stmt_27188; lo_module_0_stmt_27189; lo_module_0_stmt_27190; lo_module_0_stmt_27191; lo_module_0_stmt_27192; lo_module_0_stmt_27193; lo_module_0_stmt_27194; lo_module_0_stmt_27195;
 lo_module_0_stmt_27196; lo_module_0_stmt_27197; lo_module_0_stmt_27198; lo_module_0_stmt_27199; lo_module_0_stmt_27200; lo_module_0_stmt_27201; lo_module_0_stmt_27202; lo_module_0_stmt_27203;
 lo_module_0_stmt_27204; lo_module_0_stmt_27205; lo_module_0_stmt_27206; lo_module_0_stmt_27207; lo_module_0_stmt_27208; lo_module_0_stmt_27209; lo_module_0_stmt_27210; lo_module_0_stmt_27211;
 lo_module_0_stmt_27212; lo_module_0_stmt_27213; lo_module_0_stmt_27214; lo_module_0_stmt_27215; lo_module_0_stmt_27216; lo_module_0_stmt_27217; lo_module_0_stmt_27218; lo_module_0_stmt_27219;
 lo_module_0_stmt_27220; lo_module_0_stmt_27221; lo_module_0_stmt_27222; lo_module_0_stmt_27223; lo_module_0_stmt_27224; lo_module_0_stmt_27228; lo_module_0_stmt_27235; lo_module_0_stmt_27229;
 lo_module_0_stmt_27230; lo_module_0_stmt_27231; lo_module_0_stmt_27232; lo_module_0_stmt_27236; lo_module_0_stmt_27243; lo_module_0_stmt_27237; lo_module_0_stmt_27238; lo_module_0_stmt_27239;
 lo_module_0_stmt_27240; lo_module_0_stmt_27244; lo_module_0_stmt_27251; lo_module_0_stmt_27245; lo_module_0_stmt_27246; lo_module_0_stmt_27247; lo_module_0_stmt_27248; lo_module_0_stmt_27252;
 lo_module_0_stmt_27259; lo_module_0_stmt_27253; lo_module_0_stmt_27254; lo_module_0_stmt_27255; lo_module_0_stmt_27256; lo_module_0_stmt_27260; lo_module_0_stmt_27267; lo_module_0_stmt_27261;
 lo_module_0_stmt_27262; lo_module_0_stmt_27263; lo_module_0_stmt_27264; lo_module_0_stmt_27268; lo_module_0_stmt_27271; lo_module_0_stmt_27272; lo_module_0_stmt_27292; lo_module_0_stmt_27273;
 lo_module_0_stmt_27274; lo_module_0_stmt_27275; lo_module_0_stmt_27276; lo_module_0_stmt_27278; lo_module_0_stmt_27279; lo_module_0_stmt_27280; lo_module_0_stmt_27281; lo_module_0_stmt_27282;
 lo_module_0_stmt_27283; lo_module_0_stmt_27284; lo_module_0_stmt_27285; lo_module_0_stmt_27286; lo_module_0_stmt_27287; lo_module_0_stmt_27288; lo_module_0_stmt_27289; lo_module_0_stmt_27293;
 lo_module_0_stmt_27307; lo_module_0_stmt_27296; lo_module_0_stmt_27299; lo_module_0_stmt_27300; lo_module_0_stmt_27301; lo_module_0_stmt_27302; lo_module_0_stmt_27303; lo_module_0_stmt_27304;
 lo_module_0_stmt_27308; lo_module_0_stmt_27312; lo_module_0_stmt_27309; lo_module_0_stmt_27313; lo_module_0_stmt_27314; lo_module_0_stmt_27315; lo_module_0_stmt_27316; lo_module_0_stmt_27317;
 lo_module_0_stmt_27318; lo_module_0_stmt_27319; lo_module_0_stmt_27320; lo_module_0_stmt_27321; lo_module_0_stmt_27322; lo_module_0_stmt_27323; lo_module_0_stmt_27324; lo_module_0_stmt_27325;
 lo_module_0_stmt_27326; lo_module_0_stmt_27327; lo_module_0_stmt_27328; lo_module_0_stmt_27329; lo_module_0_stmt_27330; lo_module_0_stmt_27331; lo_module_0_stmt_27332; lo_module_0_stmt_27333;
 lo_module_0_stmt_27334; lo_module_0_stmt_27335; lo_module_0_stmt_27336; lo_module_0_stmt_27337; lo_module_0_stmt_27338; lo_module_0_stmt_27339; lo_module_0_stmt_27340; lo_module_0_stmt_27341;
 lo_module_0_stmt_27342; lo_module_0_stmt_27343; lo_module_0_stmt_27344; lo_module_0_stmt_27345; lo_module_0_stmt_27346; lo_module_0_stmt_27347; lo_module_0_stmt_27348; lo_module_0_stmt_27349;
 lo_module_0_stmt_27350; lo_module_0_stmt_27351; lo_module_0_stmt_27352; lo_module_0_stmt_27353; lo_module_0_stmt_27354; lo_module_0_stmt_27355; lo_module_0_stmt_27356; lo_module_0_stmt_27357;
 lo_module_0_stmt_27358; lo_module_0_stmt_27359; lo_module_0_stmt_27360; lo_module_0_stmt_27361; lo_module_0_stmt_27362; lo_module_0_stmt_27363; lo_module_0_stmt_27364; lo_module_0_stmt_27365;
 lo_module_0_stmt_27366; lo_module_0_stmt_27367; lo_module_0_stmt_27368; lo_module_0_stmt_27369; lo_module_0_stmt_27370; lo_module_0_stmt_27371; lo_module_0_stmt_27372; lo_module_0_stmt_27373;
 lo_module_0_stmt_27374; lo_module_0_stmt_27375; lo_module_0_stmt_27376; lo_module_0_stmt_27377; lo_module_0_stmt_27378; lo_module_0_stmt_27379; lo_module_0_stmt_27380; lo_module_0_stmt_27381;
 lo_module_0_stmt_32636; lo_module_0_stmt_32618; lo_module_0_stmt_32597; lo_module_0_stmt_32576; lo_module_0_stmt_32555; lo_module_0_stmt_32532; lo_module_0_stmt_32509; lo_module_0_stmt_32488;
 lo_module_0_stmt_63865; lo_module_0_stmt_63866; lo_module_0_stmt_63884; lo_module_0_stmt_63885; lo_module_0_stmt_20463; lo_module_0_stmt_20460].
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
 19974; 19975; 19976; 19977; 54787; 74837; 74838; 74843;
 74844; 74849; 74850; 74864; 74865; 74870; 74871; 74876;
 74877; 55776; 55777; 55778; 56987; 56988; 56996; 58205;
 58206; 58207; 59416; 59417; 74828; 19931; 19919; 19932;
 19937; 19920; 19921; 19933; 19938; 19768; 19769; 19934;
 19939; 19922; 19935; 19940; 19923; 19924; 19936; 19941;
 19942; 20421; 20418; 20422; 20426; 20423; 20427; 20428;
 20432; 20429; 20433; 37881; 63793; 32487; 26618; 26476;
 26479; 26482; 26485; 26488; 26491; 26494; 26497; 26500;
 26503; 26506; 26509; 26512; 26515; 26518; 26521; 26524;
 26527; 26530; 26533; 26536; 26539; 26542; 26545; 26548;
 26551; 26554; 26557; 26560; 26563; 26566; 26569; 26572;
 26575; 26578; 26579; 26580; 26581; 26582; 26583; 26584;
 26585; 26586; 26587; 26588; 26589; 26590; 26591; 26592;
 26593; 26594; 26595; 26596; 26597; 26598; 26599; 26600;
 26601; 26602; 26603; 26604; 26605; 26606; 26607; 26608;
 26609; 26610; 26611; 26612; 26613; 26614; 26615; 26619;
 26622; 26623; 26626; 26627; 26630; 26631; 26634; 26635;
 26638; 26639; 26642; 26643; 26646; 26647; 26650; 26651;
 26654; 26655; 26658; 26659; 26678; 26665; 26666; 26667;
 26668; 26669; 26670; 26671; 26672; 26673; 26674; 26675;
 26679; 26680; 26681; 26682; 26683; 26684; 26685; 26686;
 26687; 26688; 26689; 26690; 26691; 26692; 26693; 26694;
 26695; 26696; 26697; 26698; 26699; 26700; 26701; 26704;
 26705; 26706; 26707; 26708; 26709; 26710; 26711; 26712;
 26713; 26714; 26715; 26716; 26722; 26723; 26724; 26725;
 26726; 26727; 26728; 26729; 26730; 26731; 26732; 26733;
 26734; 26748; 26735; 26736; 26737; 26738; 26739; 26740;
 26741; 26742; 26743; 26744; 26745; 26749; 26750; 26751;
 26752; 26753; 26754; 26755; 26756; 26757; 26758; 26759;
 26760; 26761; 26762; 26763; 26764; 26765; 26766; 26767;
 26768; 26769; 26770; 26771; 26775; 26776; 26777; 26778;
 26779; 26780; 26781; 26782; 26783; 26784; 26785; 26801;
 26788; 26789; 26790; 26791; 26792; 26793; 26794; 26795;
 26796; 26797; 26798; 26802; 26821; 26803; 26804; 26805;
 26806; 26807; 26808; 26809; 26810; 26811; 26812; 26813;
 26814; 26815; 26816; 26817; 26818; 26822; 26841; 26823;
 26824; 26825; 26826; 26827; 26828; 26829; 26830; 26831;
 26832; 26833; 26834; 26835; 26836; 26837; 26838; 26842;
 26870; 26846; 26847; 26848; 26849; 26850; 26851; 26852;
 26853; 26854; 26855; 26856; 26857; 26858; 26859; 26860;
 26861; 26862; 26863; 26864; 26865; 26866; 26867; 26871;
 26898; 26874; 26875; 26876; 26877; 26878; 26879; 26880;
 26881; 26882; 26883; 26884; 26885; 26886; 26887; 26888;
 26889; 26890; 26891; 26892; 26893; 26894; 26895; 26899;
 26900; 26901; 26902; 26903; 26904; 26905; 26906; 26907;
 26908; 26909; 26910; 26911; 26912; 26913; 26914; 26915;
 26916; 26917; 26918; 26919; 26920; 26921; 26924; 26925;
 26926; 26927; 26928; 26929; 26930; 26931; 26932; 26933;
 26934; 26935; 26936; 26942; 26943; 26944; 26945; 26946;
 26947; 26948; 26949; 26950; 26951; 26952; 26953; 26954;
 26957; 26958; 26961; 26962; 26965; 26966; 26969; 26970;
 27018; 26973; 26976; 26979; 26982; 26983; 26984; 26985;
 26986; 26987; 26988; 26993; 26998; 27003; 27008; 27009;
 27010; 27011; 27012; 27013; 27014; 27015; 27019; 27022;
 27023; 27026; 27027; 27030; 27031; 27034; 27035; 27038;
 27039; 27042; 27043; 27046; 27047; 27050; 27051; 27054;
 27055; 27058; 27059; 27062; 27063; 27066; 27067; 27070;
 27071; 27074; 27075; 27079; 27076; 27080; 27084; 27081;
 27085; 27089; 27086; 27090; 27093; 27094; 27097; 27098;
 27101; 27102; 27105; 27106; 27109; 27110; 27227; 27113;
 27116; 27119; 27122; 27125; 27128; 27129; 27130; 27131;
 27132; 27133; 27134; 27135; 27136; 27143; 27150; 27157;
 27164; 27171; 27178; 27183; 27184; 27185; 27186; 27187;
 27188; 27189; 27190; 27191; 27192; 27193; 27194; 27195;
 27196; 27197; 27198; 27199; 27200; 27201; 27202; 27203;
 27204; 27205; 27206; 27207; 27208; 27209; 27210; 27211;
 27212; 27213; 27214; 27215; 27216; 27217; 27218; 27219;
 27220; 27221; 27222; 27223; 27224; 27228; 27235; 27229;
 27230; 27231; 27232; 27236; 27243; 27237; 27238; 27239;
 27240; 27244; 27251; 27245; 27246; 27247; 27248; 27252;
 27259; 27253; 27254; 27255; 27256; 27260; 27267; 27261;
 27262; 27263; 27264; 27268; 27271; 27272; 27292; 27273;
 27274; 27275; 27276; 27278; 27279; 27280; 27281; 27282;
 27283; 27284; 27285; 27286; 27287; 27288; 27289; 27293;
 27307; 27296; 27299; 27300; 27301; 27302; 27303; 27304;
 27308; 27312; 27309; 27313; 27314; 27315; 27316; 27317;
 27318; 27319; 27320; 27321; 27322; 27323; 27324; 27325;
 27326; 27327; 27328; 27329; 27330; 27331; 27332; 27333;
 27334; 27335; 27336; 27337; 27338; 27339; 27340; 27341;
 27342; 27343; 27344; 27345; 27346; 27347; 27348; 27349;
 27350; 27351; 27352; 27353; 27354; 27355; 27356; 27357;
 27358; 27359; 27360; 27361; 27362; 27363; 27364; 27365;
 27366; 27367; 27368; 27369; 27370; 27371; 27372; 27373;
 27374; 27375; 27376; 27377; 27378; 27379; 27380; 27381;
 32636; 32618; 32597; 32576; 32555; 32532; 32509; 32488;
 63865; 63866; 63884; 63885; 20463; 20460; 19925; 19931;
 19926; 19919; 19932; 19937; 19927; 19920; 19921; 19933;
 19938; 19928; 19768; 19769; 19934; 19939; 19929; 19922;
 19935; 19940; 19930; 19923; 19924; 19936; 19941; 19942;
 55776; 55777; 55778; 56987; 56988; 56996; 58205; 58206;
 58207; 59416; 59417; 26477; 26478; 26480; 26481; 26483;
 26484; 26486; 26487; 26489; 26490; 26492; 26493; 74837;
 74838; 74839; 74843; 74844; 74845; 74849; 74850; 74851;
 74864; 74865; 74866; 74870; 74871; 74872; 74876; 74877;
 74878; 74892; 74889; 74890; 74891; 74893; 74894; 55778;
 74899; 74896; 74897; 74898; 74900; 74901; 56988; 74906;
 74903; 74904; 74905; 74907; 74908; 56996; 74913; 74910;
 74911; 74912; 74914; 74915; 58207; 74920; 74917; 74918;
 74919; 74921; 74922; 59417; 74827; 74824; 74825; 74826;
 74829; 74830; 74828; 28752; 19689; 20116; 20117; 20115;
 20118; 19942; 20434; 20428; 20422; 20427; 20433; 54787;
 20114; 20113; 74888; 74895; 74902; 74909; 74916; 74822;
 63803; 63800; 63801; 63802; 63804; 63805; 55778; 63810;
 63807; 63808; 63809; 63811; 63812; 56988; 63817; 63814;
 63815; 63816; 63818; 63819; 56996; 63824; 63821; 63822;
 63823; 63825; 63826; 58207; 63831; 63828; 63829; 63830;
 63832; 63833; 59417; 63792; 63789; 63790; 63791; 63794;
 63795; 63793; 28752; 32637; 32619; 32598; 32577; 32556;
 32533; 32510; 32489; 63865; 63866; 63867; 63884; 63885;
 63886; 20464; 20434; 20428; 20422; 20427; 20433; 19737;
 20230; 20231; 20229; 20232; 19942; 37881; 20228; 20227;
 63799; 63806; 63813; 63820; 63827; 63787].
Definition statements := type_slice ++ CSRPortValueSourceCones.stval_slice ++ CSRPortValueSourceCones.mtval_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortValueSourceCones.stval_widths ++ CSRPortValueSourceCones.mtval_widths.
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
End CSRPortValueSourceCertificate.

Module CSRPortValueSourceEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRPortValueSourceCertificate.type_slice CSRPortValueSourceCertificate.leaves CSRPortValueSourceCertificate.required CSRPortValueSourceCertificate.positions CSRPortValueSourceCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRPortValueSourceCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRPortValueSourceCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRPortValueSourceCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueSourceCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueSourceCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRPortValueSourceCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRPortValueSourceCertificate.leaves te CSRPortValueSourceCertificate.initial ->
 CSRPortValueSourceCones.widths te CSRPortValueSourceCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRPortValueSourceCertificate.type_slice CSRPortValueSourceCertificate.leaves CSRPortValueSourceCertificate.initial Nodes CSRPortValueSourceCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRPortValueSourceCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueSourceCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueSourceCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRPortValueSourceCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRPortValueSourceCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRPortValueSourceCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRPortValueSourceCones.widths te CSRPortValueSourceCertificate.required /\
 CSRPortValueSourceCones.equations choices phase te s CSRPortValueSourceCones.stval_slice /\
 CSRPortValueSourceCones.equations choices phase te s CSRPortValueSourceCones.mtval_slice.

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
 have All st : List.In st CSRPortValueSourceCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRPortValueSourceCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRPortValueSourceCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRPortValueSourceCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRPortValueSourceCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRPortValueSourceCertificate.initial Frame).
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by left.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by right.
Qed.
Print Assumptions settled.
End CSRPortValueSourceEvaluation.
