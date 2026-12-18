From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations.
From NutFixed Require Import CSRTypePath CSRIdCones UpdatedStatic.
Module CSRIdCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (8164%num); (8166%num); (8168%num); (8170%num); (8849%num); (8850%num); (8851%num); (8852%num);
 (9530%num); (9532%num); (9534%num); (9536%num); (9901%num); (9902%num); (9903%num); (9904%num);
 (10391%num); (10392%num); (10393%num); (10394%num); (10547%num); (10550%num); (10553%num); (10556%num);
 (11527%num); (11528%num); (11529%num); (11530%num); (11531%num); (11532%num); (11533%num); (11534%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (12587%num); (12588%num); (12589%num); (12590%num); (76355%num); (76356%num); (76357%num); (76358%num);
 (76601%num); (76602%num); (76603%num); (76604%num); (76605%num); (76606%num); (76607%num); (76608%num)].
Definition regs : seq VarOrder.T := [::
 (76601%num); (76602%num); (76603%num); (76604%num); (76605%num); (76606%num); (76607%num); (76608%num);
 (11527%num); (11529%num); (11531%num); (11533%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_55793; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334;
 lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357; lo_module_0_stmt_28362;
 lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392; lo_module_0_stmt_28397; lo_module_0_stmt_28402;
 lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426; lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446;
 lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484; lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509;
 lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537;
 lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558;
 lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598;
 lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612; lo_module_0_stmt_28614;
 lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28625; lo_module_0_stmt_28627;
 lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637;
 lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645;
 lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653;
 lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661;
 lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669;
 lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677;
 lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685;
 lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693;
 lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701;
 lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709;
 lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717;
 lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725;
 lo_module_0_stmt_28726; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796; lo_module_0_stmt_57004; lo_module_0_stmt_57005; lo_module_0_stmt_57006; lo_module_0_stmt_57014;
 lo_module_0_stmt_58222; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421;
 lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429;
 lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437;
 lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445;
 lo_module_0_stmt_26446; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733;
 lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741;
 lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749;
 lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754; lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757;
 lo_module_0_stmt_28758; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225; lo_module_0_stmt_59433; lo_module_0_stmt_59434; lo_module_0_stmt_59435; lo_module_0_stmt_61279;
 lo_module_0_stmt_61215; lo_module_0_stmt_61151; lo_module_0_stmt_61087].
Definition positions : seq nat := [::
 55793; 28322; 28324; 28326; 28328; 28330; 28332; 28334;
 28336; 28338; 28340; 28342; 28347; 28352; 28357; 28362;
 28367; 28372; 28377; 28382; 28387; 28392; 28397; 28402;
 28407; 28411; 28415; 28420; 28426; 28434; 28442; 28446;
 28457; 28466; 28480; 28484; 28492; 28500; 28504; 28509;
 28514; 28519; 28524; 28529; 28531; 28533; 28535; 28537;
 28538; 28540; 28542; 28544; 28546; 28548; 28553; 28558;
 28563; 28568; 28573; 28578; 28583; 28588; 28593; 28598;
 28600; 28602; 28604; 28606; 28608; 28610; 28612; 28614;
 28616; 28617; 28618; 28619; 28621; 28623; 28625; 28627;
 28629; 28630; 28631; 28632; 28633; 28634; 28635; 28637;
 28638; 28639; 28640; 28641; 28642; 28643; 28644; 28645;
 28646; 28647; 28648; 28649; 28650; 28651; 28652; 28653;
 28654; 28655; 28656; 28657; 28658; 28659; 28660; 28661;
 28662; 28663; 28664; 28665; 28666; 28667; 28668; 28669;
 28670; 28671; 28672; 28673; 28674; 28675; 28676; 28677;
 28678; 28679; 28680; 28681; 28682; 28683; 28684; 28685;
 28686; 28687; 28688; 28689; 28690; 28691; 28692; 28693;
 28694; 28695; 28696; 28697; 28698; 28699; 28700; 28701;
 28702; 28703; 28704; 28705; 28706; 28707; 28708; 28709;
 28710; 28711; 28712; 28713; 28714; 28715; 28716; 28717;
 28718; 28719; 28720; 28721; 28722; 28723; 28724; 28725;
 28726; 55794; 55795; 55796; 57004; 57005; 57006; 57014;
 58222; 26415; 26416; 26417; 26418; 26419; 26420; 26421;
 26422; 26423; 26424; 26425; 26426; 26427; 26428; 26429;
 26430; 26431; 26432; 26433; 26434; 26435; 26436; 26437;
 26438; 26439; 26440; 26441; 26442; 26443; 26444; 26445;
 26446; 28727; 28728; 28729; 28730; 28731; 28732; 28733;
 28734; 28735; 28736; 28737; 28738; 28739; 28740; 28741;
 28742; 28743; 28744; 28745; 28746; 28747; 28748; 28749;
 28750; 28751; 28752; 28753; 28754; 28755; 28756; 28757;
 28758; 58223; 58224; 58225; 59433; 59434; 59435; 61279;
 61215; 61151; 61087; 22055; 22584; 23230; 93619; 94246;
 92768; 93089; 92432; 91064; 55127; 61286; 61287; 61288;
 61289; 61291; 61292; 61293; 61294; 61296; 61297; 61298;
 61299; 61301; 61302; 61303; 61304; 61306; 61307; 61308;
 61309; 61277; 61278; 61280; 61281; 61282; 61310; 61311;
 61312; 61313; 61314; 61315; 61316; 61317; 61318; 61319;
 61320; 61321; 61322; 61323; 61324; 61325; 61326; 61327;
 61328; 61329; 61330; 61331; 61332; 61333; 61334; 61335;
 61336; 61337; 61338; 88564; 90515; 91931; 89438; 89439;
 89440; 92121; 89162; 22054; 22583; 23229; 93618; 94245;
 92767; 93088; 92431; 91063; 55129; 61222; 61223; 61224;
 61225; 61227; 61228; 61229; 61230; 61232; 61233; 61234;
 61235; 61237; 61238; 61239; 61240; 61242; 61243; 61244;
 61245; 61213; 61214; 61216; 61217; 61218; 61246; 61247;
 61248; 61249; 61250; 61251; 61252; 61253; 61254; 61255;
 61256; 61257; 61258; 61259; 61260; 61261; 61262; 61263;
 61264; 61265; 61266; 61267; 61268; 61269; 61270; 61271;
 61272; 61273; 61274; 88563; 90514; 91927; 89435; 89436;
 89437; 92120; 89161; 22053; 22582; 23228; 93617; 94244;
 92766; 93087; 92430; 91062; 55131; 61158; 61159; 61160;
 61161; 61163; 61164; 61165; 61166; 61168; 61169; 61170;
 61171; 61173; 61174; 61175; 61176; 61178; 61179; 61180;
 61181; 61149; 61150; 61152; 61153; 61154; 61182; 61183;
 61184; 61185; 61186; 61187; 61188; 61189; 61190; 61191;
 61192; 61193; 61194; 61195; 61196; 61197; 61198; 61199;
 61200; 61201; 61202; 61203; 61204; 61205; 61206; 61207;
 61208; 61209; 61210; 88562; 90513; 91923; 89432; 89433;
 89434; 92119; 89160; 22052; 22581; 23227; 93616; 94243;
 92765; 93086; 92429; 91061; 55133; 61094; 61095; 61096;
 61097; 61099; 61100; 61101; 61102; 61104; 61105; 61106;
 61107; 61109; 61110; 61111; 61112; 61114; 61115; 61116;
 61117; 61085; 61086; 61088; 61089; 61090; 61118; 61119;
 61120; 61121; 61122; 61123; 61124; 61125; 61126; 61127;
 61128; 61129; 61130; 61131; 61132; 61133; 61134; 61135;
 61136; 61137; 61138; 61139; 61140; 61141; 61142; 61143;
 61144; 61145; 61146; 88561; 90512; 91919; 89429; 89430;
 89431; 92118; 89159].
Definition statements := type_slice ++ CSRIdCones.CSRIdCones.mhartid_slice ++ CSRIdCones.CSRIdCones.mimpid_slice ++ CSRIdCones.CSRIdCones.marchid_slice ++ CSRIdCones.CSRIdCones.mvendorid_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, if i == (11533%num) then 32 else 64)) regs.
Definition required := reg_widths ++ CSRIdCones.CSRIdCones.mhartid_widths ++ CSRIdCones.CSRIdCones.mimpid_widths ++ CSRIdCones.CSRIdCones.marchid_widths ++ CSRIdCones.CSRIdCones.mvendorid_widths.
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
End CSRIdCertificate.
