From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel X0ConnectionEquations.
From NutUpdated Require Import CSRTypePath CSRIdCones UpdatedStatic.
Module CSRIdCertificate.
Module P := CSRTypePath.CSRTypePath.
Module C := LoCircuit.LoCircuit.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module Q := CSRIdCones.CSRIdCones.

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
 (12587%num); (12588%num); (12589%num); (12590%num); (76343%num); (76344%num); (76345%num); (76346%num);
 (76589%num); (76590%num); (76591%num); (76592%num); (76593%num); (76594%num); (76595%num); (76596%num)].
Definition regs : seq VarOrder.T := [::
 (76589%num); (76590%num); (76591%num); (76592%num); (76593%num); (76594%num); (76595%num); (76596%num);
 (11527%num); (11529%num); (11531%num); (11533%num)].
Definition type_slice : seq C.stmt := [::
 lo_module_0_stmt_55775; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328;
 lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28341; lo_module_0_stmt_28346; lo_module_0_stmt_28351; lo_module_0_stmt_28356;
 lo_module_0_stmt_28361; lo_module_0_stmt_28366; lo_module_0_stmt_28371; lo_module_0_stmt_28376; lo_module_0_stmt_28381; lo_module_0_stmt_28386; lo_module_0_stmt_28391; lo_module_0_stmt_28396;
 lo_module_0_stmt_28401; lo_module_0_stmt_28405; lo_module_0_stmt_28409; lo_module_0_stmt_28414; lo_module_0_stmt_28420; lo_module_0_stmt_28428; lo_module_0_stmt_28436; lo_module_0_stmt_28440;
 lo_module_0_stmt_28451; lo_module_0_stmt_28460; lo_module_0_stmt_28474; lo_module_0_stmt_28478; lo_module_0_stmt_28486; lo_module_0_stmt_28494; lo_module_0_stmt_28498; lo_module_0_stmt_28503;
 lo_module_0_stmt_28508; lo_module_0_stmt_28513; lo_module_0_stmt_28518; lo_module_0_stmt_28523; lo_module_0_stmt_28525; lo_module_0_stmt_28527; lo_module_0_stmt_28529; lo_module_0_stmt_28531;
 lo_module_0_stmt_28532; lo_module_0_stmt_28534; lo_module_0_stmt_28536; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28547; lo_module_0_stmt_28552;
 lo_module_0_stmt_28557; lo_module_0_stmt_28562; lo_module_0_stmt_28567; lo_module_0_stmt_28572; lo_module_0_stmt_28577; lo_module_0_stmt_28582; lo_module_0_stmt_28587; lo_module_0_stmt_28592;
 lo_module_0_stmt_28594; lo_module_0_stmt_28596; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608;
 lo_module_0_stmt_28610; lo_module_0_stmt_28611; lo_module_0_stmt_28612; lo_module_0_stmt_28613; lo_module_0_stmt_28615; lo_module_0_stmt_28617; lo_module_0_stmt_28619; lo_module_0_stmt_28621;
 lo_module_0_stmt_28623; lo_module_0_stmt_28624; lo_module_0_stmt_28625; lo_module_0_stmt_28626; lo_module_0_stmt_28627; lo_module_0_stmt_28628; lo_module_0_stmt_28629; lo_module_0_stmt_28631;
 lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28636; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639;
 lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647;
 lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655;
 lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663;
 lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671;
 lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679;
 lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687;
 lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695;
 lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703;
 lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711;
 lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719;
 lo_module_0_stmt_28720; lo_module_0_stmt_55776; lo_module_0_stmt_55777; lo_module_0_stmt_55778; lo_module_0_stmt_56986; lo_module_0_stmt_56987; lo_module_0_stmt_56988; lo_module_0_stmt_56996;
 lo_module_0_stmt_58204; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414; lo_module_0_stmt_26415;
 lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423;
 lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431;
 lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439;
 lo_module_0_stmt_26440; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727;
 lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735;
 lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743;
 lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751;
 lo_module_0_stmt_28752; lo_module_0_stmt_58205; lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_59415; lo_module_0_stmt_59416; lo_module_0_stmt_59417; lo_module_0_stmt_61261;
 lo_module_0_stmt_61197; lo_module_0_stmt_61133; lo_module_0_stmt_61069].
Definition positions : seq nat := [::
 55775; 28316; 28318; 28320; 28322; 28324; 28326; 28328;
 28330; 28332; 28334; 28336; 28341; 28346; 28351; 28356;
 28361; 28366; 28371; 28376; 28381; 28386; 28391; 28396;
 28401; 28405; 28409; 28414; 28420; 28428; 28436; 28440;
 28451; 28460; 28474; 28478; 28486; 28494; 28498; 28503;
 28508; 28513; 28518; 28523; 28525; 28527; 28529; 28531;
 28532; 28534; 28536; 28538; 28540; 28542; 28547; 28552;
 28557; 28562; 28567; 28572; 28577; 28582; 28587; 28592;
 28594; 28596; 28598; 28600; 28602; 28604; 28606; 28608;
 28610; 28611; 28612; 28613; 28615; 28617; 28619; 28621;
 28623; 28624; 28625; 28626; 28627; 28628; 28629; 28631;
 28632; 28633; 28634; 28635; 28636; 28637; 28638; 28639;
 28640; 28641; 28642; 28643; 28644; 28645; 28646; 28647;
 28648; 28649; 28650; 28651; 28652; 28653; 28654; 28655;
 28656; 28657; 28658; 28659; 28660; 28661; 28662; 28663;
 28664; 28665; 28666; 28667; 28668; 28669; 28670; 28671;
 28672; 28673; 28674; 28675; 28676; 28677; 28678; 28679;
 28680; 28681; 28682; 28683; 28684; 28685; 28686; 28687;
 28688; 28689; 28690; 28691; 28692; 28693; 28694; 28695;
 28696; 28697; 28698; 28699; 28700; 28701; 28702; 28703;
 28704; 28705; 28706; 28707; 28708; 28709; 28710; 28711;
 28712; 28713; 28714; 28715; 28716; 28717; 28718; 28719;
 28720; 55776; 55777; 55778; 56986; 56987; 56988; 56996;
 58204; 26409; 26410; 26411; 26412; 26413; 26414; 26415;
 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423;
 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431;
 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439;
 26440; 28721; 28722; 28723; 28724; 28725; 28726; 28727;
 28728; 28729; 28730; 28731; 28732; 28733; 28734; 28735;
 28736; 28737; 28738; 28739; 28740; 28741; 28742; 28743;
 28744; 28745; 28746; 28747; 28748; 28749; 28750; 28751;
 28752; 58205; 58206; 58207; 59415; 59416; 59417; 61261;
 61197; 61133; 61069; 22049; 22578; 23224; 93601; 94228;
 92750; 93071; 92414; 91046; 55109; 61268; 61269; 61270;
 61271; 61273; 61274; 61275; 61276; 61278; 61279; 61280;
 61281; 61283; 61284; 61285; 61286; 61288; 61289; 61290;
 61291; 61259; 61260; 61262; 61263; 61264; 61292; 61293;
 61294; 61295; 61296; 61297; 61298; 61299; 61300; 61301;
 61302; 61303; 61304; 61305; 61306; 61307; 61308; 61309;
 61310; 61311; 61312; 61313; 61314; 61315; 61316; 61317;
 61318; 61319; 61320; 88546; 90497; 91913; 89420; 89421;
 89422; 92103; 89144; 22048; 22577; 23223; 93600; 94227;
 92749; 93070; 92413; 91045; 55111; 61204; 61205; 61206;
 61207; 61209; 61210; 61211; 61212; 61214; 61215; 61216;
 61217; 61219; 61220; 61221; 61222; 61224; 61225; 61226;
 61227; 61195; 61196; 61198; 61199; 61200; 61228; 61229;
 61230; 61231; 61232; 61233; 61234; 61235; 61236; 61237;
 61238; 61239; 61240; 61241; 61242; 61243; 61244; 61245;
 61246; 61247; 61248; 61249; 61250; 61251; 61252; 61253;
 61254; 61255; 61256; 88545; 90496; 91909; 89417; 89418;
 89419; 92102; 89143; 22047; 22576; 23222; 93599; 94226;
 92748; 93069; 92412; 91044; 55113; 61140; 61141; 61142;
 61143; 61145; 61146; 61147; 61148; 61150; 61151; 61152;
 61153; 61155; 61156; 61157; 61158; 61160; 61161; 61162;
 61163; 61131; 61132; 61134; 61135; 61136; 61164; 61165;
 61166; 61167; 61168; 61169; 61170; 61171; 61172; 61173;
 61174; 61175; 61176; 61177; 61178; 61179; 61180; 61181;
 61182; 61183; 61184; 61185; 61186; 61187; 61188; 61189;
 61190; 61191; 61192; 88544; 90495; 91905; 89414; 89415;
 89416; 92101; 89142; 22046; 22575; 23221; 93598; 94225;
 92747; 93068; 92411; 91043; 55115; 61076; 61077; 61078;
 61079; 61081; 61082; 61083; 61084; 61086; 61087; 61088;
 61089; 61091; 61092; 61093; 61094; 61096; 61097; 61098;
 61099; 61067; 61068; 61070; 61071; 61072; 61100; 61101;
 61102; 61103; 61104; 61105; 61106; 61107; 61108; 61109;
 61110; 61111; 61112; 61113; 61114; 61115; 61116; 61117;
 61118; 61119; 61120; 61121; 61122; 61123; 61124; 61125;
 61126; 61127; 61128; 88543; 90494; 91901; 89411; 89412;
 89413; 92100; 89141].
Definition statements := type_slice ++ Q.mhartid_slice ++ Q.mimpid_slice ++ Q.marchid_slice ++ Q.mvendorid_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, if i == (11533%num) then 32 else 64)) regs.
Definition required := reg_widths ++ Q.mhartid_widths ++ Q.mimpid_widths ++ Q.marchid_widths ++ Q.mvendorid_widths.
Definition initial := C.type_env lo_module_0_ports lo_module_0_stmts.
Definition supported st := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma type_ready : P.ready leaves type_slice = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_verified : let te := P.infer initial type_slice in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_available : let ids := P.outputs leaves type_slice in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_positions : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma support : all supported statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition frames (p:seq C.stmt) :=
 all (fun i => all (X.type_node_outside i) p) leaves &&
 all (fun i => all (E.outside_targets i) p) regs.
Lemma frame_checked : frames nut_pending = true.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
End CSRIdCertificate.
