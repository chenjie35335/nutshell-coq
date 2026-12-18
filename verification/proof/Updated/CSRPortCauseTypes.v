From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel X0ConnectionEquations.
From NutUpdated Require Import CSRTypePath CheckerSnapshot UpdatedStatic.
Module CSRPortCauseTypes.
Module P := CSRTypePath.CSRTypePath.
Module C := LoCircuit.LoCircuit.
Module X := X0ConnectionEquations.X0ConnectionEquations.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module E := LoFormalExecutionFacts.LoFormalExecutionFacts.
Module S := CheckerSnapshot.CheckerSnapshot.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (11074%num); (11502%num); (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num);
 (11550%num); (11552%num); (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num);
 (11566%num); (11568%num); (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num);
 (11582%num); (11584%num); (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num);
 (11598%num); (11600%num)].
Definition regs : seq VarOrder.T := [::
 (13540%num); (13754%num); (31110%num); (41337%num)].
Definition type_slice : seq C.stmt := [::
 lo_module_0_stmt_26140; lo_module_0_stmt_26143; lo_module_0_stmt_30363; lo_module_0_stmt_32255; lo_module_0_stmt_32292; lo_module_0_stmt_32320; lo_module_0_stmt_32331; lo_module_0_stmt_32338;
 lo_module_0_stmt_32344; lo_module_0_stmt_32676; lo_module_0_stmt_37125; lo_module_0_stmt_37128; lo_module_0_stmt_37134; lo_module_0_stmt_37140; lo_module_0_stmt_74749; lo_module_0_stmt_74750;
 lo_module_0_stmt_74751; lo_module_0_stmt_74752; lo_module_0_stmt_54789; lo_module_0_stmt_74754; lo_module_0_stmt_74755; lo_module_0_stmt_74756; lo_module_0_stmt_55775; lo_module_0_stmt_28316;
 lo_module_0_stmt_28318; lo_module_0_stmt_28320; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332;
 lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28341; lo_module_0_stmt_28346; lo_module_0_stmt_28351; lo_module_0_stmt_28356; lo_module_0_stmt_28361; lo_module_0_stmt_28366;
 lo_module_0_stmt_28371; lo_module_0_stmt_28376; lo_module_0_stmt_28381; lo_module_0_stmt_28386; lo_module_0_stmt_28391; lo_module_0_stmt_28396; lo_module_0_stmt_28401; lo_module_0_stmt_28405;
 lo_module_0_stmt_28409; lo_module_0_stmt_28414; lo_module_0_stmt_28420; lo_module_0_stmt_28428; lo_module_0_stmt_28436; lo_module_0_stmt_28440; lo_module_0_stmt_28451; lo_module_0_stmt_28460;
 lo_module_0_stmt_28474; lo_module_0_stmt_28478; lo_module_0_stmt_28486; lo_module_0_stmt_28494; lo_module_0_stmt_28498; lo_module_0_stmt_28503; lo_module_0_stmt_28508; lo_module_0_stmt_28513;
 lo_module_0_stmt_28518; lo_module_0_stmt_28523; lo_module_0_stmt_28525; lo_module_0_stmt_28527; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28532; lo_module_0_stmt_28534;
 lo_module_0_stmt_28536; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28547; lo_module_0_stmt_28552; lo_module_0_stmt_28557; lo_module_0_stmt_28562;
 lo_module_0_stmt_28567; lo_module_0_stmt_28572; lo_module_0_stmt_28577; lo_module_0_stmt_28582; lo_module_0_stmt_28587; lo_module_0_stmt_28592; lo_module_0_stmt_28594; lo_module_0_stmt_28596;
 lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28611;
 lo_module_0_stmt_28612; lo_module_0_stmt_28613; lo_module_0_stmt_28615; lo_module_0_stmt_28617; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28624;
 lo_module_0_stmt_28625; lo_module_0_stmt_28626; lo_module_0_stmt_28627; lo_module_0_stmt_28628; lo_module_0_stmt_28629; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633;
 lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28636; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641;
 lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649;
 lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657;
 lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665;
 lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673;
 lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681;
 lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689;
 lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697;
 lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705;
 lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713;
 lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_55776;
 lo_module_0_stmt_55777; lo_module_0_stmt_55778; lo_module_0_stmt_74757; lo_module_0_stmt_74758; lo_module_0_stmt_74759; lo_module_0_stmt_74761; lo_module_0_stmt_74762; lo_module_0_stmt_74763;
 lo_module_0_stmt_56986; lo_module_0_stmt_56987; lo_module_0_stmt_56988; lo_module_0_stmt_74764; lo_module_0_stmt_74765; lo_module_0_stmt_74766; lo_module_0_stmt_74768; lo_module_0_stmt_74769;
 lo_module_0_stmt_74770; lo_module_0_stmt_56996; lo_module_0_stmt_74771; lo_module_0_stmt_74772; lo_module_0_stmt_74773; lo_module_0_stmt_74775; lo_module_0_stmt_74776; lo_module_0_stmt_74777;
 lo_module_0_stmt_58204; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_26414; lo_module_0_stmt_26415;
 lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423;
 lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431;
 lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439;
 lo_module_0_stmt_26440; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727;
 lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735;
 lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743;
 lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751;
 lo_module_0_stmt_28752; lo_module_0_stmt_58205; lo_module_0_stmt_58206; lo_module_0_stmt_58207; lo_module_0_stmt_74778; lo_module_0_stmt_74779; lo_module_0_stmt_74780; lo_module_0_stmt_74782;
 lo_module_0_stmt_74783; lo_module_0_stmt_74784; lo_module_0_stmt_59415; lo_module_0_stmt_59416; lo_module_0_stmt_59417; lo_module_0_stmt_74785; lo_module_0_stmt_74786; lo_module_0_stmt_74787;
 lo_module_0_stmt_74739; lo_module_0_stmt_74740; lo_module_0_stmt_74741; lo_module_0_stmt_74743; lo_module_0_stmt_74742; lo_module_0_stmt_74744; lo_module_0_stmt_74745; lo_module_0_stmt_74746;
 lo_module_0_stmt_74788; lo_module_0_stmt_74789; lo_module_0_stmt_74790; lo_module_0_stmt_74791; lo_module_0_stmt_74792; lo_module_0_stmt_74793; lo_module_0_stmt_74794; lo_module_0_stmt_74795;
 lo_module_0_stmt_74796; lo_module_0_stmt_74797; lo_module_0_stmt_74798; lo_module_0_stmt_74799; lo_module_0_stmt_74800; lo_module_0_stmt_74801; lo_module_0_stmt_74802; lo_module_0_stmt_74803;
 lo_module_0_stmt_74804; lo_module_0_stmt_74805; lo_module_0_stmt_74806; lo_module_0_stmt_74807; lo_module_0_stmt_74808; lo_module_0_stmt_74809; lo_module_0_stmt_74810; lo_module_0_stmt_74811;
 lo_module_0_stmt_74812; lo_module_0_stmt_74813; lo_module_0_stmt_74814; lo_module_0_stmt_74815; lo_module_0_stmt_74816; lo_module_0_stmt_74817; lo_module_0_stmt_74818; lo_module_0_stmt_74819;
 lo_module_0_stmt_74820; lo_module_0_stmt_55097; lo_module_0_stmt_63601; lo_module_0_stmt_63602; lo_module_0_stmt_63603; lo_module_0_stmt_63604; lo_module_0_stmt_63605; lo_module_0_stmt_63606;
 lo_module_0_stmt_63608; lo_module_0_stmt_63609; lo_module_0_stmt_63610; lo_module_0_stmt_63611; lo_module_0_stmt_63612; lo_module_0_stmt_63613; lo_module_0_stmt_63615; lo_module_0_stmt_63616;
 lo_module_0_stmt_63617; lo_module_0_stmt_63618; lo_module_0_stmt_63619; lo_module_0_stmt_63620; lo_module_0_stmt_63622; lo_module_0_stmt_63623; lo_module_0_stmt_63624; lo_module_0_stmt_63625;
 lo_module_0_stmt_63626; lo_module_0_stmt_63627; lo_module_0_stmt_63629; lo_module_0_stmt_63630; lo_module_0_stmt_63631; lo_module_0_stmt_63632; lo_module_0_stmt_63633; lo_module_0_stmt_63634;
 lo_module_0_stmt_63590; lo_module_0_stmt_63591; lo_module_0_stmt_63592; lo_module_0_stmt_63594; lo_module_0_stmt_63593; lo_module_0_stmt_63595; lo_module_0_stmt_63596; lo_module_0_stmt_63597;
 lo_module_0_stmt_63635; lo_module_0_stmt_63636; lo_module_0_stmt_63637; lo_module_0_stmt_63638; lo_module_0_stmt_63639; lo_module_0_stmt_63640; lo_module_0_stmt_63641; lo_module_0_stmt_63642;
 lo_module_0_stmt_63643; lo_module_0_stmt_63644; lo_module_0_stmt_63645; lo_module_0_stmt_63646; lo_module_0_stmt_63647; lo_module_0_stmt_63648; lo_module_0_stmt_63649; lo_module_0_stmt_63650;
 lo_module_0_stmt_63651; lo_module_0_stmt_63652; lo_module_0_stmt_63653; lo_module_0_stmt_63654; lo_module_0_stmt_63655; lo_module_0_stmt_63656; lo_module_0_stmt_63657; lo_module_0_stmt_63658;
 lo_module_0_stmt_63659; lo_module_0_stmt_63660; lo_module_0_stmt_63661; lo_module_0_stmt_63662; lo_module_0_stmt_63663; lo_module_0_stmt_63664; lo_module_0_stmt_63665; lo_module_0_stmt_63666;
 lo_module_0_stmt_63667; lo_module_0_stmt_63668; lo_module_0_stmt_63669; lo_module_0_stmt_63670; lo_module_0_stmt_63671].
Definition positions : seq nat := [::
 26140; 26143; 30363; 32255; 32292; 32320; 32331; 32338;
 32344; 32676; 37125; 37128; 37134; 37140; 74749; 74750;
 74751; 74752; 54789; 74754; 74755; 74756; 55775; 28316;
 28318; 28320; 28322; 28324; 28326; 28328; 28330; 28332;
 28334; 28336; 28341; 28346; 28351; 28356; 28361; 28366;
 28371; 28376; 28381; 28386; 28391; 28396; 28401; 28405;
 28409; 28414; 28420; 28428; 28436; 28440; 28451; 28460;
 28474; 28478; 28486; 28494; 28498; 28503; 28508; 28513;
 28518; 28523; 28525; 28527; 28529; 28531; 28532; 28534;
 28536; 28538; 28540; 28542; 28547; 28552; 28557; 28562;
 28567; 28572; 28577; 28582; 28587; 28592; 28594; 28596;
 28598; 28600; 28602; 28604; 28606; 28608; 28610; 28611;
 28612; 28613; 28615; 28617; 28619; 28621; 28623; 28624;
 28625; 28626; 28627; 28628; 28629; 28631; 28632; 28633;
 28634; 28635; 28636; 28637; 28638; 28639; 28640; 28641;
 28642; 28643; 28644; 28645; 28646; 28647; 28648; 28649;
 28650; 28651; 28652; 28653; 28654; 28655; 28656; 28657;
 28658; 28659; 28660; 28661; 28662; 28663; 28664; 28665;
 28666; 28667; 28668; 28669; 28670; 28671; 28672; 28673;
 28674; 28675; 28676; 28677; 28678; 28679; 28680; 28681;
 28682; 28683; 28684; 28685; 28686; 28687; 28688; 28689;
 28690; 28691; 28692; 28693; 28694; 28695; 28696; 28697;
 28698; 28699; 28700; 28701; 28702; 28703; 28704; 28705;
 28706; 28707; 28708; 28709; 28710; 28711; 28712; 28713;
 28714; 28715; 28716; 28717; 28718; 28719; 28720; 55776;
 55777; 55778; 74757; 74758; 74759; 74761; 74762; 74763;
 56986; 56987; 56988; 74764; 74765; 74766; 74768; 74769;
 74770; 56996; 74771; 74772; 74773; 74775; 74776; 74777;
 58204; 26409; 26410; 26411; 26412; 26413; 26414; 26415;
 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423;
 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431;
 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439;
 26440; 28721; 28722; 28723; 28724; 28725; 28726; 28727;
 28728; 28729; 28730; 28731; 28732; 28733; 28734; 28735;
 28736; 28737; 28738; 28739; 28740; 28741; 28742; 28743;
 28744; 28745; 28746; 28747; 28748; 28749; 28750; 28751;
 28752; 58205; 58206; 58207; 74778; 74779; 74780; 74782;
 74783; 74784; 59415; 59416; 59417; 74785; 74786; 74787;
 74739; 74740; 74741; 74743; 74742; 74744; 74745; 74746;
 74788; 74789; 74790; 74791; 74792; 74793; 74794; 74795;
 74796; 74797; 74798; 74799; 74800; 74801; 74802; 74803;
 74804; 74805; 74806; 74807; 74808; 74809; 74810; 74811;
 74812; 74813; 74814; 74815; 74816; 74817; 74818; 74819;
 74820; 55097; 63601; 63602; 63603; 63604; 63605; 63606;
 63608; 63609; 63610; 63611; 63612; 63613; 63615; 63616;
 63617; 63618; 63619; 63620; 63622; 63623; 63624; 63625;
 63626; 63627; 63629; 63630; 63631; 63632; 63633; 63634;
 63590; 63591; 63592; 63594; 63593; 63595; 63596; 63597;
 63635; 63636; 63637; 63638; 63639; 63640; 63641; 63642;
 63643; 63644; 63645; 63646; 63647; 63648; 63649; 63650;
 63651; 63652; 63653; 63654; 63655; 63656; 63657; 63658;
 63659; 63660; 63661; 63662; 63663; 63664; 63665; 63666;
 63667; 63668; 63669; 63670; 63671].
Definition statements := type_slice.
Definition required := map (fun i => (i, 64)) regs.
Definition initial := S.base.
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
Lemma frame_checked : all (fun i => S.lookup i S.table == None) leaves = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque S.table S.base lo_module_0_stmts type_slice leaves positions.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -actual_positions.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i Hi. exact (N.all_list_member _ _ _ _ actual_bounds Hi).
Qed.
Theorem widths choices phase states state te (snapshot:S.snapshot choices phase states state te) :
 TE.vtyp (13540%num) te = Fuint 64 /\ TE.vtyp (13754%num) te = Fuint 64 /\
 TE.vtyp (31110%num) te = Fuint 64 /\ TE.vtyp (41337%num) te = Fuint 64.
Proof.
 have Nodes v e (H:List.In (@Snode VarOrder.T v e) type_slice) :=
   proj1 (S.nodes snapshot v e (member _ H)).
 have Agree : P.agrees leaves te initial.
 { move=> i M. apply (S.frame snapshot). exact (eqP (N.all_list_member _ _ _ _ frame_checked M)). }
 have Ag := P.infer_sound te type_slice leaves initial Nodes type_ready Agree.
 have Width i w : List.In (i,w) required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := N.all_list_member _ _ _ _ type_available M.
   have Verified := N.all_list_member _ _ _ _ type_verified M.
   rewrite (Ag i (P.available _ _ Av)). exact (eqP Verified). }
 split; [|split; [|split]]; apply Width; [left|right;left|do 2 right;left|do 3 right;left]; reflexivity.
Qed.
Print Assumptions widths.
End CSRPortCauseTypes.
