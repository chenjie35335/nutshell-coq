From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRTypePath.
Module CSRPortIdleTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(8409%num);(8351%num);(8367%num);(76071%num);(80174%num);(80156%num);(80153%num);(75994%num);(76041%num);(76025%num);(76022%num)].
Definition positions : seq nat := [::23030;23031;23013;23014;23015;23016;23042;23005;23006;23007;23008;23038;18305;18306;18336;18337;18429;18437;18445;18453;18462;18472;18482;17923;17924;18165;18166;18167;18168;18169;18155;18145;18146;18156;18159;18147;18148;18157;18160;18149;18150;18158;18161;18170;18171;18172;18173;18174;18175;18176;18332].
Definition ss : seq C.stmt := [::lo_module_0_stmt_23030;lo_module_0_stmt_23031;lo_module_0_stmt_23013;lo_module_0_stmt_23014;lo_module_0_stmt_23015;lo_module_0_stmt_23016;lo_module_0_stmt_23042;lo_module_0_stmt_23005;lo_module_0_stmt_23006;lo_module_0_stmt_23007;lo_module_0_stmt_23008;lo_module_0_stmt_23038;lo_module_0_stmt_18305;lo_module_0_stmt_18306;lo_module_0_stmt_18336;lo_module_0_stmt_18337;lo_module_0_stmt_18429;lo_module_0_stmt_18437;lo_module_0_stmt_18445;lo_module_0_stmt_18453;lo_module_0_stmt_18462;lo_module_0_stmt_18472;lo_module_0_stmt_18482;lo_module_0_stmt_17923;lo_module_0_stmt_17924;lo_module_0_stmt_18165;lo_module_0_stmt_18166;lo_module_0_stmt_18167;lo_module_0_stmt_18168;lo_module_0_stmt_18169;lo_module_0_stmt_18155;lo_module_0_stmt_18145;lo_module_0_stmt_18146;lo_module_0_stmt_18156;lo_module_0_stmt_18159;lo_module_0_stmt_18147;lo_module_0_stmt_18148;lo_module_0_stmt_18157;lo_module_0_stmt_18160;lo_module_0_stmt_18149;lo_module_0_stmt_18150;lo_module_0_stmt_18158;lo_module_0_stmt_18161;lo_module_0_stmt_18170;lo_module_0_stmt_18171;lo_module_0_stmt_18172;lo_module_0_stmt_18173;lo_module_0_stmt_18174;lo_module_0_stmt_18175;lo_module_0_stmt_18176;lo_module_0_stmt_18332].
Definition required : seq (VarOrder.T * nat) := [::((75993%num),1);((8409%num),1);((76497%num),1);((8351%num),1);((76040%num),1);((76486%num),1);((76511%num),1);((76510%num),1);((76512%num),1);((76070%num),1);((76490%num),1);((76517%num),1);((76516%num),1);((76518%num),1);((80173%num),1);((80126%num),1);((80244%num),1);((80243%num),1);((76071%num),1);((80366%num),1);((80463%num),1);((80512%num),1);((80511%num),1);((80462%num),1);((80506%num),1);((80505%num),1);((80515%num),1);((80514%num),1);((80174%num),1);((80516%num),1);((80508%num),1);((75994%num),1);((76041%num),1);((76025%num),1);((76022%num),1)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
Local Transparent required.
Lemma t75993 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75993%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t8409 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 8409%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76497 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76497%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t8351 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 8351%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76040 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76040%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76486 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76486%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76511 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76511%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76510 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76510%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76512 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76512%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76070 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76070%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76490 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76490%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76517 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76517%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76516 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76516%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76518 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76518%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80173 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80173%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80126 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80126%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80244 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80244%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80243 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80243%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76071 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76071%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80366 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80366%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80463 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80463%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80512 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80512%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80511 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80511%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80462 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80462%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80506 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80506%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80505 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80505%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80515 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80515%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80514 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80514%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80174 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80174%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80516 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80516%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t80508 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 80508%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75994 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75994%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76041 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76041%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76025 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76025%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76022 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76022%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortIdleTypes.
