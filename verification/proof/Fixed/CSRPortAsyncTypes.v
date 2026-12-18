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
Module CSRPortAsyncTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(76011%num);(76010%num);(76009%num);(76008%num);(76007%num);(76006%num);(76005%num);(76004%num);(76003%num);(76002%num);(76001%num);(76000%num)].
Definition positions : seq nat := [::20733;20734;20735;20736;20737;20738;20739;20740;20741;20742;20743].
Definition ss : seq C.stmt := [::lo_module_0_stmt_20733;lo_module_0_stmt_20734;lo_module_0_stmt_20735;lo_module_0_stmt_20736;lo_module_0_stmt_20737;lo_module_0_stmt_20738;lo_module_0_stmt_20739;lo_module_0_stmt_20740;lo_module_0_stmt_20741;lo_module_0_stmt_20742;lo_module_0_stmt_20743].
Definition required : seq (VarOrder.T * nat) := [::((76011%num),1);((76010%num),1);((76009%num),1);((76008%num),1);((76007%num),1);((76006%num),1);((76005%num),1);((76004%num),1);((76003%num),1);((76002%num),1);((76001%num),1);((76000%num),1);((78552%num),2);((78549%num),3);((78551%num),2);((78550%num),3);((78543%num),6);((78548%num),2);((78545%num),3);((78547%num),2);((78546%num),3);((78544%num),6);((78542%num),12)].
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
Lemma t76011 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76011%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76010 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76010%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76009 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76009%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76008 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76008%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76007 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76007%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76006 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76006%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76005 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76005%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76004 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76004%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76003 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76003%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76002 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76002%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76001 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76001%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76000 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76000%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78552 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78552%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78549 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78549%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78551 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78551%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78550 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78550%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78543 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78543%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78548 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78548%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78545 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78545%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78547 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78547%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78546 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78546%num te = Fuint 3.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78544 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78544%num te = Fuint 6.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78542 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78542%num te = Fuint 12.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortAsyncTypes.
