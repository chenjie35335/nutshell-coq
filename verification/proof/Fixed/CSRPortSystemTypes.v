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
Module CSRPortSystemTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(76658%num);(76038%num);(76037%num);(75992%num);(76041%num)].
Definition positions : seq nat := [::20746;20747;19773;20366;20367;20368;20369;20370;20748;20752;20753;20754;20749;20750;20751;20361;20362;20363;20364;20365;20745].
Definition ss : seq C.stmt := [::lo_module_0_stmt_20746;lo_module_0_stmt_20747;lo_module_0_stmt_19773;lo_module_0_stmt_20366;lo_module_0_stmt_20367;lo_module_0_stmt_20368;lo_module_0_stmt_20369;lo_module_0_stmt_20370;lo_module_0_stmt_20748;lo_module_0_stmt_20752;lo_module_0_stmt_20753;lo_module_0_stmt_20754;lo_module_0_stmt_20749;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20361;lo_module_0_stmt_20362;lo_module_0_stmt_20363;lo_module_0_stmt_20364;lo_module_0_stmt_20365;lo_module_0_stmt_20745].
Definition required : seq (VarOrder.T * nat) := [::((76658%num),2);((76038%num),64);((76037%num),7);((75992%num),1);((76041%num),1);((78540%num),1);((78539%num),1);((78898%num),12);((78910%num),1);((78909%num),1);((78908%num),1);((78907%num),1);((78534%num),1);((78516%num),1);((78536%num),1);((78535%num),1);((78517%num),1);((78538%num),1);((78537%num),1);((78518%num),1);((78914%num),1);((78913%num),1);((78912%num),1);((78911%num),1);((78541%num),1);((78526%num),1)].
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
Lemma t76658 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76658%num te = Fuint 2.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76038 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76038%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76037 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76037%num te = Fuint 7.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75992 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75992%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76041 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76041%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78540 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78540%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78539 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78539%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78898 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78898%num te = Fuint 12.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78910 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78910%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78909 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78909%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78908 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78908%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78907 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78907%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78534 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78534%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78516 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78516%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78536 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78536%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78535 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78535%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78517 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78517%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78538 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78538%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78537 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78537%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78518 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78518%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78914 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78914%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78913 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78913%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78912 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78912%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78911 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78911%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78541 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78541%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78526 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78526%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortSystemTypes.
