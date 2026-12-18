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
From NutFixed Require Import CheckerSnapshot FixedCSRWidths FixedCSRImplemented FixedCSRPermit.
Module FixedCSRGuards.
Module S := CheckerSnapshot.CheckerSnapshot.
Module W := FixedCSRWidths.FixedCSRWidths.
Module I := FixedCSRImplemented.FixedCSRImplemented.
Module P := FixedCSRPermit.FixedCSRPermit.
Definition links := [::@Snode VarOrder.T 19164%num (@Eref VarOrder.T 11536%num);
 @Snode VarOrder.T 19671%num (@Eref VarOrder.T 70141%num);
 @Snode VarOrder.T 26367%num (@Eref VarOrder.T 73775%num);
 @Snode VarOrder.T 21532%num (@Eref VarOrder.T 11534%num)].
Definition positions := [::26155;32813;28726;55133].
Lemma locations : select positions = links.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table.
Lemma member st : List.In st links -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma sizes x y n :
 List.In (@Snode VarOrder.T x (@Eref VarOrder.T y)) links -> TE.vtyp x te = Fuint n ->
 size (Store.acc x s) = n.
Proof.
 move=> M T. have [A [v [_ V]]]:=S.nodes snap _ _ (member _ M).
 by rewrite V -A T fit_uint_low size_low.
Qed.
Lemma address : TE.vtyp 19671%num te = Fuint 12 /\ size (Store.acc 19671%num s) = 12.
Proof.
 have A:=W.widths snap 19671%num 12 Logic.eq_refl.
 split;first exact A. exact (sizes 19671%num 70141%num _ ltac:(right;by left) A).
Qed.
Lemma regnum : TE.vtyp 26367%num te = Fuint 5 /\ size (Store.acc 26367%num s) = 5.
Proof.
 have A:=W.widths snap 26367%num 5 Logic.eq_refl.
 split;first exact A. exact (sizes 26367%num 73775%num _ ltac:(do 2 right;by left) A).
Qed.
Lemma mode : TE.vtyp 19164%num te = Fuint 2 /\ size (Store.acc 19164%num s) = 2.
Proof.
 have A:=W.widths snap 19164%num 2 Logic.eq_refl.
 split;first exact A. exact (sizes 19164%num 11536%num _ ltac:(by left) A).
Qed.
Lemma vendor : TE.vtyp 21532%num te = Fuint 32 /\ size (Store.acc 21532%num s) = 32.
Proof.
 have A:=W.widths snap 21532%num 32 Logic.eq_refl.
 split;first exact A. exact (sizes 21532%num 11534%num _ ltac:(do 3 right;by left) A).
Qed.
Theorem actual f n : List.In n I.plain -> Store.acc 19671%num s = from_nat 12 n ->
 Store.acc (P.legal f) s = [::~~(@P.insufficient s)] /\
 Store.acc (I.port (I.writer f)) s = [::true] /\
 Store.acc (P.nonzero f) s = [::Store.acc 26367%num s != zeros 5].
Proof.
 move=> Slot Addr.
 split; first exact (P.writable (S.nodes snap) (proj1 address) (proj1 mode) f n Slot Addr (proj2 mode)).
 split; first exact (I.present (S.nodes snap) (proj1 address) (I.writer f) n Slot Addr).
 exact (P.suppress (S.nodes snap) f (proj1 regnum) (proj2 regnum)).
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRGuards.
