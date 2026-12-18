From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot.
From NutFixed Require Import PCPortTypes.
Module CSRPortSepcTypes.
Import CheckerRows.CheckerRows PCPortTypes.PCPortTypes.
Definition lhs:seq VarOrder.T:=[::21041%num;45359%num;45360%num;45361%num;45364%num;45365%num;45370%num;45371%num;45376%num;45377%num;45381%num;45382%num;45387%num;45388%num;45393%num].
Lemma checked : check_type_targets lhs (Fuint 64)
 (propagate_node_types nodes (frontier_type_table fields)) = true.
Proof. vm_compute. reflexivity. Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Theorem typed : forall id, List.In id lhs -> TE.vtyp id te = Fuint 64.
Proof.
 apply (checked_type_targets_sound fields nodes lhs (Fuint 64) te); last exact checked.
 - apply List.Forall_forall. move=> p H. apply List.in_map_iff in H as [i [Eq M]]. subst p.
   exact (wire snap i 64 (N.all_list_member _ _ _ _ wires M)).
 - apply List.Forall_forall. move=> st H. have Ok:= N.all_list_member _ _ _ _ tags H.
   have Present:=member st H. destruct st; try discriminate Ok.
   exact (proj1 (S.nodes snap _ _ Present)).
Qed.
End Runtime.
Print Assumptions typed.
End CSRPortSepcTypes.
