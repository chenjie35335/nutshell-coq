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
Module CSRPortBranchTypes.
Import CheckerRows.CheckerRows PCPortTypes.PCPortTypes.
Definition lhs : seq VarOrder.T := [::20529%num;56120%num;56177%num;56224%num;56240%num;56259%num;56274%num;64905%num;64931%num;64957%num;64983%num;65009%num;65033%num;65117%num;65266%num;19147%num;13541%num].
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
End CSRPortBranchTypes.
