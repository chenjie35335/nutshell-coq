From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
Module ScoreboardAdmissionCone.



Definition cone : seq (fstmt VarOrder.T) := [::
(@Snode VarOrder.T (46196%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46197%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));
(@Snode VarOrder.T (46195%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46196%num)) (@Eref VarOrder.T (46007%num))));
(@Snode VarOrder.T (46190%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46195%num)) (@Eref VarOrder.T (46181%num))));
(@Snode VarOrder.T (46192%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (46193%num)) (@Econst VarOrder.T (Fuint 1) [:: false])));
(@Snode VarOrder.T (46191%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46192%num)) (@Eref VarOrder.T (46006%num))));
(@Snode VarOrder.T (46188%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (46191%num)) (@Eref VarOrder.T (46130%num))));
(@Snode VarOrder.T (46189%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8143%num)) (@Eref VarOrder.T (46190%num))));
(@Snode VarOrder.T (46008%num) (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46189%num)) (@Eref VarOrder.T (46188%num))))].
Definition frontier (input busy1 busy2 ex1 wb1 ex2 wb2:bool) := [::
 (8143%num,(Fuint 1,[::input]));
 (46197%num,(Fuint 1,[::busy1])); (46193%num,(Fuint 1,[::busy2]));
 (46007%num,(Fuint 1,[::ex1])); (46181%num,(Fuint 1,[::wb1]));
 (46006%num,(Fuint 1,[::ex2])); (46130%num,(Fuint 1,[::wb2]))].
Definition output (input busy1 busy2 ex1 wb1 ex2 wb2:bool) :=
 (input && ((~~busy1 || ex1) || wb1)) && ((~~busy2 || ex2) || wb2).
Lemma certificate input busy1 busy2 ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (46008%num) (Fuint 1)
 [::output input busy1 busy2 ex1 wb1 ex2 wb2]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (frontier input busy1 busy2 ex1 wb1 ex2 wb2) cone) = true.
Proof. destruct input,busy1,busy2,ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem output_value choices phase path te store input busy1 busy2 ex1 wb1 ex2 wb2 :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier input busy1 busy2 ex1 wb1 ex2 wb2) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) cone ->
 Store.acc (46008%num) store = [::output input busy1 busy2 ex1 wb1 ex2 wb2].
Proof.
 move=> Front Equations.
 exact (proj2 (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store
 Front Equations (certificate input busy1 busy2 ex1 wb1 ex2 wb2))).
Qed.
Print Assumptions output_value.
End ScoreboardAdmissionCone.
