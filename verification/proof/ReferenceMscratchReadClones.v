From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations CSRReadPairCertificates ReferenceMscratchReadCloneBindings.
Module ReferenceMscratchReadClones.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module PC:=CSRReadPairCertificates.CSRReadPairCertificates.
Module B:=ReferenceMscratchReadCloneBindings.ReferenceMscratchReadCloneBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env B.statements B.indices.
Lemma equations {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 List.Forall (PC.pair_equation choices phase [::] (V.view_types view)
 (C.current_values (V.view_state view))) B.program.
Proof.
 have All:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.statements B.source_nodes B.pending.
 have Get:=proj1 (List.Forall_forall _ _) All.
 apply List.Forall_forall. move=> pair Member.
 unfold B.program in Member. apply List.in_map_iff in Member.
 destruct Member as [ij [Equal Member]]. subst pair.
 have Bounds:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ B.index_bounds Member.
 move/andP:Bounds=>[Left Right]. split.
 - apply Get. exact (nth_list_member _ (@Sskip VarOrder.T) B.statements ij.1 Left).
 - apply Get. exact (nth_list_member _ (@Sskip VarOrder.T) B.statements ij.2 Right).
Qed.
Theorem actual_reads_equal {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (21956%num) (C.current_values (V.view_state view))=Store.acc (21686%num) (C.current_values (V.view_state view)) /\
 Store.acc (21956%num) (C.current_values (V.view_state view))=Store.acc (21409%num) (C.current_values (V.view_state view)) /\
 Store.acc (21956%num) (C.current_values (V.view_state view))=Store.acc (21139%num) (C.current_values (V.view_state view)).
Proof.
 have [_ A]:=PC.checked_pair_target_sound B.program choices phase [::] (V.view_types view)
 (C.current_values (V.view_state view)) (21956%num) (21686%num) (equations view) B.cert_21686.
 have [_ B0]:=PC.checked_pair_target_sound B.program choices phase [::] (V.view_types view)
 (C.current_values (V.view_state view)) (21956%num) (21409%num) (equations view) B.cert_21409.
 have [_ C0]:=PC.checked_pair_target_sound B.program choices phase [::] (V.view_types view)
 (C.current_values (V.view_state view)) (21956%num) (21139%num) (equations view) B.cert_21139.
 repeat split; assumption.
Qed.
Print Assumptions actual_reads_equal.
End ReferenceMscratchReadClones.
