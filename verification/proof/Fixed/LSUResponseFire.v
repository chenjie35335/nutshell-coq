From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution LSUResponseRoute.
Module LSUResponseFire.
Export SharedCircuitAliases.ExportCircuit.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module T := ValueFlowTypedTargets.ValueFlowTypedTargets.
Import ActualFlatEdgeView ActualRegisterLane.
Definition nodes : seq C.stmt := [::lo_module_0_stmt_101623].
Definition frontier := [::(93%num,(Fuint 1,[::true]));(1068%num,(Fuint 1,[::true]))].
Lemma certificate : T.check_typed_value_target 1808%num (Fuint 1) [::true]
 (V.run_value_flow frontier nodes) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma response_member : List.In lo_module_0_stmt_101623 LSUResponseRoute.LSUResponseRoute.statements.
Proof. unfold LSUResponseRoute.LSUResponseRoute.statements; do 7 right; left; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem response {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80161%num (lane_store view) = [::true] ->
 Store.acc 80190%num (lane_store view) = [::true] ->
 Store.acc 1808%num (lane_store view) = [::true].
Proof.
 move=> Valid Ready. have [Input Output] := LSUResponseRoute.LSUResponseRoute.ports view Valid Ready.
 have Front:V.frontier_facts (view_types view) (lane_store view) frontier.
 { unfold V.frontier_facts,frontier. constructor.
   - split; [exact (LSUResponseRoute.LSUResponseRoute.typed view 93%num
      ltac:(unfold LSUResponseRoute.LSUResponseRoute.fields; cbn [List.In]; tauto))|exact Output].
   - constructor; last constructor. split.
     + exact (LSUResponseRoute.LSUResponseRoute.typed view 1068%num
       ltac:(unfold LSUResponseRoute.LSUResponseRoute.fields; cbn [List.In]; tauto)).
     + exact Input. }
 have Equations:List.Forall (V.actual_node_equation choices phase [::] (view_types view) (lane_store view)) nodes.
 { constructor; last constructor. exact (view_nodes view 1808%num
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 93%num) (@Eref VarOrder.T 1068%num))
   (LSUResponseRoute.LSUResponseRoute.member _ response_member)). }
 exact (proj2 (T.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (view_types view) (lane_store view) Front Equations certificate)).
Qed.
Print Assumptions response.
End LSUResponseFire.
