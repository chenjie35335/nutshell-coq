From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister MemoryQueueOccupancyCone MemoryQueueOccupancyStep.
Module MemoryQueueOccupancyReset.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportExpression.
Module O := MemoryQueueOccupancyCone.MemoryQueueOccupancyCone.
Module S := MemoryQueueOccupancyStep.MemoryQueueOccupancyStep.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma reset_mux_fitted choices phase path site reset next store types word :
 is_zero (Store.acc reset store)=false ->
 F.formal_value choices phase path site
 (@Emux VarOrder.T (@Eref VarOrder.T reset) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T next)) store types = Some word ->
 C.fit (Fuint 1) word = [::false].
Proof.
 move=> Reset Value.
 cbn [F.formal_value F.formal_value_at LoFirrtl.type_of_fexpr] in Value.
 rewrite Reset in Value.
 destruct (TE.vtyp next types); inversion Value; subst word;
 unfold C.fit, zext; simpl; rewrite ?take0; reflexivity.
Qed.
Theorem clear {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read :
 is_zero (Store.acc (S.reset read) (lane_store view)) = false ->
 Store.acc (O.full read) (C.next_registers (view_state view)) = [::false].
Proof.
 move=> Reset.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := S.binding read.
 have [word [Value Saved]] := lane_driver_value view (O.full read) 1 (S.clock read)
  (take (S.declaration read) lo_module_0_stmts) (drop (S.declaration read).+1 lo_module_0_stmts)
  (take (S.drive read) lo_module_0_stmts) (drop (S.drive read).+1 lo_module_0_stmts)
  (S.body read) (S.declaration_split read) (S.drive_split read) Member Before After Tail.
 rewrite Saved. eapply reset_mux_fitted; [exact Reset|exact Value].
Qed.
Print Assumptions clear.
End MemoryQueueOccupancyReset.
