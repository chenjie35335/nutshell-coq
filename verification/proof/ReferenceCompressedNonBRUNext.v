From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceCompressedNonBRUControl ReferenceMSequentialPC ReferenceMSequentialPCBindings ReferencePCSequentialControl ReferencePCCompressedInstructionLength IMNoExceptionPCControl.
Module ReferenceCompressedNonBRUNext.










Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=cbn[ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem flag_clear:
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 15246%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Compressed NonBRU NoException Reset.
 have Clear:=IMNoExceptionPCControl.IMNoExceptionPCControl.reference_raise_clear view NoException Reset.
 have SetPC:=ReferenceCompressedNonBRUControl.ReferenceCompressedNonBRUControl.actual_clear view Compressed NonBRU.
 have C48:=ReferenceMSequentialPC.ReferenceMSequentialPC.skip view 15248%num 14810%num(@Eref VarOrder.T 15250%num)(@Eref VarOrder.T 15249%num)(erefl true)ltac:(member)Clear ltac:(rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact SetPC).
 have C47:=ReferenceMSequentialPC.ReferenceMSequentialPC.gated_clear view 15247%num 9772%num 15248%num ltac:(member)C48.
 have C46:=ReferenceMSequentialPC.ReferenceMSequentialPC.alias_clear view 15246%num 15247%num ltac:(member)C47.
 exact(ReferencePCSequentialControl.ReferencePCSequentialControl.actual_setpc_zero view C46).
Qed.
(* Concrete compressed mask-disjoint noncontrol rows only. Reset remains
   an actual alternative. Overlapping register-jump patterns are excluded. *)
Theorem actual_next:
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))!=ones 2 ->
 IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_bru(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 2))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Compressed NonBRU Valid NoException.
 case Reset:(is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have Flag:=flag_clear Compressed NonBRU NoException Reset.
   have Typ:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
   have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 15241%num _ ltac:(member))(erefl true).
   rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite Typ Flag in Value. change(Store.acc 15241%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Value.
   rewrite(IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view NoException)Reset Valid Value
    (ReferencePCCompressedInstructionLength.ReferencePCCompressedInstructionLength.compressed_encoding_candidate view Compressed)
    (low_low _(leqnn 64)). reflexivity.
 - by rewrite(IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view NoException)Reset.
Qed.
End Actual.
Print Assumptions actual_next.
End ReferenceCompressedNonBRUNext.
