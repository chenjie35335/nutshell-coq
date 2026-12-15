From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceIMSequentialSetPC ReferenceMSequentialPC ReferenceMSequentialPCBindings ReferencePCSequentialControl ReferencePCInstructionLength IMNoExceptionPCControl.
Module ReferenceIMSequentialNext.










Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=cbn[NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem selected_valid selected:List.In selected NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.sequential_rows ->
 is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Member Active.
 have Low:=NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.selected_low2 view selected Member Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape;last exact Valid.
 rewrite Shape in Low. vm_compute in Low. discriminate Low.
Qed.
Theorem selected_flag_clear selected:List.In selected NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.sequential_rows ->
 is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 15246%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Member Active NoException Reset.
 have Clear:=NutProof.IMNoExceptionPCControl.IMNoExceptionPCControl.reference_raise_clear view NoException Reset.
 have SetPC:=NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.selected_setpc_clear view selected Member Active.
 have C48:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.skip view 15248%num 14810%num(@Eref VarOrder.T 15250%num)(@Eref VarOrder.T 15249%num)(erefl true)ltac:(member)Clear ltac:(rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref;exact SetPC).
 have C47:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.gated_clear view 15247%num 9772%num 15248%num ltac:(member)C48.
 have C46:=NutProof.ReferenceMSequentialPC.ReferenceMSequentialPC.alias_clear view 15246%num 15247%num ltac:(member)C47.
 exact(ReferencePCSequentialControl.ReferencePCSequentialControl.actual_setpc_zero view C46).
Qed.
(* All 57 distinct ordinary non-BRU IM opcodes, with all 63 actual mask
   alternatives retained. Reset is a real alternative; no final PC relation,
   alignment or software-CSR-write condition is supplied. *)
Theorem selected_next selected:List.In selected NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.sequential_rows ->
 is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id selected)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 NutProof.IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.reference_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9699%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 3 4))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Member Active NoException.
 case Reset:(is_zero(Store.acc 8902%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have Flag:=selected_flag_clear selected Member Active NoException Reset.
   have Valid:=selected_valid selected Member Active.
   have Typ:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
   have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ (NutProof.ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.actual_node view 15241%num _ ltac:(member))(erefl true).
   rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite Typ Flag in Value. change(Store.acc 15241%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Value.
   rewrite(NutProof.IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view NoException)Reset Valid Value
    (ReferencePCInstructionLength.ReferencePCInstructionLength.ordinary_encoding_candidate view(NutProof.ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.selected_low2 view selected Member Active))
    (low_low _(leqnn 64)). reflexivity.
 - by rewrite(NutProof.IMNoExceptionPCControl.IMNoExceptionPCControl.reference_next_no_exception view NoException)Reset.
Qed.
End Actual.
Print Assumptions selected_next.
End ReferenceIMSequentialNext.
