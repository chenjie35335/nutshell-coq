From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require ReferenceIMSequentialSetPC ReferenceMSequentialPC ReferenceMSequentialPCBindings ReferencePCSequentialControl ReferencePCInstructionLength IMNoExceptionPCControl.
Module ReferenceIMSequentialNext.
Module SeqPC:=ReferenceIMSequentialSetPC.ReferenceIMSequentialSetPC.
Module Old:=ReferenceMSequentialPC.ReferenceMSequentialPC.
Module B:=ReferenceMSequentialPCBindings.ReferenceMSequentialPCBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PC:=IMNoExceptionPCControl.IMNoExceptionPCControl.
Module Row:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=cbn[B.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem selected_valid selected:List.In selected SeqPC.sequential_rows ->
 is_zero(Store.acc(Row.class_id selected)(A.lane_store view))=false ->
 is_zero(Store.acc 9772%num(A.lane_store view))=false.
Proof.
 move=>Member Active.
 have Low:=SeqPC.selected_low2 view selected Member Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(A.lane_store view)))in Shape;last exact Valid.
 rewrite Shape in Low. vm_compute in Low. discriminate Low.
Qed.
Theorem selected_flag_clear selected:List.In selected SeqPC.sequential_rows ->
 is_zero(Store.acc(Row.class_id selected)(A.lane_store view))=false ->
 D.reference_clear(A.lane_store view) ->is_zero(Store.acc 8902%num(A.lane_store view))=true ->
 Store.acc 15246%num(A.lane_store view)=[::false].
Proof.
 move=>Member Active NoException Reset.
 have Clear:=PC.reference_raise_clear view NoException Reset.
 have SetPC:=SeqPC.selected_setpc_clear view selected Member Active.
 have C48:=Old.skip view 15248%num 14810%num(@Eref VarOrder.T 15250%num)(@Eref VarOrder.T 15249%num)(erefl true)ltac:(member)Clear ltac:(rewrite P.value_ref;exact SetPC).
 have C47:=Old.gated_clear view 15247%num 9772%num 15248%num ltac:(member)C48.
 have C46:=Old.alias_clear view 15246%num 15247%num ltac:(member)C47.
 exact(ReferencePCSequentialControl.ReferencePCSequentialControl.actual_setpc_zero view C46).
Qed.
(* All 57 distinct ordinary non-BRU IM opcodes, with all 63 actual mask
   alternatives retained. Reset is a real alternative; no final PC relation,
   alignment or software-CSR-write condition is supplied. *)
Theorem selected_next selected:List.In selected SeqPC.sequential_rows ->
 is_zero(Store.acc(Row.class_id selected)(A.lane_store view))=false ->
 D.reference_clear(A.lane_store view) ->
 Store.acc 9699%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num(A.lane_store view))then
 low 64(LoFirrtl.addB_ext(Store.acc 14718%num(A.lane_store view))(from_nat 3 4))
 else ReferenceArchitecturalPCStep.ReferenceArchitecturalPCStep.reset_pc.
Proof.
 move=>Member Active NoException.
 case Reset:(is_zero(Store.acc 8902%num(A.lane_store view))).
 - have Flag:=selected_flag_clear selected Member Active NoException Reset.
   have Valid:=selected_valid selected Member Active.
   have Typ:=ReferenceMSetPCFlagType.ReferenceMSetPCFlagType.actual_type view.
   have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ (B.actual_node view 15241%num _ ltac:(member))(erefl true).
   rewrite value_binary !P.value_ref P.value_literal in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
   rewrite Typ Flag in Value. change(Store.acc 15241%num(A.lane_store view)=[::true])in Value.
   rewrite(PC.reference_next_no_exception view NoException)Reset Valid Value
    (ReferencePCInstructionLength.ReferencePCInstructionLength.ordinary_encoding_candidate view(SeqPC.selected_low2 view selected Member Active))
    (low_low _(leqnn 64)). reflexivity.
 - by rewrite(PC.reference_next_no_exception view NoException)Reset.
Qed.
End Actual.
Print Assumptions selected_next.
End ReferenceIMSequentialNext.
