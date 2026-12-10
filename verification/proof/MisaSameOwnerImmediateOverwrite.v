From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaSelectedImmediateControl MisaActiveImmediateFunction MisaActualWrite MisaReferenceActualChoice MisaRegisterStep MisaUpdateExpressions MisaReferenceInitialValue ReferenceMisaCSRRWICommit MscratchWDataMath MscratchWDataReferenceMath MscratchWDataImmediate CSRCheckerRawPatternTransport CSRReadOperandAddressHistory CSRReferenceAddressFields CSRResetBubbles WBUInstructionContract GeneralCommitObservation MscratchInstructionFields CSRProofSupportMscratchEncodedZero DUTRawRegisterIndexSemantics.
Module MisaSameOwnerImmediateOverwrite.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module M:=MscratchWDataReferenceMath.MscratchWDataReferenceMath.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
(* Genuine overwrite: both real writes are recovered as the same immediate.
   No old-misa equality, RF equality, permission profile or M-mode premise. *)
Theorem actual_overwrite_agreement choices k older i0 s0 i1 s1 i2 s2 tokens stores owner
 (dut:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (middle:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)s1 i2 s2):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 43903%num(A.lane_store dut))=false ->
 S.choice_10205(A.lane_store reference)=Some S.RWI ->
 exists zimm,
 size zimm=5 /\Store.acc 41539%num(A.lane_store dut)=from_nat 7 5 /\
 Store.acc 43683%num(A.lane_store dut)=from_nat 12 769 /\
 Store.acc 15513%num(A.lane_store reference)=from_nat 12 769 /\
 zimm=extract 19 15(Store.acc 7678%num(A.lane_store dut)) /\
 Store.acc 21679%num(A.lane_store reference)=zimm /\
 Store.acc 41911%num(C.next_registers(V.view_state dut))=zext 59 zimm /\
 Store.acc 9848%num(A.lane_store reference)=zext 59 zimm /\
 Store.acc 9697%num(C.next_registers(V.view_state reference))=
 (if is_zero(Store.acc 8902%num(A.lane_store reference))then zext 59 zimm else MisaReferenceInitialValue.MisaReferenceInitialValue.initial).
Proof.
 move=>History Slot Active Selected.
 have[Pattern[Valid[Decode[Address Index]]]]:=MisaSelectedImmediateControl.MisaSelectedImmediateControl.selected_csrrwi_fields reference Selected.
 have Class:List.In 5 D.operations by cbn[D.operations List.In];tauto.
 have RawPattern:=CSRCheckerRawPatternTransport.CSRCheckerRawPatternTransport.actual_ex_pattern choices _ _ _ _ _ _ _ _ _ _ dut middle reference 5 Class Pattern.
 have Operation:=MisaActiveImmediateFunction.MisaActiveImmediateFunction.actual_active_csrrwi_function choices k s0 tokens stores older i0 dut owner History Slot RawPattern Active.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ dut middle reference.
 have Consume:is_zero(Store.acc 8256%num(A.lane_store dut))=false.
 { case Gate:(is_zero(Store.acc 8256%num(A.lane_store dut)));last reflexivity.
   rewrite Formula Gate /= ?andbF in Valid. discriminate Valid. }
 have Reset:is_zero(Store.acc 41544%num(A.lane_store dut))=true.
 { case Gate:(is_zero(Store.acc 41544%num(A.lane_store dut)));first reflexivity.
   rewrite Formula Gate /= ?andbF in Valid. discriminate Valid. }
 have WB:=WBUInstructionContract.WBUInstructionContract.wbu_instruction_two_views choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 dut middle Consume.
 have Raw:=GeneralCommitObservation.reference_instruction_two_views_general choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)(LoFormalExpr.LoFormalExpr.Cycle k.+2)s0 i1 s1 i2 s2 middle reference.
 rewrite WB in Raw.
 have Transport:Store.acc 9773%num(A.lane_store reference)=MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 7678%num(A.lane_store dut)).
 { unfold MscratchInstructionFields.MscratchInstructionFields.checker_expression. rewrite !P.fit_idempotent in Raw|-*. exact Raw. }
 have IndexSource:=Index.
 rewrite Decode Transport(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15(erefl true))in IndexSource.
 have Operand:Store.acc 44069%num(A.lane_store dut)=zext 59(Store.acc 21679%num(A.lane_store reference)).
 { rewrite IndexSource(MscratchWDataImmediate.MscratchWDataImmediate.actual_zimm dut)(CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.actual_instruction_zimm_field dut).
   by rewrite P.fit_uint_low /extract(low_low _ (erefl true:20<=64)). }
 have DUTAddress:=CSRReadOperandAddressHistory.CSRReadOperandAddressHistory.same_owner_address choices k s0 tokens stores older i0 dut owner 5 History Slot Class RawPattern Operation.
 have RefAddress:=CSRReferenceAddressFields.CSRReferenceAddressFields.actual_address reference 5 Class Pattern.
 have ExtractSame:extract 31 20(Store.acc 14936%num(A.lane_store reference))=extract 31 20(Store.acc 7678%num(A.lane_store dut)).
 { rewrite Decode Transport(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 31 20(erefl true)).
   exact(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 20(erefl true)). }
 have DutMisaAddress:Store.acc 43683%num(A.lane_store dut)=from_nat 12 769.
 { rewrite DUTAddress -ExtractSame -RefAddress. exact Address. }
 have Width:=M.width_21679 reference.
 have Wide:size(zext 59(Store.acc 21679%num(A.lane_store reference)))=64 by rewrite size_zext Width.
 have DutNew:=MisaActualWrite.MisaActualWrite.actual_update dut Reset.
 rewrite Active(MscratchWDataMath.MscratchWDataMath.csrrwi dut Operation)Operand(P.fit_at_width _ _ Wide)in DutNew.
 have RefNew:Store.acc 9848%num(A.lane_store reference)=zext 59(Store.acc 21679%num(A.lane_store reference)).
 { rewrite(S.actual_output_payload reference)Selected.
   change(C.fit(Fuint 64)(Store.acc 17339%num(A.lane_store reference))=zext 59(Store.acc 21679%num(A.lane_store reference))).
   rewrite(M.reference_csrrwi reference). exact(P.fit_at_width _ _ Wide). }
 have RefNext:=MisaRegisterStep.MisaRegisterStep.misa_reference_next reference.
 change(Store.acc 9697%num(C.next_registers(V.view_state reference))=C.fit(Fuint 64)(C.value MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select(A.lane_store reference)(V.view_types reference)))in RefNext.
 rewrite(MisaUpdateExpressions.MisaUpdateExpressions.reference_reset_select_value _ _ (ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.init_type reference)(ReferenceMisaCSRRWICommit.ReferenceMisaCSRRWICommit.output_type reference))RefNew(MisaReferenceInitialValue.MisaReferenceInitialValue.actual_initial reference)in RefNext.
 exists(Store.acc 21679%num(A.lane_store reference)).
 split;first exact Width. split;first exact Operation. split;first exact DutMisaAddress. split;first exact Address.
 split.
 - rewrite IndexSource. rewrite P.fit_uint_low /extract(low_low _ (erefl true:20<=64)). reflexivity.
 - split;first reflexivity. split;first exact DutNew. split;first exact RefNew.
   rewrite RefNext. case:(is_zero(Store.acc 8902%num(A.lane_store reference))).
   + exact(P.fit_at_width _ _ Wide).
   + reflexivity.
Qed.
Print Assumptions actual_overwrite_agreement.
End MisaSameOwnerImmediateOverwrite.
