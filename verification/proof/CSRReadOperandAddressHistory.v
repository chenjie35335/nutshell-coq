From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRSourceOperandJoin CSROperand2Address CSRRegisterSourceKindActual CSRRegisterSourceKindRoute DUTBitwiseImmediateI DUTQueueNoSecondCapture CSRProofSupportMscratchEncodedZero DUTRawRegisterIndexSemantics.
Module CSRReadOperandAddressHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module K:=DUTRawSourceKinds.DUTRawSourceKinds.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.type_env TE.vtyp.
(* Normal function is retained as a branch condition, but actual write enable
   is unnecessary: read-only CSR instructions transport the same operand. *)
Theorem same_owner_address choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op D.operations ->D.pattern op(Store.acc 7678%num(A.lane_store view)) ->
 Store.acc 41539%num(A.lane_store view)=from_nat 7 op ->
 Store.acc 43683%num(A.lane_store view)=extract 31 20(Store.acc 7678%num(A.lane_store view)).
Proof.
 move=>History Slot Class Pattern Normal.
 have[issue[enqueue[second[source[ex2[wb2[At[Issue[Earlier[Capture[Word[Function[Kind[Immediate Operand]]]]]]]]]]]]]]:=
 CSRSourceOperandJoin.CSRSourceOperandJoin.same_source choices k states tokens stores previous inputs view owner History Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture.
 subst second.
 have Raw:D.pattern op(Store.acc 3388%num source).
 { rewrite Word in Pattern. exact(proj1(CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.pattern_fit op _)Pattern). }
 rewrite Function in Normal.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false)in Normal.
 have Tag:=CSRRegisterSourceKindActual.CSRRegisterSourceKindActual.actual_class capture op false Class Normal Raw.
 have Plain:=CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.noncompressed op false _ Class Raw.
 have[_ ActualKind]:=K.actual_kinds capture false.
 rewrite /K.kind2 Tag /SourceKindTableSemantics.SourceKindTableSemantics.immediate_source in ActualKind.
 change(Store.acc 3348%num(A.lane_store capture)=[::true])in ActualKind.
 have Imm:=DUTRawDecodedImmediate.DUTRawDecodedImmediate.actual_immediate capture false.
 rewrite(DUTBitwiseImmediateI.DUTBitwiseImmediateI.normal_i_lookup false _ Tag Plain)in Imm.
 rewrite(CSROperand2Address.CSROperand2Address.actual_address view)Operand P.fit_uint_low(low_low _ (erefl true:12<=64)).
 unfold DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand.
 rewrite Kind ActualKind. change(low 12(low 64(Store.acc 8088%num issue))=extract 31 20(Store.acc 7678%num(A.lane_store view))).
 rewrite Immediate Imm !P.fit_uint_low !(low_low _ (erefl true:12<=64)).
 unfold DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i,DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.normal_i_payload.
 rewrite /sext(@low_size_cat _ _ _(size_extract 31 20 _)).
 change(extract 31 20(R.instruction_word false(A.lane_store capture))=extract 31 20(Store.acc 7678%num(A.lane_store view))).
 rewrite Word /R.instruction_word /R.instruction
 (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 31 20(erefl true:31<32)). reflexivity.
Qed.
Print Assumptions same_owner_address.
End CSRReadOperandAddressHistory.
