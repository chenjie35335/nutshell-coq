From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTBranchSelectedOperands ReferenceCBPrimeSource CBranchSourceFields CControlReferencePatterns RVCGuardLow32 IMCCControlCapture ReferenceCRegisterJumpSourceIndex RecordedIssueImmediateFunction JALRSelectedSourceFields JALRRecordedWritebackFields ReferenceJALRSourceIndex ReferenceJALRImmediate ReferenceJALRInstructionFields ReferenceJALRThreeViewFields JALRPatternBits JALRCaptureFunctionFields JALRInstructionClasses DUTDecodedInstructionSources DUTRawRegisterSource DUTRawSourceKinds DUTIssueSelectedOperands.
Module CBRecordedOperands.








Definition refop op:=match op with NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ|_=>NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ end.





Theorem actual_recorded_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue op:
 NutProof.CBranchSourceFields.CBranchSourceFields.branch_op op ->stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc (NutProof.IMCCControlCapture.IMCCControlCapture.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 Store.acc 8103%num issue=[::false] /\Store.acc 8102%num issue=[::false] /\
 Store.acc(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.index_node(refop op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8099%num issue /\Store.acc 8098%num issue=zeros 5.
Proof.
 move=>Cases At Slot Active IssueUnit.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Index:=Fields 1 Logic.eq_refl. have Index2:=Fields 2 Logic.eq_refl.
 have Kind:=Fields 3 Logic.eq_refl. have RightKind:=Fields 4 Logic.eq_refl.
 change(Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8098%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3344%num source))in Index2.
 change(Store.acc 8099%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index.
 change(Store.acc 8103%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind.
 change(Store.acc 8102%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in RightKind.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Valid Decode]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction view op Active.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.decoded_pattern view op Active.
 rewrite Decode Instruction in Pattern.
 rewrite /NutProof.IMCCControlCapture.IMCCControlCapture.pattern /NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low RVCGuardLow32.RVCGuardLow32.guard_low32 in Pattern.
 change(is_true(NutProof.IMCCControlCapture.IMCCControlCapture.pattern op(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)))))in Pattern.
 apply(proj1(NutProof.IMCCControlCapture.IMCCControlCapture.pattern_fit op _))in Pattern.
 have Unit:firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 3 0.
 { move:IssueUnit. by rewrite InputFU NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have Clear:=DUTBranchSelectedOperands.DUTBranchSelectedOperands.alu_input_no_fault capture Unit.
 have[LeftKind RightKindValue]:=NutProof.CBranchSourceFields.CBranchSourceFields.kinds capture op Cases Pattern Clear.
 rewrite LeftKind in Kind. change(Store.acc 8103%num issue=[::false])in Kind.
 rewrite RightKindValue in RightKind. change(Store.acc 8102%num issue=[::false])in RightKind.
 have[RawIndex RawIndex2]:=NutProof.CBranchSourceFields.CBranchSourceFields.indices capture op Cases Pattern Clear.
 rewrite RawIndex in Index. rewrite RawIndex2 in Index2.
 have Width:size(cat(extract 9 7(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)))(from_nat 2 1))=5 by rewrite size_cat size_extract.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _ Width)in Index. change(Store.acc 8098%num issue=zeros 5)in Index2.
 have RefIndex:Store.acc(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.index_node(refop op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.prime_index(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct Cases as[Case|Case];subst op;
 first[exact(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.actual_index view NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ Active)|exact(NutProof.ReferenceCBPrimeSource.ReferenceCBPrimeSource.actual_index view NutProof.ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ Active)]. }
 rewrite Decode Instruction in RefIndex.
 split;first exact Kind. split;first exact RightKind. split;last exact Index2.
 by rewrite RefIndex Index.

Qed.
Print Assumptions actual_recorded_operands.
End CBRecordedOperands.
