From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIMNonBRUFunctionActual EXFunctionIssueWitness DUTQueueFUFunctionOriginIssue DUTQueueIssueOrigin DUTQueueNoSecondCapture.
Module IMNonBRUIssueFunction.






Theorem actual_issue choices id issue:
 EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices id issue ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 8378%num issue) ->IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 8378%num issue)=false ->
 nth false(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue))4=false.
Proof.
 move=>[older[inputs[states[origins[view[History[Same Active]]]]]]]IM NonBRU.
 subst issue.
 have[slot[Bound[Index[Word[Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices id older inputs states origins view History.
 have Tail:to_nat(Store.acc 312%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 have[capid[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices id older inputs states origins view History Active.
 rewrite Tail in At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 rewrite Word At in IM,NonBRU.
 change(FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source)))in IM.
 rewrite FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64 in IM.
 change(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))=false)in NonBRU.
 have NonSource:IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru(Store.acc 3388%num source)=false.
 { unfold IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_bru,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode in NonBRU|-*.
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _(erefl true:7<=64))in NonBRU. }
 rewrite Function At /DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 destruct Capture as[capolder[capinputs[capstates[caporigins[capture[CapHistory[SameSource Event]]]]]]].
 rewrite SameSource in IM,NonSource|-*.
 exact(DUTIMNonBRUFunctionActual.DUTIMNonBRUFunctionActual.actual_input capture IM NonSource).
Qed.
End IMNonBRUIssueFunction.
Print Assumptions IMNonBRUIssueFunction.actual_issue.
