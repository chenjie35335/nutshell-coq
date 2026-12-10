From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIMNonBRUFunctionActual EXFunctionIssueWitness DUTQueueFUFunctionOriginIssue DUTQueueIssueOrigin DUTQueueNoSecondCapture.
Module IMNonBRUIssueFunction.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Theorem actual_issue choices id issue:
 EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices id issue ->
 D.im_word(Store.acc 8378%num issue) ->E.is_bru(Store.acc 8378%num issue)=false ->
 nth false(C.fit(Fuint 7)(Store.acc 8336%num issue))4=false.
Proof.
 move=>[older[inputs[states[origins[view[History[Same Active]]]]]]]IM NonBRU.
 subst issue.
 have[slot[Bound[Index[Word[Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices id older inputs states origins view History.
 have Tail:to_nat(Store.acc 312%num(A.lane_store view))=slot by rewrite Index;exact(@to_nat_from_nat_bounded 2 slot Bound).
 have[capid[second[source[At[Earlier Capture]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices id older inputs states origins view History Active.
 rewrite Tail in At.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 rewrite Word At in IM,NonBRU.
 change(D.im_word(C.fit(Fuint 64)(Store.acc 3388%num source)))in IM.
 rewrite D.im_word_fit64 in IM.
 change(E.is_bru(C.fit(Fuint 64)(Store.acc 3388%num source))=false)in NonBRU.
 have NonSource:E.is_bru(Store.acc 3388%num source)=false.
 { unfold E.is_bru,E.is_branch,E.is_jal,E.is_jalr,E.opcode in NonBRU|-*.
   by rewrite P.fit_uint_low !(low_low _(erefl true:7<=64))in NonBRU. }
 rewrite Function At /DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value P.fit_idempotent.
 destruct Capture as[capolder[capinputs[capstates[caporigins[capture[CapHistory[SameSource Event]]]]]]].
 rewrite SameSource in IM,NonSource|-*.
 exact(DUTIMNonBRUFunctionActual.DUTIMNonBRUFunctionActual.actual_input capture IM NonSource).
Qed.
End IMNonBRUIssueFunction.
Print Assumptions IMNonBRUIssueFunction.actual_issue.
