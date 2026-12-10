From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTQueueIssueDecodedPacket.
Module DUTIssueNonRegisterIndices.
Lemma left_zero second store :
 DUTRawSourceKinds.DUTRawSourceKinds.kind1 second store = true ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second store = zeros 5.
Proof.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1.
 move/andP=> [_ PC].
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1.
 rewrite PC. reflexivity.
Qed.
Lemma right_zero second store :
 DUTRawSourceKinds.DUTRawSourceKinds.kind2 second store = true ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second store = zeros 5.
Proof.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2.
 intro Immediate. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2.
 rewrite Immediate. reflexivity.
Qed.
Theorem execute_issue_nonregister_indices choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0] (0%num) (sample::samples) initial = Some final ->
 exists state, LoCircuit.LoCircuit.state_at [::] final = Some state /\
 (is_zero (Store.acc (8324%num) (LoCircuit.LoCircuit.current_values state)) = false ->
 (Store.acc (8103%num) (LoCircuit.LoCircuit.current_values state) = [::true] ->
 Store.acc (8099%num) (LoCircuit.LoCircuit.current_values state) = zeros 5) /\
 (Store.acc (8102%num) (LoCircuit.LoCircuit.current_values state) = [::true] ->
 Store.acc (8098%num) (LoCircuit.LoCircuit.current_values state) = zeros 5)).
Proof.
 intros Initialize Run.
 have [last [state [origins [Root [History Source]]]]]:=DUTQueueIssueDecodedPacket.DUTQueueIssueDecodedPacket.execute_issue_decoded_packet choices initial_inputs initial k sample samples final Initialize Run.
 exists state. split; first exact Root.
 intro Issue. have [id [second [store [Earlier [Capture [Fields [Left [Right [Kind1 Kind2]]]]]]]]]:=Source Issue.
 split.
 - rewrite Kind1 Left. intro Bit. apply left_zero. injection Bit. trivial.
 - rewrite Kind2 Right. intro Bit. apply right_zero. injection Bit. trivial.
Qed.
Print Assumptions execute_issue_nonregister_indices.
End DUTIssueNonRegisterIndices.
