From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExecutionCoupledState IMCPCExecutionRetirementHead IMCPCActualPayloadTransport IMCPCExecutionRetirementFrontier.
Module IMCPCNormalRetirementFrontier.
(* The retired receipt is tied to its actual owner and that owner's capture
   in one execution. It is never chosen from an arbitrary physical route. *)
Definition receipt_origin choices initial whole(receipt:IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.receipt)(parent:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):Prop:=
 exists retired records entry last origins items sources owners owner,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole retired records /\
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole retired entry last origins items sources owners /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices retired=Some owner /\is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))=true /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices retired owner=Some receipt /\
 owners owner=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id parent,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store parent).
Definition normal choices initial whole current receipt cells cursor debts:Prop:=
 exists parent,receipt_origin choices initial whole receipt parent /\
 match cells with
 |[::]=>IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending choices initial whole current parent cursor debts
 |child::_=>IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole parent child
 end.
Theorem actual_birth choices inputs initial before records
 (old:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)owner:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices before=Some owner ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=true ->
 exists receipt,IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices before owner=Some receipt /\
 normal choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before receipt
 (drop 1(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)))
 (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old)))
 (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ old)).
Proof.
 move=>Run Retire NoRedirect.
 pose joint:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ old.
 have[parent[rest[receipt[Shape[Stage[Receipt[Source PC]]]]]]]:=IMCPCExecutionRetirementHead.IMCPCExecutionRetirementHead.actual_head choices inputs initial before records old owner Run Retire.
 exists receipt. split;first exact Receipt.
 exists parent. split.
 - exists before,records,(IMCPCJointSchema.IMCPCJointSchema.front_entry _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_last _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_origins _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_items _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.front_sources _ _ _ _ _ joint),(IMCPCJointSchema.IMCPCJointSchema.owners _ _ _ _ _ joint),owner.
   exact(conj Run(conj(IMCPCJointSchema.IMCPCJointSchema.frontend_history _ _ _ _ _ joint)(conj Retire(conj NoRedirect(conj Receipt Source))))).
 - have Ledger:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.successors _ _ _ _ old.
   rewrite Shape /= drop0. rewrite Shape in Ledger.
   destruct rest as[|child tail];[exact Ledger|exact(proj1 Ledger)].
Qed.
Lemma quiet choices initial whole before after receipt cells cursor debts:
 normal choices initial whole before receipt cells cursor debts ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 normal choices initial whole after receipt cells cursor debts.
Proof.
 move=>[parent[Origin Path]]Safe. exists parent. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending_transport _ _ _ _ _ _ _ _ Path Safe).
Qed.
Lemma capture choices initial whole before after records receipt cells cursor debts newcursor newdebts:
 normal choices initial whole before receipt cells cursor debts ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=low 39 cursor ->
 normal choices initial whole after receipt(cells++[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts])newcursor newdebts.
Proof.
 move=>[parent[Origin Path]]Run Capture PC. exists parent. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 exact(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.capture_transfer _ _ _ _ _ _ _ _ IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered Path Run Capture PC).
Qed.
Lemma payload choices initial whole current receipt left right cursor debts:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->
 normal choices initial whole current receipt left cursor debts ->normal choices initial whole current receipt right cursor debts.
Proof.
 move=>Align[parent[Origin Path]]. exists parent. split;first exact Origin.
 destruct Align as[|a b xs ys Same Align];first exact Path.
 exact(IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.adjacent_transport _ _ _ parent parent a b Logic.eq_refl Same Path).
Qed.
Lemma normal_forget choices initial whole current receipt cells cursor debts:
 normal choices initial whole current receipt cells cursor debts ->
 IMCPCExecutionRetirementFrontier.IMCPCExecutionRetirementFrontier.normal choices initial whole current receipt cells cursor debts.
Proof.
 move=>[parent[Origin Path]]. exists parent. split;last exact Path.
 move:Origin=>[retired[records[entry[last[origins[items[sources[owners[owner[Run[Flow[Retire[NoRedirect[Receipt Source]]]]]]]]]]]]]].
 exists retired,records,entry,last,origins,items,sources,owners,owner.
 exact(conj Run(conj Flow(conj Retire(conj Receipt Source)))).
Qed.
End IMCPCNormalRetirementFrontier.
