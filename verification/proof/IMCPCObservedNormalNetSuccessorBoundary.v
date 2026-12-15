From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryReportExecutionAncestor FrontendDecoderOwnerLedger IMCCaptureControlFacts IMCPCActualSuccessorLedger IMCPCConcreteCausalLedger IMCPCExpectedCursorLedger IMCPCJointInvariantDraft IMCPCNormalRetirementFrontier IMCPCObservedNetSuccessorBoundary LoadSynchronizedReceiptExecution MemoryQueueControlEdge.

Module IMCPCObservedNormalNetSuccessorBoundary.
Definition owner_capture choices initial whole current owner id store:Prop:=
 exists entry last origins items sources owners,
 FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.flow choices initial whole current entry last origins items sources owners /\owners owner=Some(id,store).
Definition observed_capture choices initial whole current id store:Prop:=
 exists owner,owner_capture choices initial whole current owner id store /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.wb_observed choices initial whole current owner.
(* Candidate local boundary over actual hardware events. It compares the net
   first-successor result only when that exact captured instruction is observed.
   No reference PC, expected cursor, joint invariant or arbitrary route occurs.
   The historical retirement has no redirect; cancellation and compensating intermediate mismatches remain unrestricted. *)
Definition observed_first_successor_raw choices initial whole:Prop:=
 forall retired retirement_records owner issue producer producer_records first captured capture_records current,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole retired retirement_records ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices retired=Some owner ->
 is_zero(Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))=true ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices retired owner=Some issue ->
 owner_capture choices initial whole retired owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole producer producer_records ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole producer first ->
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first captured ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole captured capture_records ->IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured) ->
 observed_capture choices initial whole current(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices captured)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured) ->
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor(Store.acc 7919%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))(Store.acc 46586%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))(Store.acc 8378%num issue))=
 low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured)).
Lemma old_boundary_sufficient choices initial whole:
 IMCPCObservedNetSuccessorBoundary.IMCPCObservedNetSuccessorBoundary.observed_first_successor_raw choices initial whole ->
 observed_first_successor_raw choices initial whole.
Proof.
 move=>Old retired retirement_records owner issue producer producer_records first captured capture_records current Run Retire NoRedirect Issue Source Producer Capture Link Span Captured Captures Observed.
 exact(Old retired retirement_records owner issue producer producer_records first captured capture_records current Run Retire Issue Source Producer Capture Link Span Captured Captures Observed).
Qed.
Lemma receipt_raw choices retired owner receipt:
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices retired owner=Some receipt ->exists issue,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices retired owner=Some issue /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt=IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.normalized_successor(Store.acc 7919%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))(Store.acc 46586%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired))(Store.acc 8378%num issue).
Proof.
 rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt. case At:(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices retired owner)=>[issue|];last discriminate.
 move=>Equal. inversion Equal;subst receipt. exists issue. exact(conj Logic.eq_refl Logic.eq_refl).
Qed.
Theorem normal_head choices initial whole current receipt child tail cursor debts:
 observed_first_successor_raw choices initial whole ->IMCPCNormalRetirementFrontier.IMCPCNormalRetirementFrontier.normal choices initial whole current receipt(child::tail)cursor debts ->
 observed_capture choices initial whole current(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child) ->
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt)=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child.
Proof.
 move=>Boundary[parent[Origin Adjacent]]Observed.
 have[retired[retirement_records[entry[last[origins[items[sources[owners[owner[RunRetired[Flow[Retire[NoRedirect[Receipt Source]]]]]]]]]]]]]]:=Origin.
 have[producer[first[captured[capture_records[pathcursor[ParentId[ParentStore[[Plan][Span[RunCapture[Capture[ChildId[ChildStore ChildPC]]]]]]]]]]]]]:=Adjacent.
 have[producer_records RunProducer]:=IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_run _ _ _ _ _ _ _ Plan.
 have[issue[Issue Successor]]:=receipt_raw choices retired owner receipt Receipt.
 have ActualSource:owner_capture choices initial whole retired owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices producer)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices producer).
 { exists entry,last,origins,items,sources,owners. split;first exact Flow. by rewrite -ParentId -ParentStore. }
 have ActualObserved:observed_capture choices initial whole current(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices captured)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured).
 { by rewrite -ChildId -ChildStore. }
 have Net:=Boundary retired retirement_records owner issue producer producer_records first captured capture_records current RunRetired Retire NoRedirect Issue ActualSource RunProducer(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_capture _ _ _ _ _ _ _ Plan)(IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.source_link _ _ _ _ _ _ _ Plan)Span RunCapture Capture ActualObserved.
 rewrite Successor Net/IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc ChildStore. reflexivity.
Qed.
End IMCPCObservedNormalNetSuccessorBoundary.
