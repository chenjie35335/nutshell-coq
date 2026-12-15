From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExpectedCursorLedger IMCFetchActivePendingHistory IMCFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMWeakPCFrontier IMCNoExceptionExecutionDomain.
From NutProof Require IMCPCJointInvariantDraft.
From NutProof Require IMCPCJointHeadInterface.
From NutProof Require IMCPCJointInvariantV2 IMCIdleOddAnchorSpan IMCRedirectCursorStep IMCPCJointSchema IMCWait2RequestAnchorSpan IMCExtraSixRequestFirstCF IMCNoExceptionActualPoint IMCIdleWaitingCursor.
From NutProof Require IMCPCConcreteCausalLedger.
Module IMCPCGeneratedCausalLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

(* Routes keep one actual producer and successor edge throughout composition.
   They cannot concatenate causes from unrelated reached stores. *)
Inductive route choices initial whole(parent first:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):bits->bits->seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause->Prop:=
| route_identity:forall value,route choices initial whole parent first value value[::]
| route_physical:forall expected cursor cause,
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.birth choices initial whole parent first expected cursor cause ->
 route choices initial whole parent first expected cursor[::cause]
| route_nonbru_prediction:forall records,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=false ->
 route choices initial whole parent first(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))
 (low 39(Store.acc 51298%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 [::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)]
| route_compose:forall expected middle cursor left right,
 route choices initial whole parent first expected middle left ->
 route choices initial whole parent first middle cursor right ->
 route choices initial whole parent first expected cursor(left++right).
Theorem route_sources choices initial whole parent first expected cursor causes:
 route choices initial whole parent first expected cursor causes ->
 forall cause,List.In cause causes ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_sources choices initial whole cause.
Proof.
 move=>Route. induction Route as[value|expected cursor cause Born|records Run Link Capture NonBRU|expected middle cursor left right Left IHLeft Right IHRight].
 - by move=>cause.
 - move=>other[Same|Empty];last contradiction. subst other. exact(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.birth_sources choices initial whole parent first expected cursor cause Born).
 - move=>other[Same|Empty];last contradiction. subst other.
   exact(IMCNoExceptionActualPoint.IMCNoExceptionActualPoint.reached choices initial whole parent records Run).
 - move=>cause Member. apply List.in_app_or in Member as[Member|Member];[exact(IHLeft cause Member)|exact(IHRight cause Member)].
Qed.
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\
 IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first current /\List.In cause causes /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first child /\
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records /\IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child) /\
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child /\
 List.In cause causes /\low 39 expected=low 39 source_expected /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc c=low 39 source_cursor.
Definition instance choices initial whole(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):IMCPCJointSchema.IMCPCJointSchema.provenance:=
 {|IMCPCJointSchema.IMCPCJointSchema.cell_origin:=fun c cause=>exists expected,cell_fact choices initial whole expected c cause;
 IMCPCJointSchema.IMCPCJointSchema.cell_explains:=cell_fact choices initial whole;
 IMCPCJointSchema.IMCPCJointSchema.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 IMCPCJointSchema.IMCPCJointSchema.tail_explains:=pending choices initial whole current;
 IMCPCJointSchema.IMCPCJointSchema.blocked_tail:=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.odd_redirect_tail choices initial whole current|}.
Theorem wait3_nonbru_route choices initial whole parent first records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole parent records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent) ->
 Store.acc 51294%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)=from_nat 2 3 ->
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))=false ->
 route choices initial whole parent first(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.sequential_pc(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent))
 (low 39(Store.acc 46564%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)))
 [::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent);
 IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait3Handoff(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices parent)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices parent)].
Proof.
 move=>Run Link Capture State NonBRU.
 exact(route_compose choices initial whole parent first _ _ _ _ _
 (route_nonbru_prediction choices initial whole parent first records Run Link Capture NonBRU)
 (route_physical choices initial whole parent first _ _ _(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.wait3_birth choices initial whole parent first records Run Link Capture State))).
Qed.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member[Expected Cursor]]]]]]]]]Path0.
 exists parent,first,e,a,causes. split;first exact Route. split.
 - exact(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_trans choices initial whole first before after Quiet Path0).
 - exact(conj Member(conj Expected Cursor)).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole child records ->
 IMCCaptureControlFacts.IMCCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices child)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[routecauses[Route[Quiet[Member[Expected Cursor]]]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a,routecauses.
 split;first exact Route. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Member. split;first exact Expected.
 change(low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
Record ledger:=Ledger {
 saved_source:option(nat*Store.t);
 pending_causes:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause;
 capture_causes:nat->seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause
}.
Definition empty:=Ledger None[::](fun _=>[::]).
Definition capturingb(store:Store.t):bool:=
 is_zero(Store.acc 1343%num store)&&is_zero(Store.acc 47254%num store)&& ~~is_zero(Store.acc 47215%num store).
Definition forceb(store:Store.t):bool:=
 (Store.acc 51324%num store==[::false])&&
 ((Store.acc 51294%num store==from_nat 2 0)||(Store.acc 51294%num store==from_nat 2 1))&&
 (Store.acc 51406%num store==from_nat 3 2)&& ~~nth false(Store.acc 46500%num store)1&&
 (extract 2 0(Store.acc 46564%num store)==from_nat 3 4).
Definition born(k:nat)(store:Store.t)(saved:option(nat*Store.t)):seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.raw_cause:=
 (if IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.is_bru(Store.acc 51300%num store)then[::]else[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.FinishPrediction k store])++
 (if Store.acc 51294%num store==from_nat 2 3 then[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait3Handoff k store k store]
 else if Store.acc 51294%num store==from_nat 2 2 then
 match saved with Some(id,source)=>[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Wait2Upper id source k store]|None=>[::]end
 else if forceb store then[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.ForceUpper k store]else[::]).
Definition advance(k:nat)(store:Store.t)(old:ledger):ledger:=
 if IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store then Ledger None[::](capture_causes old)
 else Ledger
 (if IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite store then Some(k,store)else saved_source old)
 (if capturingb store then born k store(saved_source old)else pending_causes old)
 (if capturingb store then(fun id=>if Nat.eqb id k then pending_causes old else capture_causes old id)else capture_causes old).
Inductive history choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->ledger->Prop:=
| first:forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=0 ->
 history choices initial whole current empty
| next:forall before after old records,
 history choices initial whole before old ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 history choices initial whole after(advance(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)old).
Theorem actual_prefix choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->exists ledger,history choices initial whole current ledger.
Proof.
 move=>Run. induction Run as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Run IH Link Eval].
 - exists empty. eapply first;last reflexivity. exact(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial whole reset_inputs inputs states view Init Eval Prefix Trace).
 - have[old Past]:=IH. eexists. exact(next choices initial whole before after old records Past Run Link Eval).
Qed.
Lemma capture_index k store old:
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store=false ->capturingb store=true ->
 capture_causes(advance k store old)k=pending_causes old /\
 pending_causes(advance k store old)=born k store(saved_source old).
Proof. move=>Clear Capture. by rewrite/advance Clear Capture /= Nat.eqb_refl. Qed.
Lemma old_index k store old id:
 Nat.eqb id k=false ->capture_causes(advance k store old)id=capture_causes old id.
Proof.
 move=>Different. rewrite/advance. case:(IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store);first reflexivity.
 case:(capturingb store);last reflexivity. cbn. by rewrite Different.
Qed.
Lemma quiet_pending k store old:
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store=false ->capturingb store=false ->pending_causes(advance k store old)=pending_causes old.
Proof. move=>Clear Quiet. by rewrite/advance Clear Quiet. Qed.
Lemma canceled_pending k store old:
 IMCFetchActivePendingStep.IMCFetchActivePendingStep.cancel store=true ->pending_causes(advance k store old)=[::].
Proof. move=>Canceled. by rewrite/advance Canceled. Qed.
End IMCPCGeneratedCausalLedger.
