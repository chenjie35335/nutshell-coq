From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorLedger IMFetchActivePendingHistory IMFetchRequestSourceList FetchRequestSourceChainMath FrontendDecoderOwnerLedger IMCFNoCaptureSpan IMWeakPCFrontier IMNoExceptionExecutionDomain.
From NutProof Require IMPCJointInvariantDraft.
From NutProof Require IMPCJointHeadInterface.
From NutProof Require IMPCJointInvariantV2 IMIdleOddAnchorSpan IMRedirectCursorStep IMPCJointSchema IMWait2RequestAnchorSpan IMExtraSixRequestFirstCF IMNoExceptionActualPoint IMIdleWaitingCursor.
From NutProof Require IMPCConcreteCausalLedger.
Module IMPCGeneratedCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Import J.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
Module Reach:=DUTFrontendPipelineExecution.DUTFrontendPipelineExecution.
Module Width:=IMWeakPCFrontier.IMWeakPCFrontier.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module PH:=DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Module O:=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.

Module K:=IMPCJointSchema.IMPCJointSchema.
Module W:=IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.
Module Path:=IMWait2RequestAnchorSpan.IMWait2RequestAnchorSpan.
Module Cancel:=IMFetchActivePendingStep.IMFetchActivePendingStep.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
(* Routes keep one actual producer and successor edge throughout composition.
   They cannot concatenate causes from unrelated reached stores. *)
Inductive route choices initial whole(parent first:P.point choices):bits->bits->seq J.raw_cause->Prop:=
| route_identity:forall value,route choices initial whole parent first value value[::]
| route_physical:forall expected cursor cause,
 Debt.birth choices initial whole parent first expected cursor cause ->
 route choices initial whole parent first expected cursor[::cause]
| route_nonbru_prediction:forall records,
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->E.is_bru(Store.acc 51300%num(Debt.point_store choices parent))=false ->
 route choices initial whole parent first(Debt.plus4(Debt.point_store choices parent))
 (low 39(Store.acc 51298%num(Debt.point_store choices parent)))
 [::J.FinishPrediction(P.cycle choices parent)(Debt.point_store choices parent)]
| route_compose:forall expected middle cursor left right,
 route choices initial whole parent first expected middle left ->
 route choices initial whole parent first middle cursor right ->
 route choices initial whole parent first expected cursor(left++right).
Theorem route_sources choices initial whole parent first expected cursor causes:
 route choices initial whole parent first expected cursor causes ->
 forall cause,List.In cause causes ->J.raw_sources choices initial whole cause.
Proof.
 move=>Route. induction Route as[value|expected cursor cause Born|records Run Link Capture NonBRU|expected middle cursor left right Left IHLeft Right IHRight].
 - by move=>cause.
 - move=>other[Same|Empty];last contradiction. subst other. exact(Debt.birth_sources choices initial whole parent first expected cursor cause Born).
 - move=>other[Same|Empty];last contradiction. subst other.
   exact(IMNoExceptionActualPoint.IMNoExceptionActualPoint.reached choices initial whole parent records Run).
 - move=>cause Member. apply List.in_app_or in Member as[Member|Member];[exact(IHLeft cause Member)|exact(IHRight cause Member)].
Qed.
Definition pending choices initial whole current expected cursor cause:Prop:=
 exists parent first source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\
 Debt.safe_span choices initial whole first current /\List.In cause causes /\
 low 39 expected=low 39 source_expected /\low 39 cursor=low 39 source_cursor.
Definition cell_fact choices initial whole expected(c:J.cell)cause:Prop:=
 exists parent first child records source_expected source_cursor causes,
 route choices initial whole parent first source_expected source_cursor causes /\Debt.safe_span choices initial whole first child /\
 S.execution choices initial whole child records /\F.capturing(Debt.point_store choices child) /\
 J.capture_id c = P.cycle choices child /\J.capture_store c=Debt.point_store choices child /\
 List.In cause causes /\low 39 expected=low 39 source_expected /\J.cell_pc c=low 39 source_cursor.
Definition instance choices initial whole(current:P.point choices):K.provenance:=
 {|K.cell_origin:=fun c cause=>exists expected,cell_fact choices initial whole expected c cause;
 K.cell_explains:=cell_fact choices initial whole;
 K.pending_origin:=fun cause=>exists expected cursor,pending choices initial whole current expected cursor cause;
 K.tail_explains:=pending choices initial whole current;
 K.blocked_tail:=Debt.odd_redirect_tail choices initial whole current|}.
Theorem wait3_nonbru_route choices initial whole parent first records:
 S.execution choices initial whole parent records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole parent first ->
 F.capturing(Debt.point_store choices parent) ->
 Store.acc 51294%num(Debt.point_store choices parent)=from_nat 2 3 ->
 E.is_bru(Store.acc 51300%num(Debt.point_store choices parent))=false ->
 route choices initial whole parent first(Debt.plus4(Debt.point_store choices parent))
 (low 39(Store.acc 46564%num(Debt.point_store choices parent)))
 [::J.FinishPrediction(P.cycle choices parent)(Debt.point_store choices parent);
 J.Wait3Handoff(P.cycle choices parent)(Debt.point_store choices parent)(P.cycle choices parent)(Debt.point_store choices parent)].
Proof.
 move=>Run Link Capture State NonBRU.
 exact(route_compose choices initial whole parent first _ _ _ _ _
 (route_nonbru_prediction choices initial whole parent first records Run Link Capture NonBRU)
 (route_physical choices initial whole parent first _ _ _(Debt.wait3_birth choices initial whole parent first records Run Link Capture State))).
Qed.
Theorem pending_transport choices initial whole before after expected cursor cause:
 pending choices initial whole before expected cursor cause ->Debt.safe_span choices initial whole before after ->
 pending choices initial whole after expected cursor cause.
Proof.
 move=>[parent[first[e[a[causes[Route[Quiet[Member[Expected Cursor]]]]]]]]]Path0.
 exists parent,first,e,a,causes. split;first exact Route. split.
 - exact(Debt.safe_trans choices initial whole first before after Quiet Path0).
 - exact(conj Member(conj Expected Cursor)).
Qed.
Theorem capture_transfer choices initial whole child records expected cursor cause stage causes:
 pending choices initial whole child expected cursor cause ->S.execution choices initial whole child records ->
 F.capturing(Debt.point_store choices child) ->low 39(Store.acc 51299%num(Debt.point_store choices child))=low 39 cursor ->
 cell_fact choices initial whole expected(J.CFCell(P.cycle choices child)(Debt.point_store choices child)stage causes)cause.
Proof.
 move=>[parent[first[e[a[routecauses[Route[Quiet[Member[Expected Cursor]]]]]]]]]Run Capture PC.
 exists parent,first,child,records,e,a,routecauses.
 split;first exact Route. split;first exact Quiet. split;first exact Run. split;first exact Capture.
 split;first reflexivity. split;first reflexivity. split;first exact Member. split;first exact Expected.
 change(low 39(Store.acc 51299%num(Debt.point_store choices child))=low 39 a). by rewrite PC Cursor.
Qed.
Record ledger:=Ledger {
 saved_source:option(nat*Store.t);
 pending_causes:seq J.raw_cause;
 capture_causes:nat->seq J.raw_cause
}.
Definition empty:=Ledger None[::](fun _=>[::]).
Definition capturingb(store:Store.t):bool:=
 is_zero(Store.acc 1343%num store)&&is_zero(Store.acc 47254%num store)&& ~~is_zero(Store.acc 47215%num store).
Definition forceb(store:Store.t):bool:=
 ((Store.acc 51294%num store==from_nat 2 0)||(Store.acc 51294%num store==from_nat 2 1))&&
 (Store.acc 51406%num store==from_nat 3 2)&& ~~nth false(Store.acc 46500%num store)1&&
 (extract 2 0(Store.acc 46564%num store)==from_nat 3 4).
Definition born(k:nat)(store:Store.t)(saved:option(nat*Store.t)):seq J.raw_cause:=
 (if E.is_bru(Store.acc 51300%num store)then[::]else[::J.FinishPrediction k store])++
 (if Store.acc 51294%num store==from_nat 2 3 then[::J.Wait3Handoff k store k store]
 else if Store.acc 51294%num store==from_nat 2 2 then
 match saved with Some(id,source)=>[::J.Wait2Upper id source k store]|None=>[::]end
 else if forceb store then[::J.ForceUpper k store]else[::]).
Definition advance(k:nat)(store:Store.t)(old:ledger):ledger:=
 if Cancel.cancel store then Ledger None[::](capture_causes old)
 else Ledger
 (if IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.overwrite store then Some(k,store)else saved_source old)
 (if capturingb store then born k store(saved_source old)else pending_causes old)
 (if capturingb store then(fun id=>if Nat.eqb id k then pending_causes old else capture_causes old id)else capture_causes old).
Inductive history choices initial whole:P.point choices->ledger->Prop:=
| first:forall current records,S.execution choices initial whole current records ->P.cycle choices current=0 ->
 history choices initial whole current empty
| next:forall before after old records,
 history choices initial whole before old ->S.execution choices initial whole before records ->
 P.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::](P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 history choices initial whole after(advance(P.cycle choices before)(Debt.point_store choices before)old).
Theorem actual_prefix choices initial whole current records:
 S.execution choices initial whole current records ->exists ledger,history choices initial whole current ledger.
Proof.
 move=>Run. induction Run as[reset_inputs inputs states view Init Eval Prefix Trace|before after records Run IH Link Eval].
 - exists empty. eapply first;last reflexivity. exact(S.first choices initial whole reset_inputs inputs states view Init Eval Prefix Trace).
 - have[old Past]:=IH. eexists. exact(next choices initial whole before after old records Past Run Link Eval).
Qed.
Lemma capture_index k store old:
 Cancel.cancel store=false ->capturingb store=true ->
 capture_causes(advance k store old)k=pending_causes old /\
 pending_causes(advance k store old)=born k store(saved_source old).
Proof. move=>Clear Capture. by rewrite/advance Clear Capture /= Nat.eqb_refl. Qed.
Lemma old_index k store old id:
 Nat.eqb id k=false ->capture_causes(advance k store old)id=capture_causes old id.
Proof.
 move=>Different. rewrite/advance. case:(Cancel.cancel store);first reflexivity.
 case:(capturingb store);last reflexivity. cbn. by rewrite Different.
Qed.
Lemma quiet_pending k store old:
 Cancel.cancel store=false ->capturingb store=false ->pending_causes(advance k store old)=pending_causes old.
Proof. move=>Clear Quiet. by rewrite/advance Clear Quiet. Qed.
Lemma canceled_pending k store old:
 Cancel.cancel store=true ->pending_causes(advance k store old)=[::].
Proof. move=>Canceled. by rewrite/advance Canceled. Qed.
Print Assumptions route_sources.
Print Assumptions wait3_nonbru_route.
Print Assumptions capture_transfer.
Print Assumptions actual_prefix.
End IMPCGeneratedCausalLedger.
