From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation CSRPortPCProtocol
 CSRPortPCClock CSRPortPCFIFO CSRPortPCResolved77 CSRPortPCFetchWalk CSRPortPCFetchResponse CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFURequests CSRPortIFUStableHistory CSRPortIFUChain CSRPortIFUTransport
 CSRPortIFUCacheBridge CSRPortIFUValidCell CSRPortIFUCachePulse CSRPortIFUSequence
 CSRPortPCFetchTrace CSRPortPCFetchSuffix CSRPortPCIBFBridge.
Module CSRPortIFUOrdered.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCProtocol.CSRPortPCProtocol CSRPortIFURequests.CSRPortIFURequests
 CSRPortIFUChain.CSRPortIFUChain CSRPortIFUTransport.CSRPortIFUTransport.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition settled stores final := ordered stores /\
 exists st,C.state_at [::] final=Some st /\safe (C.next_registers st) /\matches stores (C.next_registers st).
Lemma initial choices init start:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 settled [::] start.
Proof.
 move=> Init. have [st [Root [Good Empty]]]:=CSRPortIFUCacheBridge.CSRPortIFUCacheBridge.initial _ _ _ Init.
 have [p [At Zero]]:=CSRPortIFUValidCell.CSRPortIFUValidCell.initial _ _ _
    CSRPortIFUValidCell.CSRPortIFUValidCell.Live Init.
 rewrite Root in At. injection At as Eq. subst p.
 split;first reflexivity. exists st. split;first exact Root. split;first exact Good.
 cbn [CSRPortIFUValidCell.CSRPortIFUValidCell.reg] in Zero.
 by rewrite /matches /cache /active Empty /relay /live Zero.
Qed.
Lemma link {choices phase prev sample states} (v:edge_view choices phase prev sample states) past:
 settled past prev ->ordered past /\safe (lane_store v) /\matches past (lane_store v).
Proof.
 move=> [Prior [st [Root [Good Eq]]]]. split;first exact Prior.
 split;first exact (proj1 (CSRPortIFUCacheBridge.CSRPortIFUCacheBridge.link v _ Root) Good).
 have [A B]:=carry_over v _ Root. by rewrite /matches A B.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Watch:CSRPortIFUStableHistory.CSRPortIFUStableHistory.trap_redirect choices inputs.
Theorem history start stores:
 ProtocolRun.initial_run choices inputs start ->
 forall xs final rest,samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final stores ->settled stores final.
Proof.
 move=> Init. induction stores as [|x past IH];move=> xs final rest Split Log.
 - have Old:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Log Logic.eq_refl).
   subst final. exact (initial _ _ _ Init).
 have [p [prev [i [v [Tail [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have CX:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have Reset:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run CX Eval.
 have Bit:Store.acc 2%num (lane_store v)=[::cold (lane_store v)]
   by rewrite /cold Reset;case:(size p==0).
 have [Prior [Safe Eq]]:=link v past (IH _ _ _ CX Tail).
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have Cursor:=CSRPortIFUSequence.CSRPortIFUSequence.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have Trace:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Tail.
 have Mode:=CSRPortIFUStableHistory.CSRPortIFUStableHistory.mode _ _ _ _ Watch Init _ _ _ _ Split Log.
 split.
 - apply (kept v _ Cursor Prior). move=> Pop.
   exact (CSRPortIFUChain.CSRPortIFUChain.front v _ Rep Eq (pop_live v _ Rep Pop)).
 exists (view_state v). split;first exact (view_root v).
 exact (step v _ _ _ _ Init Trace Bit Rep Safe Eq Mode).
Qed.
Theorem head start xs final x past rest:
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 entering x=true ->address past=Store.acc 81781%num x.
Proof.
 move=> Init Split Log Hit.
 have Rep:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [p [prev [i [v [Tail [X [P Eval]]]]]]]:=peel _ _ _ _ _ _ Log. subst x.
 have CX:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [Prior [_ Eq]]:=link v past (history _ _ Init _ _ _ CX Tail).
 exact (CSRPortIFURequests.CSRPortIFURequests.front _ _ Prior
    (CSRPortIFUChain.CSRPortIFUChain.front v _ Rep Eq Hit)).
Qed.
End Run.
Print Assumptions history.
Print Assumptions head.
End CSRPortIFUOrdered.
