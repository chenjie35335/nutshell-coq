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
From NutFixed Require Import CSRPortPCFetchTrace CSRPortPCFetchSuffix CSRPortPCIBFBridge.
Module CSRPortPCFetchUsed.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCFetchFrontier.CSRPortPCFetchFrontier
 CSRPortPCFetchWalk.CSRPortPCFetchWalk CSRPortPCProtocol.CSRPortPCProtocol.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition input x:=(Store.acc 81781%num x,Store.acc 81779%num x).
Definition supplied choices start x past:=
 exists later earlier rest pref before sample after
 (v:edge_view choices (F.Cycle (size pref)) before sample after),
 past=cat later (lane_store v::earlier) /\
 pending past=lane_store v::rest /\
 ProtocolRun.execute choices start pref before /\
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before sample false=Some after /\
 cold (lane_store v)=false /\ clear (lane_store v)=false /\ enq (lane_store v)=true /\ valid (lane_store v)=true /\
 input x=CSRPortPCFetchResponse.CSRPortPCFetchResponse.packet (CSRPortPCFetchResponse.CSRPortPCFetchResponse.reply (lane_store v)).
Theorem observed choices inputs result start xs final x past rest :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (x::past) ->
 CSRPortPCIBFBridge.CSRPortPCIBFBridge.need x=true ->
 supplied choices start x past.
Proof.
 move=> Run Init Split Log Need.
 have Current:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Split Log.
 have [q [mid [j [w [Tail [Y [Q Eval]]]]]]]:=peel _ _ _ _ _ _ Log.
 subst x.
 have Enter:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.requested w Need.
 have [old [waiting [Head Line]]]:=read w _ Current Enter.
 have Member:List.In old (pending past) by rewrite Head;left.
 have [later [earlier [Eq [Cold [Clear Accept]]]]]:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.origin _ _ Member.
 have Cut:samples inputs=cat q (j::rest) by rewrite Split Q -cats1 -catA.
 have Chain:=Tail. rewrite Eq in Chain.
 have [pre [st [rem [Sub Logged]]]]:=CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.suffix _ _ _
   (old::earlier) later _ _ _ Cut Chain.
 have [p [prev [i [v [Trace [Old [Sample Ev]]]]]]]:=peel _ _ _ _ _ _ Logged.
 have [h [t [b [At _]]]]:=CSRPortPCFetchTrace.CSRPortPCFetchTrace.retained _ _ _ Run _ _ Init _ _ _ _ Sub Logged.
 subst old.
 have [_ [Enq _]]:=controls v h t b At.
 rewrite Enq in Accept.
 have Valid:valid (lane_store v)=true:=proj1 (andP Accept).
 exists later,earlier,waiting,p,prev,i,st,v.
 split;first exact Eq. split;first exact Head.
 split;first exact (CSRPortPCFetchSuffix.CSRPortPCFetchSuffix.run _ _ _ _ _ Trace).
 split;first exact Ev. split;first exact Cold. split;first exact Clear.
 split;first exact (Logic.eq_trans Enq Accept). split;first exact Valid.
 exact (Logic.eq_trans Line (CSRPortPCFetchResponse.CSRPortPCFetchResponse.capture (ActualEdgeSnapshot.snap v))).
Qed.
Print Assumptions observed.
End CSRPortPCFetchUsed.
