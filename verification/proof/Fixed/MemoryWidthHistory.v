From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortRun RFPortObservation CSRPortLog MemoryDataHistory MemoryReportFlagStep MemoryReportFlagBoolean
 MemoryReportWidthHistory MemoryReportLatestHistory MemoryReportFullPacketHistory
 MemoryWidthCode MemoryWidthSignal ForwardNodes.
Module MemoryWidthHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.CSRRead
 MemoryWidthCode MemoryWidthSignal MemoryDataHistory.MemoryDataHistory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* The direction flags are overwritten by any subsequent request.
   Inspect size at the last request, before advancing to this response. *)
Fixpoint request (stores:seq Store.t):bits:=
 match stores with
 | [::]=>[::]
 | x::past=>if enabled x 1835%num || enabled x 1852%num then Store.acc 101%num x else request past
 end.
Definition response_size load x past:=if current load x then request past else [::].
Lemma execute choices initial xs states stores :
 RFObservation.logged choices initial xs states stores -> ProtocolRun.execute choices initial xs states.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root];first reflexivity.
 unfold ProtocolRun.execute in IH |- *.
 rewrite -cats1 R.execute_samples_append add0n IH.
 exact (f_equal (fun outcome:option C.circuit_state => match outcome with Some s => Some s | None => None end) Eval).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start.
Theorem latest load xs states packet:
 MemoryReportLatestHistory.MemoryReportLatestHistory.latest choices load start xs states packet ->
 exists stores,RFObservation.logged choices start xs states stores /\
 fit7 (Store.acc (if load then 1834%num else 1851%num) packet)=extract_size (request stores).
Proof.
 move=> Found. induction Found as [prefix sample previous after v Trace Eval H|
    prefix sample previous after pkt v Found IH Eval Q].
 - have [st [_ [_ History]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
   have [past [Log _]]:=RFObservation.from_history _ _ _ _ _ History.
   exists (lane_store v::past). split.
   + exact (RFObservation.append _ _ _ _ _ _ _ _ Log Eval (view_root v)).
   have On: enabled (lane_store v) 1835%num || enabled (lane_store v) 1852%num.
   { move:H=>[_ Sel]. rewrite /enabled.
     destruct load; first by rewrite Sel.
     have [_ Wr]:=Sel. by rewrite Wr orbT. }
   cbn [request]. rewrite On. exact (MemoryWidthCode.actual v load).
 have [past [Log Code]]:=IH. exists (lane_store v::past). split.
 - exact (RFObservation.append _ _ _ _ _ _ _ _ Log Eval (view_root v)).
 have [_ [R W]]:=Q. cbn [request]. by rewrite /enabled R W.
Qed.
Theorem value xs before sample st phase (v:edge_view choices phase before sample st) stores load:
 RFObservation.logged choices start xs before stores ->
 fit7 (Store.acc (report load) (lane_store v))=extract_size (response_size load (lane_store v) stores).
Proof.
 move=> Log. rewrite (signal v load) /response_size.
 case E:(current load (lane_store v));last reflexivity.
 have Trace:=execute _ _ _ _ _ Log.
 have [b Word]:=MemoryReportFlagBoolean.MemoryReportFlagBoolean.current_bit choices load init start xs Init _ _ _ _ v Trace.
 have Flag:Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg load) (lane_store v)=[::true].
 { destruct b;first exact Word.
   move/andP:E=>[_ Select]. destruct load.
   - change (Store.acc 13%num (lane_store v)=[::false]) in Word.
     change (~~is_zero (Store.acc 13%num (lane_store v))=true) in Select.
     rewrite Word in Select. discriminate Select.
   change (Store.acc 11%num (lane_store v)=[::false]) in Word.
   change (~~enabled (lane_store v) 13%num && enabled (lane_store v) 11%num=true) in Select.
   rewrite /enabled Word andbF in Select. discriminate Select. }
 have [pkt [Found [_ [Width _]]]]:=MemoryReportFullPacketHistory.MemoryReportFullPacketHistory.origin
     choices load init start xs Init _ _ _ _ v Trace Flag.
 have [xs0 [Log0 Code]]:=latest load xs before pkt Found.
 have Same:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Log Log0.
 exact (Logic.eq_trans Width (Logic.eq_trans Code (f_equal (fun l=>extract_size (request l)) (Logic.eq_sym Same)))).
Qed.
End Run.
Print Assumptions value.
End MemoryWidthHistory.
