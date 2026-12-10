From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require EXMemoryRequestPipelineHistory EXMemoryReportJointWitness.
Module EXMemoryRequestPipelineWitness.
Lemma query_cases k state tokens query e :EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k state tokens query=Some e ->
 query=Some e \/(is_zero(Store.acc 3729%num(LoCircuit.LoCircuit.current_values state))=false /\
 is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers state))=false /\e=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.Capture k(LoCircuit.LoCircuit.current_values state)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)).
Proof.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query. move=> At.
 case Next:(is_zero(Store.acc 3566%num(LoCircuit.LoCircuit.next_registers state)))in At;first discriminate At.
 case CaptureGuard:(is_zero(Store.acc 3729%num(LoCircuit.LoCircuit.current_values state)))in At.
 - by left.
 - right. inversion At;subst e. repeat split;try assumption;reflexivity.
Qed.
Lemma output_cases state query output e :EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output state query output=Some e ->output=Some e \/query=Some e.
Proof.
 unfold EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. move=> At.
 case Next:(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers state)))in At;first discriminate At.
 case CaptureGuard:(is_zero(Store.acc 3724%num(LoCircuit.LoCircuit.current_values state)))in At.
 - by left.
 - by right.
Qed.
Theorem capture_earlier q choices k states tokens stores entry labels cache query output :
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices k states tokens stores entry labels cache query output ->
 forall e,query=Some e \/output=Some e ->EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e<k.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate];move=> e At.
 - destruct At;discriminate.
 - destruct At as[Query|Output].
   + have[Old|[CaptureGuard[Busy New]]]:=query_cases _ _ _ _ _ Query.
     * exact(ltn_trans(IH e(or_introl Old))(ltnSn k)).
     * subst e. exact(ltnSn k).
   + have[Old|Old]:=output_cases _ _ _ _ Output.
     * exact(ltn_trans(IH e(or_intror Old))(ltnSn k)).
     * exact(ltn_trans(IH e(or_introl Old))(ltnSn k)).
Qed.
Definition witnessed q choices current_stores(e:EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop :=
 exists older inputs states tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e))older inputs states,
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e)states tokens stores entry labels cache query output /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens /\
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 (forall id,id<EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e ->current_stores id=stores id).
Lemma record_preserves_witness q choices stores e k store :
 witnessed q choices stores e ->EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e<k ->
 witnessed q choices(EXFunctionHistory.EXFunctionHistory.record_issue k store stores)e.
Proof.
 move=> [older[inputs[states[tokens[pstores[entry[labels[cache[query[output[view[History[Source[Token[Active Maps]]]]]]]]]]]]]]] Age.
 exists older,inputs,states,tokens,pstores,entry,labels,cache,query,output,view.
 split;first exact History. split;first exact Source. split;first exact Token. split;first exact Active.
 move=> id Bound. rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k store stores id(ltn_trans Bound Age)). exact(Maps id Bound).
Qed.
Theorem same_origin_witness q choices k states tokens stores entry labels cache query output :
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices k states tokens stores entry labels cache query output ->
 forall e,query=Some e \/output=Some e ->witnessed q choices stores e.
Proof.
 move=> History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate];move=> e At.
 - destruct At;discriminate.
 - destruct At as[Query|Output].
   + have[Old|[CaptureGuard[Busy New]]]:=query_cases _ _ _ _ _ Query.
     * have Age:=capture_earlier _ _ _ _ _ _ _ _ _ _ _ History e(or_introl Old).
       exact(record_preserves_witness _ _ _ _ _ _(IH e(or_introl Old))Age).
     * subst e. exists older,i0,s0,tokens,stores,entry,labels,cache,query,output,v0.
       split;first exact History. split;first reflexivity. split;first reflexivity. split;first exact CaptureGuard.
       move=> id Bound. exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older _ _ _ _ Bound).
   + have[Old|Old]:=output_cases _ _ _ _ Output.
     * have Age:=capture_earlier _ _ _ _ _ _ _ _ _ _ _ History e(or_intror Old).
       exact(record_preserves_witness _ _ _ _ _ _(IH e(or_intror Old))Age).
     * have Age:=capture_earlier _ _ _ _ _ _ _ _ _ _ _ History e(or_introl Old).
       exact(record_preserves_witness _ _ _ _ _ _(IH e(or_introl Old))Age).
Qed.
Theorem witnessed_cpu_request q choices stores e :witnessed q choices stores e ->
 is_zero(Store.acc 105%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e))=false.
Proof.
 move=> [older[inputs[states[tokens[pstores[entry[labels[cache[query[output[view[History[Source[Token[Active Maps]]]]]]]]]]]]]]].
 rewrite Source. exact(DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Active).
Qed.
Print Assumptions same_origin_witness.
Print Assumptions witnessed_cpu_request.
End EXMemoryRequestPipelineWitness.
