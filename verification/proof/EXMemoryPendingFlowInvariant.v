From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingQueryCorrespondence EXMemoryPendingControlInitial DUTMemoryQueryAlreadyOutCarry.
Module EXMemoryPendingFlowInvariant.
Definition cpu_credit(cache:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop:=
 exists c,cache=Some c /\LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c))=from_nat 2 0.
Record flow(state:LoCircuit.LoCircuit.module_state)(tokens:EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens)
 (entry:option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)
 (cache query output:option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop:={
 inner_width:size(Store.acc 45243%num(LoCircuit.LoCircuit.current_values state))= 2;
 finish_width:size(Store.acc 3542%num(LoCircuit.LoCircuit.current_values state))= 1;
 query_matches:EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.corresponds entry query;
 output_matches:EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.corresponds entry output;
 credits_separate:query=None \/output=None;
 query_stage:forall c,query=Some c ->
  Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 1 \/Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 2;
 output_stage:forall c,output=Some c ->
  Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 2 /\Store.acc 3542%num(LoCircuit.LoCircuit.current_values state)=[::false];
 cache_stage:cpu_credit cache ->
  Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 2 /\query=None /\output=None /\Store.acc 3542%num(LoCircuit.LoCircuit.current_values state)=[::false];
 idle_stage:Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 0 ->
  query=None /\output=None /\~cpu_credit cache /\Store.acc 3542%num(LoCircuit.LoCircuit.current_values state)=[::false];
 partial_stage:Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 3 ->
  query=None /\output=None /\~cpu_credit cache /\Store.acc 3542%num(LoCircuit.LoCircuit.current_values state)=[::false];
 query_wait_stage:Store.acc 45243%num(LoCircuit.LoCircuit.current_values state)=from_nat 2 1 ->
  output=None /\~cpu_credit cache /\Store.acc 3542%num(LoCircuit.LoCircuit.current_values state)=[::false];
 query_owned:forall c,query=Some c ->exists id,
  EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c=Some id /\
  EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=None
}.
Theorem first_flow choices initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens None None None None.
Proof.
 move=> Initialize.
 have[Outer[Inner Rest]]:=EXMemoryPendingControlInitial.EXMemoryPendingControlInitial.first_physical_control choices initial_inputs initial k inputs states view Initialize.
 have Flag:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.first_edge_idle choices initial_inputs initial(LoFormalExpr.LoFormalExpr.Cycle k)inputs states view DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut Initialize.
 constructor.
 - by rewrite Inner.
 - by rewrite Flag.
 - move=> c Impossible. discriminate Impossible.
 - move=> c Impossible. discriminate Impossible.
 - left. reflexivity.
 - move=> c Impossible. discriminate Impossible.
 - move=> c Impossible. discriminate Impossible.
 - move=>[c[Impossible Chosen]]. discriminate Impossible.
 - move=> Mode. split;first reflexivity. split;first reflexivity. split.
   + move=>[c[Impossible Chosen]]. discriminate Impossible.
   + exact Flag.
 - move=> Mode. rewrite Inner in Mode. discriminate Mode.
 - move=> Mode. rewrite Inner in Mode. discriminate Mode.
 - move=> c Impossible. discriminate Impossible.
Qed.
Print Assumptions first_flow.
End EXMemoryPendingFlowInvariant.
