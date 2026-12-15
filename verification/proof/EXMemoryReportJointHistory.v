From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXFunctionHistory DUTMemoryReportWidthOwnerStep DUTMemoryReportWidthEdge.
Module EXMemoryReportJointHistory.








Record capture := Capture {
 capture_cycle:nat;
 capture_write:bool;
 capture_store:Store.t;
 capture_token:option nat
}.
Definition owner_of(entry:option capture):NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.owner :=
 match entry with None=>None | Some e=>Some(capture_cycle e,(capture_write e,capture_store e)) end.
Definition advance k store tokens (entry:option capture) :=
 if is_zero(Store.acc 2%num store) then
 if is_zero(Store.acc 1835%num store) then
 if is_zero(Store.acc 1852%num store) then entry
 else Some(Capture k true store (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens))
 else Some(Capture k false store (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)) else None.
Lemma owner_of_advance k store tokens entry :
 owner_of(advance k store tokens entry)=NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance k store(owner_of entry).
Proof.
 unfold advance,NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance. destruct(is_zero(Store.acc 2%num store));last reflexivity.
 destruct(is_zero(Store.acc 1835%num store));last reflexivity.
 destruct(is_zero(Store.acc 1852%num store));reflexivity.
Qed.
Inductive history(choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices):nat->firrtl.LoCircuit.LoCircuit.circuit_state->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option capture->Prop :=
| history_first : forall initial_inputs initial k inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)1 [::lo_module_0] 0%num [::] initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None
| history_next : forall k older i0 s0 i1 s1 tokens stores entry
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores entry ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 history choices k.+1 s1 (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)stores) (advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry).
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem projects_same_origin choices k states tokens stores entry :
 history choices k states tokens stores entry -> NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - exact(NutProof.EXFunctionHistory.EXFunctionHistory.origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(NutProof.EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 IH Evaluate).
Qed.
Theorem same_origin_has_joint choices k states tokens stores :
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores -> exists entry,history choices k states tokens stores entry.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exists None. exact(history_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [entry Joint].
   exists(advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry).
   exact(history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1 Joint Evaluate).
Qed.
Theorem current_width_owner choices k states tokens stores entry :
 history choices k states tokens stores entry ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence(Store.acc 5%num(firrtl.LoCircuit.LoCircuit.current_values state))(owner_of entry).
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   unfold NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence,owner_of. intros id write source Impossible. discriminate Impossible.
 - destruct IH as [state [Root Width]].
   have Actual:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Actual. inversion Actual;subst state.
   have Next:=NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.next_owner_width v0 k (owner_of entry) Width.
   have Carry:=DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.current_carry choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width.
   exists(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split;first exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   rewrite owner_of_advance. change (NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.correspondence(Store.acc 5%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1))(NutProof.DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)(owner_of entry))).
   rewrite Carry. exact Next.
Qed.
Print Assumptions projects_same_origin.
Print Assumptions same_origin_has_joint.
Print Assumptions current_width_owner.
End EXMemoryReportJointHistory.
