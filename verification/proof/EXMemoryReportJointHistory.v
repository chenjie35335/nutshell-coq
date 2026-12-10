From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXFunctionHistory DUTMemoryReportWidthOwnerStep DUTMemoryReportWidthEdge.
Module EXMemoryReportJointHistory.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module H:=EXFunctionHistory.EXFunctionHistory.
Module O:=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.
Record capture := Capture {
 capture_cycle:nat;
 capture_write:bool;
 capture_store:Store.t;
 capture_token:option nat
}.
Definition owner_of(entry:option capture):O.owner :=
 match entry with None=>None | Some e=>Some(capture_cycle e,(capture_write e,capture_store e)) end.
Definition advance k store tokens (entry:option capture) :=
 if is_zero(Store.acc 2%num store) then
 if is_zero(Store.acc 1835%num store) then
 if is_zero(Store.acc 1852%num store) then entry
 else Some(Capture k true store (T.ex_token tokens))
 else Some(Capture k false store (T.ex_token tokens)) else None.
Lemma owner_of_advance k store tokens entry :
 owner_of(advance k store tokens entry)=O.advance k store(owner_of entry).
Proof.
 unfold advance,O.advance. destruct(is_zero(Store.acc 2%num store));last reflexivity.
 destruct(is_zero(Store.acc 1835%num store));last reflexivity.
 destruct(is_zero(Store.acc 1852%num store));reflexivity.
Qed.
Inductive history(choices:F.invalid_choices):nat->C.circuit_state->T.tokens->(nat->option Store.t)->option capture->Prop :=
| history_first : forall initial_inputs initial k inputs states
 (view:V.edge_view choices(F.Cycle k)initial inputs states),
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] initial_inputs true=Some initial ->
 R.eval_module choices(F.Cycle k)1 [::lo_module_0] 0%num [::] initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None
| history_next : forall k older i0 s0 i1 s1 tokens stores entry
 (v0:V.edge_view choices(F.Cycle k)older i0 s0)
 (v1:V.edge_view choices(F.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores entry ->
 R.eval_module choices(F.Cycle k.+1)1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 history choices k.+1 s1 (T.advance_tokens k(L.lane_store v0)tokens)
 (H.record_issue k(L.lane_store v0)stores) (advance k(L.lane_store v0)tokens entry).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env R.eval_module.
Theorem projects_same_origin choices k states tokens stores entry :
 history choices k states tokens stores entry -> H.origin_history choices k states tokens stores.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - exact(H.origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(H.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 IH Evaluate).
Qed.
Theorem same_origin_has_joint choices k states tokens stores :
 H.origin_history choices k states tokens stores -> exists entry,history choices k states tokens stores entry.
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - exists None. exact(history_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [entry Joint].
   exists(advance k(L.lane_store v0)tokens entry).
   exact(history_next choices k older i0 s0 i1 s1 tokens stores entry v0 v1 Joint Evaluate).
Qed.
Theorem current_width_owner choices k states tokens stores entry :
 history choices k states tokens stores entry ->
 exists state,C.state_at [::] states=Some state /\
 O.correspondence(Store.acc 5%num(C.current_values state))(owner_of entry).
Proof.
 intros History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores entry v0 v1 History IH Evaluate].
 - exists(V.view_state view). split;first exact(V.view_root view).
   unfold O.correspondence,owner_of. intros id write source Impossible. discriminate Impossible.
 - destruct IH as [state [Root Width]].
   have Actual:=V.view_root v0. rewrite Root in Actual. inversion Actual;subst state.
   have Next:=O.next_owner_width v0 k (owner_of entry) Width.
   have Carry:=DUTMemoryReportWidthEdge.DUTMemoryReportWidthEdge.current_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1 DUTMemoryReportWidthBindings.DUTMemoryReportWidthBindings.Width.
   exists(V.view_state v1). split;first exact(V.view_root v1).
   rewrite owner_of_advance. change (O.correspondence(Store.acc 5%num(L.lane_store v1))(O.advance k(L.lane_store v0)(owner_of entry))).
   rewrite Carry. exact Next.
Qed.
Print Assumptions projects_same_origin.
Print Assumptions same_origin_has_joint.
Print Assumptions current_width_owner.
End EXMemoryReportJointHistory.
