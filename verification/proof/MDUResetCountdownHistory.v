From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXWBCheckerTokenStep EXWBCheckerTokenHistory MDUResetRefillNoRequest.
Module MDUResetCountdownHistory.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma same_store {choices p0 p1 older0 i0 older1 i1 states}
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older0 i0 states)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 older1 i1 states):
 ActualRegisterLane.ActualRegisterLane.lane_store v0=ActualRegisterLane.ActualRegisterLane.lane_store v1.
Proof.
 have A:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0.
 have B:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite A in B.
 have Same:=Some_inj B. exact(f_equal LoCircuit.LoCircuit.current_values Same).
Qed.
Fixpoint quiet_window choices k states remaining:Prop:=match remaining with
 |0=>True
 |S n=>(forall previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states),is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) /\
 (forall inputs after(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states inputs after),
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states inputs false=Some after ->quiet_window choices k.+1 after n)
 end.
Theorem reset_creates_window choices k older i0 s0 i1 s1 tokens stores
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 quiet_window choices k.+1 s1 4.
Proof.
 move=>H E1 Reset. split.
 - move=>previous inputs view. rewrite -(same_store v1 view).
   exact(MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_1_no_request choices k older i0 s0 i1 s1 tokens stores v0 v1 H E1 Reset).
 - move=>i2 s2 v2 E2. split.
   + move=>previous inputs view. rewrite -(same_store v2 view).
     exact(MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_2_no_request choices k older i0 s0 i1 s1 i2 s2 tokens stores v0 v1 v2 H E1 E2 Reset).
   + move=>i3 s3 v3 E3. split.
     * move=>previous inputs view. rewrite -(same_store v3 view).
       exact(MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_3_no_request choices k older i0 s0 i1 s1 i2 s2 i3 s3 tokens stores v0 v1 v2 v3 H E1 E2 E3 Reset).
     * move=>i4 s4 v4 E4. split.
       -- move=>previous inputs view. rewrite -(same_store v4 view).
          exact(MDUResetRefillNoRequest.MDUResetRefillNoRequest.reset_after_4_no_request choices k older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 tokens stores v0 v1 v2 v3 v4 H E1 E2 E3 E4 Reset).
       -- move=>i5 s5 v5 E5. exact I.
Qed.
Definition next_counter store count:=if is_zero(Store.acc 1297%num store)then count.-1 else 4.
Inductive history(choices:LoFormalExpr.LoFormalExpr.invalid_choices):nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->nat->Prop:=
 |first:forall ii initial k inputs states(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]ii true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)0
 |next:forall k older i0 s0 i1 s1 tokens stores count
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history choices k s0 tokens stores count ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 history choices k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)(next_counter(ActualRegisterLane.ActualRegisterLane.lane_store v0)count).
Theorem projects choices k states tokens stores count:
 history choices k states tokens stores count ->EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores count v0 v1 Past IH Eval].
 - exact(EXFunctionHistory.EXFunctionHistory.origin_first choices ii initial k inputs states view Init Eval).
 - exact(EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 IH Eval).
Qed.
Theorem from_origin choices k states tokens stores:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->exists count,history choices k states tokens stores count.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores v0 v1 Past IH Eval].
 - exists 0. exact(first choices ii initial k inputs states view Init Eval).
 - destruct IH as[count H]. exists(next_counter(ActualRegisterLane.ActualRegisterLane.lane_store v0)count).
   exact(next choices k older i0 s0 i1 s1 tokens stores count v0 v1 H Eval).
Qed.
Theorem history_quiet choices k states tokens stores count:
 history choices k states tokens stores count ->quiet_window choices k states count.
Proof.
 move=>H. induction H as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores count v0 v1 Past IH Eval].
 - exact I.
 - unfold next_counter. case Reset:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))).
   + destruct count as[|count];first exact I. exact(proj2 IH i1 s1 v1 Eval).
   + exact(reset_creates_window choices k older i0 s0 i1 s1 tokens stores v0 v1(projects choices k s0 tokens stores count Past)Eval Reset).
Qed.
Theorem actual_quiet choices k states tokens stores count previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 history choices k states tokens stores count ->0<count ->is_zero(Store.acc 41551%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>H Positive. have Quiet:=history_quiet choices k states tokens stores count H.
 destruct count as[|count];first discriminate Positive. exact(proj1 Quiet previous inputs view).
Qed.
Print Assumptions reset_creates_window.
Print Assumptions from_origin.
Print Assumptions history_quiet.
Print Assumptions actual_quiet.
End MDUResetCountdownHistory.
