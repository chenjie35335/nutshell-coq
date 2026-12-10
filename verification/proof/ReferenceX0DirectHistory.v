From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceX0DirectRegisterView ReferenceX0DirectStep EXFunctionHistory ActualFlatEdgeView ActualRegisterLane.
Module ReferenceX0DirectHistory.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem same_history_zero choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists state, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 Store.acc (9763%num)(LoCircuit.LoCircuit.current_values state)=nseq 64 false /\
 Store.acc (9763%num)(LoCircuit.LoCircuit.next_registers state)=nseq 64 false.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IH Evaluate].
 - have Zero:=ReferenceX0DirectRegisterView.ReferenceX0DirectRegisterView.first_current_zero choices initial_inputs initial _ inputs states view Initialize.
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   split; first exact Zero. exact (ReferenceX0DirectStep.ReferenceX0DirectStep.next_zero view Zero).
 - destruct IH as [state [Root [Current Next]]].
   have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   have Zero:Store.acc (9763%num)(ActualRegisterLane.ActualRegisterLane.lane_store v1)=nseq 64 false.
   { rewrite (ReferenceX0DirectRegisterView.ReferenceX0DirectRegisterView.current_two_views choices _ _ older i0 s0 i1 s1 v0 v1). exact Next. }
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   split; first exact Zero. exact (ReferenceX0DirectStep.ReferenceX0DirectStep.next_zero v1 Zero).
Qed.
Theorem actual_view_zero choices k states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older inputs states) :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 Store.acc (9763%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=nseq 64 false.
Proof.
 move=> History.
 have [state [Root [Zero Next]]]:=same_history_zero choices k states tokens stores History.
 have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Other.
 have Same:=Some_inj Other. subst state. exact Zero.
Qed.
Print Assumptions same_history_zero.
Print Assumptions actual_view_zero.
End ReferenceX0DirectHistory.
