From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCConcreteCausalLedger IMCPCInitialFrontend IMCPCExpectedCursorInitial.
From NutProof Require IMCPCExecutionCoupledState IMCPCActualCausalRoutes IMCPCGeneratedCausalLedger.
From NutProof Require IMCPCExecutionInitialization IMCPCNormalSuccessorFrontier.
Module IMCPCNormalFrontierInitialization.
Definition first_point:=IMCPCExecutionInitialization.IMCPCExecutionInitialization.first_point.
Arguments first_point choices {initial inputs states} view.
Definition state choices reset_inputs initial whole inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states)
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial)
 (Eval:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states)
 (Run:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole(first_point choices view)[::]):IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial whole(first_point choices view).
Proof.
 refine {|IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.empty;IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.generated:=IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.first choices initial whole(first_point choices view)[::]Run Logic.eq_refl;
 IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint:=IMCPCReceiptLedgerLift.IMCPCReceiptLedgerLift.joint_lift choices initial whole(first_point choices view)(IMCPCExecutionInitialization.IMCPCExecutionInitialization.initial_joint choices reset_inputs initial whole inputs states view Init Eval Run)|}.
 - exact I.
 - move=>c Member. contradiction.
 - reflexivity.
 - move=>cause Member. contradiction.
 - exact I.
 - exact I.
Defined.
Theorem last_none choices reset_inputs initial whole inputs states view Init Eval Run:
 IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _(state choices reset_inputs initial whole inputs states view Init Eval Run))=None.
Proof. reflexivity. Qed.
Theorem actual_guarded choices reset_inputs initial whole inputs states view Init Eval Run:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.carries choices initial whole(first_point choices view)(state choices reset_inputs initial whole inputs states view Init Eval Run).
Proof.
 move=>Clear.
 change(low 39(low 39(zeros 39))=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow(ActualRegisterLane.ActualRegisterLane.lane_store view)).1).
 rewrite/IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.initial_shadow Clear. reflexivity.
Qed.
End IMCPCNormalFrontierInitialization.
