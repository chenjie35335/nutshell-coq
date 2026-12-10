From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCConcreteCausalLedger IMPCInitialFrontend IMPCExpectedCursorInitial.
From NutProof Require IMPCExecutionCoupledState IMPCActualCausalRoutes IMPCGeneratedCausalLedger.
From NutProof Require IMPCExecutionInitialization IMPCNormalSuccessorFrontier.
Module IMPCNormalFrontierInitialization.
Module InitState:=IMPCExecutionInitialization.IMPCExecutionInitialization.
Module SF:=IMPCNormalSuccessorFrontier.IMPCNormalSuccessorFrontier.
Module Lift:=IMPCReceiptLedgerLift.IMPCReceiptLedgerLift.
Module EC:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.
Module AR:=IMPCActualCausalRoutes.IMPCActualCausalRoutes.
Module Gen:=IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module Concrete:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module I:=IMPCInitialFrontend.IMPCInitialFrontend.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module H:=IMFetchActivePendingHistory.IMFetchActivePendingHistory.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module L:=IMFetchRequestSourceList.IMFetchRequestSourceList.
Module M:=FetchRequestSourceChainMath.FetchRequestSourceChainMath.
Definition first_point:=InitState.first_point.
Arguments first_point choices {initial inputs states} view.
Definition state choices reset_inputs initial whole inputs states
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states)
 (Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial)
 (Eval:LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states)
 (Run:S.execution choices initial whole(first_point choices view)[::]):EC.coupled choices initial whole(first_point choices view).
Proof.
 refine {|EC.ledger:=Gen.empty;EC.generated:=Gen.first choices initial whole(first_point choices view)[::]Run Logic.eq_refl;
 EC.joint:=Lift.joint_lift choices initial whole(first_point choices view)(InitState.initial_joint choices reset_inputs initial whole inputs states view Init Eval Run)|}.
 - exact I.
 - move=>c Member. contradiction.
 - reflexivity.
 - move=>cause Member. contradiction.
 - exact I.
 - exact I.
Defined.
Theorem last_none choices reset_inputs initial whole inputs states view Init Eval Run:
 K.last_retired _ _ _ _ _(EC.joint _ _ _ _(state choices reset_inputs initial whole inputs states view Init Eval Run))=None.
Proof. reflexivity. Qed.
Theorem actual_guarded choices reset_inputs initial whole inputs states view Init Eval Run:
 is_zero(Store.acc 1297%num(A.lane_store view))=true ->
 SF.carries choices initial whole(first_point choices view)(state choices reset_inputs initial whole inputs states view Init Eval Run).
Proof.
 move=>Clear.
 change(low 39(low 39(zeros 39))=low 39(E.initial_shadow(A.lane_store view)).1).
 rewrite/E.initial_shadow Clear. reflexivity.
Qed.
Print Assumptions actual_guarded.
End IMPCNormalFrontierInitialization.
