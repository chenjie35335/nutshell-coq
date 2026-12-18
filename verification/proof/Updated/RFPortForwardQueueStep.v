From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import PCPortQueue.
From NutUpdated Require Import RFPortForwardQueueBanks RFPortForwardQueueRead RFPortForwardQueuePushTypes.
From NutUpdated Require Import RFPortForwardQueuePush.
Module RFPortForwardQueueStep.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 RFPortForwardQueueRead.RFPortForwardQueueRead RFPortForwardQueueBanks.RFPortForwardQueueBanks.
Import RFPortForwardQueuePush.RFPortForwardQueuePush.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma transition b :
 Store.acc (reg b) y = C.fit (Fuint (width b))
   (if is_zero (Store.acc 2%num x) then result b x (view_types v) else Store.acc (initial b) x).
Proof.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have Ini := typed Snap b (initial b) ltac:(by left).
 have Next := typed Snap b (data b) ltac:(right;by left).
 rewrite (carry u b _ (view_root v)) (next v b Ini Next).
 unfold lane_store. rewrite (advance Snap b). reflexivity.
Qed.
Lemma step f : is_zero (Store.acc 2%num x) = true -> forall z,
 retained (z,f) y = match select_source f x (view_types v) with
 | Some p => decoded z p x | None => retained (z,f) x end.
Proof.
 move=> Rst z. unfold retained,fitted. rewrite transition Rst.
 unfold result,decoded,retained,fitted,width. cbn [fst snd].
 case:(select_source f x (view_types v)) => [p|]; by rewrite !fitted_twice.
Qed.
End Edges.

Print Assumptions step.
End RFPortForwardQueueStep.
