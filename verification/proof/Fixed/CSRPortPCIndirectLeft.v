From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortJoint RFPortJointBus RFPortJointReads RFPortJointOperands RFPortJointCycle
 RFPortJointGrant RFPortJointGranted RFPortJointWritePulse RFPortForwardHazard RFPortCSRHistory
 CSRPortPCPulse CSRPortPCXGate CSRPortLoggedPacket CSRPortLoggedGrant CSRPortPCIndirect.
Module CSRPortPCIndirectLeft.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane CSRPortPCPulse.CSRPortPCPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma running {choices phase previous sample states} (v:edge_view choices phase previous sample states):
 fires (lane_store v)=true ->RFForwardHazard.running (lane_store v).
Proof.
 move=> /andP [Off _]. have Snap:=ActualEdgeSnapshot.snap v.
 unfold lane_store in Off. rewrite (path_value Snap _ _ _ _ RFJointWritePulse.wbu)
   (path_value Snap _ _ _ _ CSRPortPCXGate.CSRPortPCXGate.rst) fit_idempotent in Off.
 unfold RFForwardHazard.running,lane_store.
 by rewrite (path_value Snap _ _ _ _ CSRPortLoggedGrant.CSRPortLoggedGrant.reset_path).
Qed.
Definition indexed u past:=exists issue, RFCSRIssue.issued past=Some issue /\
 Store.acc 8503%num issue=[::false] /\
 to_nat (Store.acc 8499%num issue)=to_nat (Store.acc 26367%num u).
Theorem base old (Valid:RFJoint.proved old) choices init start xs final u w x past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 RFJointCycle.all_before old (w::x::past) ->
 is_zero (Store.acc 11610%num u)=false ->fires w=true ->indexed u past ->
 low 39 (CSRPortPCIndirect.CSRPortPCIndirect.base u)=low 39 (Store.acc 76117%num x).
Proof.
 move=> Init Log Earlier Live Fire [issue [Issued [Kind Index]]].
 have [p [prev [i [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [older [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have On:RFForwardHazard.running w by rewrite W;apply running;rewrite -W.
 have Grant:=RFJointGranted.actual _ _ _ _ _ _ _ _ _ false Init Log Live.
 have [stalls [tail [Split Quiet]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
 have G:=RFJointGrant.issued _ _ _ Grant stalls issue tail Split Quiet Issued.
 have Access:RFJointOperands.issued false u w [::] x past.
 { exists stalls,issue,tail. exact (conj Split (conj Issued (conj Kind (conj Index (conj On G))))). }
 have L:Store.acc 30773%num u=Store.acc 76117%num x:=
   RFJointOperands.operand _ Valid _ _ _ _ _ _ _ [::] _ _ false false Init Log Earlier Access.
 by rewrite /CSRPortPCIndirect.CSRPortPCIndirect.base fit_uint_low (low_low _ (Logic.eq_refl true:39<=64)) L.
Qed.
Print Assumptions base.
End CSRPortPCIndirectLeft.
