From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUOffsets CSRPortIFURequests
 CSRPortIFUCursor CSRPortPCFetchFrontier CSRPortIFUPull CSRPortPCIBFBridge.
From NutFixed Require Import CSRPortIFUAlignment CSRPortIFUGoCases CSRPortIFUAddress
 CSRPortPCIBFResult CSRPortPCIBFForecast CSRPortPCIBFOffset.
From NutFixed Require Import CSRPortIFUBoundaryFacts CSRPortPCIBFRegister IBF91Cone IBF91Observation IBF91Protocol RFPortJointBits.
Module CSRPortIFUStuck.
Import CheckerRows.CheckerRows ActualRegisterLane ActualFlatEdgeView
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortIFUAlignment.CSRPortIFUAlignment CSRPortIFUPull.CSRPortIFUPull.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortPCIBFMode.CSRPortPCIBFMode.
Lemma dangerous x m:CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.classes x ->
 Store.acc 86762%num x=code m ->here m=true ->special x=true ->IBF91Cone.dangerous_input x=true.
Proof.
 move=> [a [b [c [r [u [v [j [t [O [R [B [_ [_ [S0 _]]]]]]]]]]]]]] Mode Here Cross.
 have [E Live]:=andP Cross. rewrite S0 in E.
 have Normal:IBF91Cone.idle_or_extra x=true by rewrite /IBF91Cone.idle_or_extra Mode;destruct m;try discriminate Here.
 unfold entering in Live.
 rewrite /IBF91Cone.dangerous_input Normal Live /IBF91Cone.offset_six /IBF91Cone.ordinary32 /IBF91Cone.bit2 O R B.
 destruct a,b,c,r,j;try discriminate E; by destruct u,v,t.
Qed.
Lemma bit_low x m:here m=true ->special x=true ->routing m x ->deq x=false ->
 lsb (Store.acc 86928%num x)=false.
Proof.
 move=> H Cross Route Pop.
 have [E Live]:=andP Cross.
 rewrite /routing /CSRPortIFUPull.CSRPortIFUPull.cross /CSRPortIFUPull.CSRPortIFUPull.normal H /flag E Live in Route.
 case B:(lsb (Store.acc 86928%num x));last reflexivity.
 rewrite B Pop in Route. by case:(fire x && gate m x) Route.
Qed.
Theorem violation {choices phase previous sample states} (v:edge_view choices phase previous sample states) m:
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false=Some states ->
 Store.acc 2%num (lane_store v)=[::false] ->
 Store.acc 86762%num (lane_store v)=code m ->
 here m=true ->special (lane_store v)=true ->routing m (lane_store v) ->deq (lane_store v)=false ->
 ~lo_assert_frontend_ibf_assert_91 choices phase states.
Proof.
 move=> Eval Warm Mode Here Cross Route Pop Check.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have Danger:=dangerous _ _ (CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual v) Mode Here Cross.
 have Bit:=bit_low _ _ Here Cross Route Pop.
 have Proto:=proj1 (IBF91Protocol.evaluation_protocol_iff _ _ _ _ _ _ Eval) Check _ (view_root v).
 have [_ [Idx _]]:=RFJointBits.raw Snap 86928%num 81715%num 3 3 CSRPortIFUPull.CSRPortIFUPull.m86928.
 have Reset:=path_value Snap _ _ _ _ CSRPortPCIBFRegister.CSRPortPCIBFRegister.reset.
 unfold lane_store in Warm,Danger,Bit.
 rewrite /IBF91Cone.protocol Danger Reset Warm /IBF91Cone.bit3 -Idx Bit in Proto. discriminate.
Qed.
Print Assumptions violation.
End CSRPortIFUStuck.
