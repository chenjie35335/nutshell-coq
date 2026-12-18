From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes CSRPortIFUBoundaries CSRPortIFUBoundaryTypes
 ActualEdgeSnapshot CSRPortIFUCacheStateBits.
From NutFixed Require Import CSRPortIFUForce CSRPortIFUForcePop CSRPortIFUBoundaryFacts RFPortJointBits
 CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFMode CSRPortIFUAlignment CSRPortIFUPull.
Module CSRPortIFUForceWhen.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortIFUAlignment.CSRPortIFUAlignment.
Lemma m86918:check_node dictionary lo_module_0_stmt_9825.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (view:edge_view choices phase previous sample states).
Local Notation x:=(lane_store view).
Local Notation snap:=(ActualEdgeSnapshot.snap view).
Local Notation wt:=(CSRPortIFUBoundaryTypes.CSRPortIFUBoundaryTypes.widths snap).
Lemma force:Store.acc 86874%num x=[::false;true;false] ->more x=true ->
 NBitsDef.extract 2 0 (Store.acc 81779%num x)=[::false;false;true] ->
 Store.acc 86885%num x=[::true].
Proof.
 move=> O Next PN.
 have [a [b [c [r [u [v [j [t [D [R [B [_ [M _]]]]]]]]]]]]]:=
   CSRPortIFUBoundaryFacts.CSRPortIFUBoundaryFacts.actual view.
 rewrite O in D. inversion D;subst a b c.
 have [P [Y _]]:=RFJointBits.raw snap 86921%num 81779%num 2 0 CSRPortIFUForce.CSRPortIFUForce.m86921.
 have [Q [Z _]]:=RFJointBits.raw snap 86918%num 81715%num 1 1 m86918.
 unfold lane_store in PN,B. rewrite PN in Y. rewrite B in Z.
 have H:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (view_types view) x
  (CSRPortIFUForcePop.CSRPortIFUForcePop.frontier false true false r false false true v).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,CSRPortIFUForcePop.CSRPortIFUForcePop.frontier.
   constructor;first exact (conj (wt 86874%num 3 ltac:(vm_compute;reflexivity)) O).
   constructor;first exact (conj (wt 86792%num 1 ltac:(vm_compute;reflexivity)) R).
   constructor;first exact (conj P Y).
   constructor;first exact (conj Q Z).
   constructor. }
 have [_ Raw]:=CSRPortIFUForcePop.CSRPortIFUForcePop.control_value view _ _ _ _ _ _ _ _ 86885%num (Fuint 1) _ H (or_introl Logic.eq_refl).
 have T:=proj2 (andP Next). rewrite M in T. destruct r,v;try discriminate T;exact Raw.
Qed.
Theorem forced m:here m=true ->routing m x ->
 Store.acc 86874%num x=[::false;true;false] ->more x=true ->
 NBitsDef.extract 2 0 (Store.acc 81779%num x)=[::false;false;true] ->deq x=true.
Proof.
 move=> Here Route O More PN.
 have On:=force O More PN. have F:=proj1 (andP More).
 rewrite Route F /CSRPortIFUPull.CSRPortIFUPull.gate /CSRPortIFUPull.CSRPortIFUPull.flag On.
 destruct m;try discriminate Here;by case:(lsb (Store.acc 86878%num x)).
Qed.
End Edge.
Print Assumptions forced.
End CSRPortIFUForceWhen.
