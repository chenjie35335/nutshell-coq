From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution PCPortRegisters
 RFPortJointBusyOrigin RFPortJointTokenBoundary RFPortJointTokenFirst RFPortJointClearHistory
 RFPortJointTokenOutput RFPortJointTokenPriorFault.
From NutFixed Require Import RFPortJointWalkBranch RFPortJointTokenMiss RFPortJointTokenExitFacts.
Module RFJointFaultRisk.
Import ActualFlatEdgeView ActualRegisterLane.
Definition risk (s:Store.t):=
 Store.acc 4936%num s=[::true] \/
 (is_zero (Store.acc 5059%num s)=false /\ RFJointWalkBranch.returned s=true).
Theorem source {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 Store.acc 80464%num (lane_store w)=[::false] \/ risk (lane_store v).
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [_ [h H]]:=RFJointTokenExitFacts.b4936 Snap.
 destruct h;first exact (or_intror (or_introl H)).
 case E:(is_zero (Store.acc 5059%num (lane_store v))).
 - have [A B]:=RFJointTokenMiss.miss Snap H E. left. exact (RFJointTokenPriorFault.preserved v w A B).
 - case Next:(RFJointWalkBranch.returned (lane_store v)).
   + exact (or_intror (or_intror (conj E Next))).
   + have [A B]:=RFJointWalkBranch.miss Snap H Next. left. exact (RFJointTokenPriorFault.preserved v w A B).
Qed.
Print Assumptions source.
End RFJointFaultRisk.
