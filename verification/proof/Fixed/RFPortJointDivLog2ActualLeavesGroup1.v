From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutFixed Require RFPortJointDivLog2ActualBase4 RFPortJointDivLog2LeavesBindingsGroup1.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualLeavesGroup1.





Ltac member:=apply NutFixed.RFPortJointDivLog2LeavesBindingsGroup1.RFPortJointDivLog2LeavesBindingsGroup1.pending;cbn[NutFixed.RFPortJointDivLog2LeavesBindingsGroup1.RFPortJointDivLog2LeavesBindingsGroup1.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem leaf_8:
 TE.vtyp 79998%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79998%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79998%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80008%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80008%num 80005%num 80007%num 80006%num 80004%num 79998%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_9:
 TE.vtyp 79997%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79997%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79997%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80003%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80003%num 80000%num 80002%num 80001%num 79999%num 79997%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_10:
 TE.vtyp 79983%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79983%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79983%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79993%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79993%num 79990%num 79992%num 79991%num 79989%num 79983%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_11:
 TE.vtyp 79982%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79982%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79982%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79988%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79988%num 79985%num 79987%num 79986%num 79984%num 79982%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_12:
 TE.vtyp 79963%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79963%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79963%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79973%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79973%num 79970%num 79972%num 79971%num 79969%num 79963%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_13:
 TE.vtyp 79962%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79962%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79962%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79968%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79968%num 79965%num 79967%num 79966%num 79964%num 79962%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_14:
 TE.vtyp 79948%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79948%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79948%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79958%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79958%num 79955%num 79957%num 79956%num 79954%num 79948%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_15:
 TE.vtyp 79947%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79947%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79947%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79953%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79953%num 79950%num 79952%num 79951%num 79949%num 79947%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_8.
End RFPortJointDivLog2ActualLeavesGroup1.
