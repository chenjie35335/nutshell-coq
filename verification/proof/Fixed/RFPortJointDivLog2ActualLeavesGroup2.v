From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutFixed Require RFPortJointDivLog2ActualBase4 RFPortJointDivLog2LeavesBindingsGroup2.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualLeavesGroup2.





Ltac member:=apply NutFixed.RFPortJointDivLog2LeavesBindingsGroup2.RFPortJointDivLog2LeavesBindingsGroup2.pending;cbn[NutFixed.RFPortJointDivLog2LeavesBindingsGroup2.RFPortJointDivLog2LeavesBindingsGroup2.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem leaf_16:
 TE.vtyp 79916%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79916%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79916%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79926%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79926%num 79923%num 79925%num 79924%num 79922%num 79916%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_17:
 TE.vtyp 79915%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79915%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79915%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79921%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79921%num 79918%num 79920%num 79919%num 79917%num 79915%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_18:
 TE.vtyp 79901%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79901%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79901%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79911%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79911%num 79908%num 79910%num 79909%num 79907%num 79901%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_19:
 TE.vtyp 79900%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79900%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79900%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79906%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79906%num 79903%num 79905%num 79904%num 79902%num 79900%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_20:
 TE.vtyp 79881%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79881%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79881%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79891%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79891%num 79888%num 79890%num 79889%num 79887%num 79881%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_21:
 TE.vtyp 79880%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79880%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79880%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79886%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79886%num 79883%num 79885%num 79884%num 79882%num 79880%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_22:
 TE.vtyp 79866%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79866%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79866%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79876%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79876%num 79873%num 79875%num 79874%num 79872%num 79866%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_23:
 TE.vtyp 79865%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79865%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79865%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79871%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79871%num 79868%num 79870%num 79869%num 79867%num 79865%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_16.
End RFPortJointDivLog2ActualLeavesGroup2.
