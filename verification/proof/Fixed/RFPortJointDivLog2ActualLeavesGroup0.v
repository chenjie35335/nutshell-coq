From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutFixed Require RFPortJointDivLog2ActualBase4 RFPortJointDivLog2LeavesBindingsGroup0.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualLeavesGroup0.





Ltac member:=apply NutFixed.RFPortJointDivLog2LeavesBindingsGroup0.RFPortJointDivLog2LeavesBindingsGroup0.pending;cbn[NutFixed.RFPortJointDivLog2LeavesBindingsGroup0.RFPortJointDivLog2LeavesBindingsGroup0.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem leaf_0:
 TE.vtyp 80073%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80073%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80073%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80083%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80083%num 80080%num 80082%num 80081%num 80079%num 80073%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_1:
 TE.vtyp 80072%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80072%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80072%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80078%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80078%num 80075%num 80077%num 80076%num 80074%num 80072%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_2:
 TE.vtyp 80058%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80058%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80058%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80068%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80068%num 80065%num 80067%num 80066%num 80064%num 80058%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_3:
 TE.vtyp 80057%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80057%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80057%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80063%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80063%num 80060%num 80062%num 80061%num 80059%num 80057%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_4:
 TE.vtyp 80038%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80038%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80038%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80048%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80048%num 80045%num 80047%num 80046%num 80044%num 80038%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_5:
 TE.vtyp 80037%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80037%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80037%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80043%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80043%num 80040%num 80042%num 80041%num 80039%num 80037%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_6:
 TE.vtyp 80023%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80023%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80023%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80033%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80033%num 80030%num 80032%num 80031%num 80029%num 80023%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_7:
 TE.vtyp 80022%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 80022%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 80022%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 80028%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 80028%num 80025%num 80027%num 80026%num 80024%num 80022%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_0.
End RFPortJointDivLog2ActualLeavesGroup0.
