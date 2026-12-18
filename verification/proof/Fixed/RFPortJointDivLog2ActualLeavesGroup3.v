From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutFixed Require RFPortJointDivLog2ActualBase4 RFPortJointDivLog2LeavesBindingsGroup3.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualLeavesGroup3.





Ltac member:=apply NutFixed.RFPortJointDivLog2LeavesBindingsGroup3.RFPortJointDivLog2LeavesBindingsGroup3.pending;cbn[NutFixed.RFPortJointDivLog2LeavesBindingsGroup3.RFPortJointDivLog2LeavesBindingsGroup3.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem leaf_24:
 TE.vtyp 79841%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79841%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79841%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79851%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79851%num 79848%num 79850%num 79849%num 79847%num 79841%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_25:
 TE.vtyp 79840%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79840%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79840%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79846%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79846%num 79843%num 79845%num 79844%num 79842%num 79840%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_26:
 TE.vtyp 79826%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79826%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79826%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79836%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79836%num 79833%num 79835%num 79834%num 79832%num 79826%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_27:
 TE.vtyp 79825%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79825%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79825%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79831%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79831%num 79828%num 79830%num 79829%num 79827%num 79825%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_28:
 TE.vtyp 79806%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79806%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79806%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79816%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79816%num 79813%num 79815%num 79814%num 79812%num 79806%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_29:
 TE.vtyp 79805%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79805%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79805%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79811%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79811%num 79808%num 79810%num 79809%num 79807%num 79805%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_30:
 TE.vtyp 79791%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79791%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79791%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79801%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79801%num 79798%num 79800%num 79799%num 79797%num 79791%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_31:
 TE.vtyp 79790%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 79790%num(TLBExecution.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 79790%num(TLBExecution.ActualRegisterLane.lane_store view))=RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 2(Store.acc 79796%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutFixed.RFPortJointDivLog2ActualBase4.RFPortJointDivLog2ActualBase4.actual_base4 view 79796%num 79793%num 79795%num 79794%num 79792%num 79790%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_width _)|exact(NutFixed.RFPortJointDivLog2BitvectorBridge.RFPortJointDivLog2BitvectorBridge.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_24.
End RFPortJointDivLog2ActualLeavesGroup3.
