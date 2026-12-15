From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2ActualBase4 MDUDividerLog2LeavesBindingsGroup1.
Module MDUDividerLog2ActualLeavesGroup1.





Ltac member:=apply NutProof.MDUDividerLog2LeavesBindingsGroup1.MDUDividerLog2LeavesBindingsGroup1.pending;cbn[NutProof.MDUDividerLog2LeavesBindingsGroup1.MDUDividerLog2LeavesBindingsGroup1.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem leaf_8:
 TE.vtyp 44783%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44783%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44783%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44793%num 44790%num 44792%num 44791%num 44789%num 44783%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_9:
 TE.vtyp 44782%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44782%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44788%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44788%num 44785%num 44787%num 44786%num 44784%num 44782%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_10:
 TE.vtyp 44768%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44768%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44778%num 44775%num 44777%num 44776%num 44774%num 44768%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_11:
 TE.vtyp 44767%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44767%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44767%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44773%num 44770%num 44772%num 44771%num 44769%num 44767%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_12:
 TE.vtyp 44748%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44748%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44758%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44758%num 44755%num 44757%num 44756%num 44754%num 44748%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_13:
 TE.vtyp 44747%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44747%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44753%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44753%num 44750%num 44752%num 44751%num 44749%num 44747%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_14:
 TE.vtyp 44733%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44733%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44733%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44743%num 44740%num 44742%num 44741%num 44739%num 44733%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_15:
 TE.vtyp 44732%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44732%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44732%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44738%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44738%num 44735%num 44737%num 44736%num 44734%num 44732%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_8.
End MDUDividerLog2ActualLeavesGroup1.
