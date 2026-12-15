From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2ActualBase4 MDUDividerLog2LeavesBindingsGroup3.
Module MDUDividerLog2ActualLeavesGroup3.





Ltac member:=apply NutProof.MDUDividerLog2LeavesBindingsGroup3.MDUDividerLog2LeavesBindingsGroup3.pending;cbn[NutProof.MDUDividerLog2LeavesBindingsGroup3.MDUDividerLog2LeavesBindingsGroup3.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem leaf_24:
 TE.vtyp 44626%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44626%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44636%num 44633%num 44635%num 44634%num 44632%num 44626%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_25:
 TE.vtyp 44625%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44625%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44625%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44631%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44631%num 44628%num 44630%num 44629%num 44627%num 44625%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_26:
 TE.vtyp 44611%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44611%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44611%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44621%num 44618%num 44620%num 44619%num 44617%num 44611%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_27:
 TE.vtyp 44610%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44616%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44616%num 44613%num 44615%num 44614%num 44612%num 44610%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_28:
 TE.vtyp 44591%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44601%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44601%num 44598%num 44600%num 44599%num 44597%num 44591%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_29:
 TE.vtyp 44590%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44590%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44590%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44596%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44596%num 44593%num 44595%num 44594%num 44592%num 44590%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_30:
 TE.vtyp 44576%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44576%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44586%num 44583%num 44585%num 44584%num 44582%num 44576%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
Theorem leaf_31:
 TE.vtyp 44575%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 /\
 size(Store.acc 44575%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 /\
 to_Zpos(Store.acc 44575%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[Typ Value]:=NutProof.MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.actual_base4 view 44581%num 44578%num 44580%num 44579%num 44577%num 44575%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_width _)|exact(NutProof.MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_24.
End MDUDividerLog2ActualLeavesGroup3.
