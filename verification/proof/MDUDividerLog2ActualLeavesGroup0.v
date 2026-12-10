From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2ActualBase4 MDUDividerLog2LeavesBindingsGroup0.
Module MDUDividerLog2ActualLeavesGroup0.
Module A:=MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.
Module B:=MDUDividerLog2LeavesBindingsGroup0.MDUDividerLog2LeavesBindingsGroup0.
Module M:=MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem leaf_0:
 TE.vtyp 44858%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44858%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44858%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44868%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44868%num 44865%num 44867%num 44866%num 44864%num 44858%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_1:
 TE.vtyp 44857%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44857%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44857%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44863%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44863%num 44860%num 44862%num 44861%num 44859%num 44857%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_2:
 TE.vtyp 44843%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44843%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44843%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44853%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44853%num 44850%num 44852%num 44851%num 44849%num 44843%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_3:
 TE.vtyp 44842%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44842%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44842%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44848%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44848%num 44845%num 44847%num 44846%num 44844%num 44842%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_4:
 TE.vtyp 44823%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44823%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44823%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44833%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44833%num 44830%num 44832%num 44831%num 44829%num 44823%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_5:
 TE.vtyp 44822%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44822%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44822%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44828%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44828%num 44825%num 44827%num 44826%num 44824%num 44822%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_6:
 TE.vtyp 44808%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44808%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44808%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44818%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44818%num 44815%num 44817%num 44816%num 44814%num 44808%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_7:
 TE.vtyp 44807%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44807%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44807%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44813%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44813%num 44810%num 44812%num 44811%num 44809%num 44807%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_0.
End MDUDividerLog2ActualLeavesGroup0.
