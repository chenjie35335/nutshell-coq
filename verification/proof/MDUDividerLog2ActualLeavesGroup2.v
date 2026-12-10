From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2ActualBase4 MDUDividerLog2LeavesBindingsGroup2.
Module MDUDividerLog2ActualLeavesGroup2.
Module A:=MDUDividerLog2ActualBase4.MDUDividerLog2ActualBase4.
Module B:=MDUDividerLog2LeavesBindingsGroup2.MDUDividerLog2LeavesBindingsGroup2.
Module M:=MDUDividerLog2BitvectorBridge.MDUDividerLog2BitvectorBridge.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem leaf_16:
 TE.vtyp 44701%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44701%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44701%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44711%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44711%num 44708%num 44710%num 44709%num 44707%num 44701%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_17:
 TE.vtyp 44700%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44700%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44700%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44706%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44706%num 44703%num 44705%num 44704%num 44702%num 44700%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_18:
 TE.vtyp 44686%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44686%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44686%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44696%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44696%num 44693%num 44695%num 44694%num 44692%num 44686%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_19:
 TE.vtyp 44685%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44685%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44685%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44691%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44691%num 44688%num 44690%num 44689%num 44687%num 44685%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_20:
 TE.vtyp 44666%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44666%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44666%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44676%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44676%num 44673%num 44675%num 44674%num 44672%num 44666%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_21:
 TE.vtyp 44665%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44665%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44665%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44671%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44671%num 44668%num 44670%num 44669%num 44667%num 44665%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_22:
 TE.vtyp 44651%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44651%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44651%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44661%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44661%num 44658%num 44660%num 44659%num 44657%num 44651%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
Theorem leaf_23:
 TE.vtyp 44650%num(V.view_types view)=Fuint 2 /\
 size(Store.acc 44650%num(L.lane_store view))= 2 /\
 to_Zpos(Store.acc 44650%num(L.lane_store view))=MDUDividerLog2Math.MDUDividerLog2Math.index 2(Store.acc 44656%num(L.lane_store view)).
Proof.
 have[Typ Value]:=A.actual_base4 view 44656%num 44653%num 44655%num 44654%num 44652%num 44650%num ltac:(member)ltac:(member)ltac:(member)ltac:(member)ltac:(member).
 split;first exact Typ. rewrite Value. split;[exact(M.encode4_width _)|exact(M.encode4_index _)].
Qed.
End Actual.
Print Assumptions leaf_16.
End MDUDividerLog2ActualLeavesGroup2.
