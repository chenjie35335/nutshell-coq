From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchWDataMath MscratchWDataSelectors MscratchReadWriteAddress.
Module MscratchWriteDataMath.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition operation (store:Store.t) op := match op with
 | 1=>Store.acc (41541%num) store
 | 2=>orB (C.fit (Fuint 64) (Store.acc (41899%num) store)) (Store.acc (41541%num) store)
 | 3=>andB (C.fit (Fuint 64) (Store.acc (41899%num) store)) (invB (Store.acc (41541%num) store))
 | 5=>Store.acc (44069%num) store
 | 6=>orB (C.fit (Fuint 64) (Store.acc (41899%num) store)) (Store.acc (44069%num) store)
 | 7=>andB (C.fit (Fuint 64) (Store.acc (41899%num) store)) (invB (Store.acc (44069%num) store))
 | _=>zeros 64 end.
Theorem actual_write_operation {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) op :
 is_zero (Store.acc (43834%num) (C.current_values (V.view_state view)))=false ->
 List.In op MscratchWDataSelectors.MscratchWDataSelectors.classes ->
 Store.acc (41539%num) (C.current_values (V.view_state view))=from_nat 7 op ->
 Store.acc (43706%num) (C.current_values (V.view_state view))=
 operation (C.current_values (V.view_state view)) op.
Proof.
 move=> Write Class Op.
 rewrite (MscratchWDataMath.MscratchWDataMath.actual_operation view op Class Op).
 unfold MscratchWDataMath.MscratchWDataMath.operation,operation.
 by rewrite (MscratchReadWriteAddress.MscratchReadWriteAddress.active_write_reads_old view Write).
Qed.
Print Assumptions actual_write_operation.
End MscratchWriteDataMath.
