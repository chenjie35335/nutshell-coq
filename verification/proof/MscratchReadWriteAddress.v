From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchReadMath MscratchReadWriteAddressSignal.
Module MscratchReadWriteAddress.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Theorem active_write_reads_old {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (43834%num) (C.current_values (V.view_state view)))=false ->
 Store.acc (42046%num) (C.current_values (V.view_state view))=
 C.fit (Fuint 64) (Store.acc (41899%num) (C.current_values (V.view_state view))).
Proof. move=> Active. exact (MscratchReadMath.MscratchReadMath.selected_read view (MscratchReadWriteAddressSignal.MscratchReadWriteAddressSignal.write_address view Active)). Qed.
Print Assumptions active_write_reads_old.
End MscratchReadWriteAddress.
