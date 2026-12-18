From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring.
Module ActualWireNonzero.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem upstream {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) width sink source positions :
 chain S.table S.base regs width sink source positions ->
 is_zero(Store.acc sink(lane_store view))=false ->
 is_zero(Store.acc source(lane_store view))=false.
Proof.
 move=> Path Live.
 have Link:=path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap view)width sink source positions Path.
 case Zero:(is_zero(Store.acc source(lane_store view))); last reflexivity.
 have Empty:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit (Fuint width) _ Zero.
 have Bad:=Logic.eq_trans(f_equal is_zero Link)Empty.
 rewrite Bad in Live. discriminate Live.
Qed.
Print Assumptions upstream.
End ActualWireNonzero.
