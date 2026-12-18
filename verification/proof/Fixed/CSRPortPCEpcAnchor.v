From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution CSRPortData CSRPortPhysical CSRPortStored
 CSRPortReturnSource CSRPortPCDestination ActualEdgeSnapshot.
Module CSRPortPCEpcAnchor.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortPhysical.CSRPortPhysical CSRPortPCDestination.CSRPortPCDestination
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition source (super:bool):=if super then RSepc else RMepc.
Definition selected s (super:bool):=
 route s=(if super then Supervisor else Machine) /\
 (super=true -> active s 11610%num=true /\ active s 19315%num=false /\ active s 45344%num=true).
Theorem reference {choices phase states st te} (snap:S.snapshot choices phase states st te) super:
 let s:=C.current_values st in selected s super ->
 C.fit (Fuint 64) (Store.acc 19528%num s)=read s (spec (source super)).
Proof.
 move=> s [Dest Gates].
 have D:C.fit (Fuint 64) (Store.acc 19528%num s)=C.fit (Fuint 64) (value s (route s)):=actual snap.
 rewrite D Dest. have V: Store.acc (raw (source super)) s=read s (spec (source super)):=current snap _.
 destruct super;cbn [value source raw] in V |- *.
 - have [Live [Clear En]]:=Gates Logic.eq_refl.
   have A:Store.acc 13541%num s=C.fit (Fuint 64) (Store.acc 21041%num s):=
     CSRPortReturnSource.CSRPortReturnSource.sepc snap Live Clear En.
   by rewrite A V /read /norm !fit_uint_low !(low_low _ (leqnn 64)).
 by rewrite V /read /norm !fit_uint_low !(low_low _ (leqnn 64)).
Qed.
Section Edges.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation z:=(lane_store u).
Theorem paired super:
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 selected z super -> active x 76042%num=false ->
 CSRPortStored.CSRPortStored.prior (source super) p1 (Some s0) s1 ->
 C.fit (Fuint 64) (Store.acc 19528%num z)=read x (register (source super)).
Proof.
 move=> Eval Sel Warm Previous.
 exact (eq_trans (reference (ActualEdgeSnapshot.snap u) _ Sel)
   (CSRPortStored.CSRPortStored.linked v w u _ Previous Warm Eval)).
Qed.
End Edges.
Print Assumptions paired.
End CSRPortPCEpcAnchor.
