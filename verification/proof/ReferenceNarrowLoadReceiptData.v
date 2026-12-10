From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadDataReceiptHistory LoadReferenceReceiptHead ReferenceNarrowLoadDataMasks ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect DUTLoadFormatGuards ReferenceLDDataShape CheckerLDReferenceEffect.
Module ReferenceNarrowLoadReceiptData.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module Head:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.
Module D:=ReferenceLDDataShape.ReferenceLDDataShape.
Module Shape:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module Leaf:=ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.
Module N:=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.
Module G:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module E:=CheckerLDReferenceEffect.CheckerLDReferenceEffect.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Definition input_head store value:=if is_zero(Store.acc 8781%num store)then zeros 64 else value.
Theorem actual_leaf_cases(kind:G.kind) choices k older i0 s0 i1 s1 tokens stores entry records
 (before:V.edge_view choices(F.Cycle k)older i0 s0)(after:V.edge_view choices(F.Cycle k.+1)s0 i1 s1):
 H.history choices k s0 tokens stores entry records ->
 R.eval_module choices(F.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 Store.acc(Shape.leaf kind)(A.lane_store after)=N.calculate kind(D.read_shift(Store.acc(Shape.address kind)(A.lane_store after))(input_head(A.lane_store after)value)).
Proof.
 move=>History Run.
 have Cases:=Head.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry records before after History Run.
 destruct Cases as[Empty|[label[value[tail[Records Raw]]]]];first by left.
 right. exists label,value,tail. split;first exact Records.
 by rewrite(Leaf.actual_response_leaf after kind)Raw.
Qed.
Print Assumptions actual_leaf_cases.
End ReferenceNarrowLoadReceiptData.
