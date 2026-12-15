From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadDataReceiptHistory LoadReferenceReceiptHead ReferenceNarrowLoadDataMasks ReferenceNarrowLoadDataShape DUTLoadNarrowFormatSelect DUTLoadFormatGuards ReferenceLDDataShape.
Module ReferenceNarrowLoadReceiptData.













Definition input_head store value:=if is_zero(Store.acc 8781%num store)then zeros 64 else value.
Theorem actual_leaf_cases(kind:DUTLoadFormatGuards.DUTLoadFormatGuards.kind) choices k older i0 s0 i1 s1 tokens stores entry records
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry records ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 Store.acc(ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.leaf kind)(ActualRegisterLane.ActualRegisterLane.lane_store after)=DUTLoadNarrowFormatSelect.DUTLoadNarrowFormatSelect.calculate kind(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.address kind)(ActualRegisterLane.ActualRegisterLane.lane_store after))(input_head(ActualRegisterLane.ActualRegisterLane.lane_store after)value)).
Proof.
 move=>History Run.
 have Cases:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry records before after History Run.
 destruct Cases as[Empty|[label[value[tail[Records Raw]]]]];first by left.
 right. exists label,value,tail. split;first exact Records.
 by rewrite(ReferenceNarrowLoadDataMasks.ReferenceNarrowLoadDataMasks.actual_response_leaf after kind)Raw.
Qed.
Print Assumptions actual_leaf_cases.
End ReferenceNarrowLoadReceiptData.
