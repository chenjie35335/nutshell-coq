From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceCompressedLoadReadValid LoadReferenceReceiptHead ReferenceCompressedLoadDataShape ReferenceLDReceiptData.
Module ReferenceCompressedLoadReceiptData.
Theorem actual_leaf_cases op choices k older i0 s0 i1 s1 tokens stores entry records
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry records ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 Store.acc(ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.calculate op(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after))(ReferenceLDReceiptData.ReferenceLDReceiptData.input_head(ActualRegisterLane.ActualRegisterLane.lane_store after)value)).
Proof.
 move=>Load History Run.
 have Cases:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry records before after History Run.
 destruct Cases as[Empty|[label[value[tail[Records Raw]]]]];first by left.
 right. exists label,value,tail. split;first exact Records.
 by rewrite(ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.actual_leaf after op Load)Raw.
Qed.
Theorem actual_head_leaf op choices k older i0 s0 i1 s1 tokens stores entry label value tail
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry((label,value)::tail) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc(ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after)=
 ReferenceCompressedLoadDataShape.ReferenceCompressedLoadDataShape.calculate op(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc(ReferenceCompressedMemoryVirtualAddress.ReferenceCompressedMemoryVirtualAddress.virtual_leaf op)(ActualRegisterLane.ActualRegisterLane.lane_store after))value).
Proof.
 move=>Load History Run Selected.
 have Read:=ReferenceCompressedLoadReadValid.ReferenceCompressedLoadReadValid.actual_read_valid after op Load Selected.
 have Cases:=actual_leaf_cases op choices k older i0 s0 i1 s1 tokens stores entry((label,value)::tail)before after Load History Run.
 destruct Cases as[Empty|[l[v[t[Records Data]]]]];first discriminate Empty.
 injection Records as Label Value Tail. subst l. subst v. subst t.
 by rewrite /ReferenceLDReceiptData.ReferenceLDReceiptData.input_head Read in Data.
Qed.
End ReferenceCompressedLoadReceiptData.
