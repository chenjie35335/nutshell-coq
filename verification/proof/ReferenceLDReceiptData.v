From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require LoadDataReceiptHistory LoadReferenceReceiptHead ReferenceLDDataShape CheckerLDReferenceEffect.
Module ReferenceLDReceiptData.









Definition input_head store value:=if is_zero(Store.acc 8781%num store)then zeros 64 else value.
Definition update_head index store old value:=
 if is_zero(Store.acc 8902%num store)then
 if is_zero(Store.acc 9772%num store)then low 64 old else
 if ((~~is_zero(Store.acc 28449%num store)) && (index==to_nat(Store.acc 15936%num store)))
 then low 64(ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 28509%num store)(input_head store value))else low 64 old
 else from_nat 64 0.
Theorem actual_leaf_cases choices k older i0 s0 i1 s1 tokens stores entry records
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry records ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 Store.acc 28499%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=ReferenceLDDataShape.ReferenceLDDataShape.read_shift(Store.acc 28509%num(ActualRegisterLane.ActualRegisterLane.lane_store after))(input_head(ActualRegisterLane.ActualRegisterLane.lane_store after)value).
Proof.
 move=>History Run.
 have Cases:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry records before after History Run.
 destruct Cases as[Empty|[label[value[tail[Records Raw]]]]];first by left.
 right. exists label,value,tail. split;first exact Records.
 by rewrite(ReferenceLDDataShape.ReferenceLDDataShape.actual_leaf after)Raw.
Qed.
Theorem actual_rf_cases choices k older i0 s0 i1 s1 tokens stores entry records
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry records ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 28347%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 update_head(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store after)
 (Store.acc(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d))(ActualRegisterLane.ActualRegisterLane.lane_store after))value.
Proof.
 move=>History Run Active.
 have Cases:=LoadReferenceReceiptHead.LoadReferenceReceiptHead.actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry records before after History Run.
 destruct Cases as[Empty|[label[value[tail[Records Raw]]]]];first by left.
 right. exists label,value,tail. split;first exact Records.
 move=>d Member. rewrite(CheckerLDReferenceEffect.CheckerLDReferenceEffect.actual_next_lane after d Active Member).
 unfold CheckerLDReferenceEffect.CheckerLDReferenceEffect.update,update_head,input_head. by rewrite Raw.
Qed.
Print Assumptions actual_rf_cases.
End ReferenceLDReceiptData.
