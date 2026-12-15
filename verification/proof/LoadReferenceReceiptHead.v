From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadDataReceiptHistory LoadReferenceReceiptInput.
Module LoadReferenceReceiptHead.






Theorem actual_reference_head_cases choices k older i0 s0 i1 s1 tokens stores entry records
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1):
 LoadDataReceiptHistory.LoadDataReceiptHistory.history choices k s0 tokens stores entry records ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 records=[::] \/exists label value tail,records=(label,value)::tail /\
 Store.acc 24316%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=
 if is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))then zeros 64 else value.
Proof.
 move=>History Run.
 have Cases:=LoadDataReceiptHistory.LoadDataReceiptHistory.actual_output_cases choices k older i0 s0 i1 s1 tokens stores entry records before after History Run.
 destruct Cases as[Empty|[label[value[tail[Records Read]]]]];first by left.
 right. exists label,value,tail. split;first exact Records.
 have Widths:=LoadDataReceiptHistory.LoadDataReceiptHistory.actual_widths choices k s0 tokens stores entry records History.
 rewrite Records in Widths.
 have Width:=List.Forall_inv Widths. change(size value=64)in Width.
 rewrite(LoadReferenceReceiptInput.LoadReferenceReceiptInput.actual_input_cases after)Read.
 case:(is_zero(Store.acc 8781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)));first reflexivity.
 exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width).
Qed.
Print Assumptions actual_reference_head_cases.
End LoadReferenceReceiptHead.
