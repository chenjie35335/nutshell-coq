From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone MscratchWriteDataMath MscratchWDataSelectors MscratchWDataImmediate MscratchWDataReferenceMath.
Module CSRProofSupportMscratchRMW.
Lemma fit_width64 word : size (LoCircuit.LoCircuit.fit (Fuint 64) word) = 64.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. Qed.
Lemma dut_zimm_zero {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 extract 19 15 (Store.acc 41537%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 44069%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof. intros Zero. rewrite (MscratchWDataImmediate.MscratchWDataImmediate.actual_zimm view) Zero. reflexivity. Qed.
Theorem dut_csrrs_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 2 ->
 Store.acc 41541%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intros Active Operation Zero.
 rewrite (MscratchWriteDataMath.MscratchWriteDataMath.actual_write_operation view 2 Active ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes;do 2 right;left;reflexivity) Operation).
 unfold MscratchWriteDataMath.MscratchWriteDataMath.operation.
 rewrite Zero.
 have Identity:=orB0 (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite fit_width64 in Identity. exact Identity.
Qed.
Theorem dut_csrrc_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 3 ->
 Store.acc 41541%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intros Active Operation Zero.
 rewrite (MscratchWriteDataMath.MscratchWriteDataMath.actual_write_operation view 3 Active ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes;do 3 right;left;reflexivity) Operation).
 unfold MscratchWriteDataMath.MscratchWriteDataMath.operation.
 rewrite Zero.
 rewrite invB_zeros. have Identity:=andB1 (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite fit_width64 in Identity. exact Identity.
Qed.
Theorem dut_csrrsi_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 6 ->
 extract 19 15 (Store.acc 41537%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intros Active Operation Zero.
 rewrite (MscratchWriteDataMath.MscratchWriteDataMath.actual_write_operation view 6 Active ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes;do 6 right;left;reflexivity) Operation).
 unfold MscratchWriteDataMath.MscratchWriteDataMath.operation.
 rewrite (dut_zimm_zero view Zero).
 have Identity:=orB0 (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite fit_width64 in Identity. exact Identity.
Qed.
Theorem dut_csrrci_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc 43834%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 7 ->
 extract 19 15 (Store.acc 41537%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intros Active Operation Zero.
 rewrite (MscratchWriteDataMath.MscratchWriteDataMath.actual_write_operation view 7 Active ltac:(unfold MscratchWDataSelectors.MscratchWDataSelectors.classes;do 7 right;left;reflexivity) Operation).
 unfold MscratchWriteDataMath.MscratchWriteDataMath.operation.
 rewrite (dut_zimm_zero view Zero).
 rewrite invB_zeros. have Identity:=andB1 (LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num (ActualRegisterLane.ActualRegisterLane.lane_store view))). rewrite fit_width64 in Identity. exact Identity.
Qed.
Theorem reference_csrrs_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 20102%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 19224%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(Store.acc 21139%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Zero. rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_csrrs view) Zero.
 have Identity:=orB0 (Store.acc 21139%num (ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21139 view) in Identity. exact Identity.
Qed.
Theorem reference_csrrc_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 20102%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 18298%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(Store.acc 21409%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Zero. rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_csrrc view) Zero.
 rewrite invB_zeros.
 have Identity:=andB1 (Store.acc 21409%num (ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21409 view) in Identity. exact Identity.
Qed.
Theorem reference_csrrsi_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 ->
 Store.acc 16439%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(Store.acc 21686%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Zero. rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_csrrsi view) Zero.
 change (orB (Store.acc 21686%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) (zeros 64)=(Store.acc 21686%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 have Identity:=orB0 (Store.acc 21686%num (ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21686 view) in Identity. exact Identity.
Qed.
Theorem reference_csrrci_zero_data {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 21679%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 ->
 Store.acc 15509%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=(Store.acc 21956%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Zero. rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_csrrci view) Zero.
 change (andB (Store.acc 21956%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) (ones 64)=(Store.acc 21956%num (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 have Identity:=andB1 (Store.acc 21956%num (ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.width_21956 view) in Identity. exact Identity.
Qed.
Print Assumptions dut_csrrs_zero_data.
Print Assumptions reference_csrrs_zero_data.
Print Assumptions dut_csrrc_zero_data.
Print Assumptions reference_csrrc_zero_data.
Print Assumptions dut_csrrsi_zero_data.
Print Assumptions reference_csrrsi_zero_data.
Print Assumptions dut_csrrci_zero_data.
Print Assumptions reference_csrrci_zero_data.
End CSRProofSupportMscratchRMW.
