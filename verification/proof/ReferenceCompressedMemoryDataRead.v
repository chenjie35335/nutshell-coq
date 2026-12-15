From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CompressedMemoryDecodeSelection ReferenceCompressedMemorySources ReferenceCompressedLDReadFields CompressedMemoryLsuInputFields CompressedLDDecodeSelection ReferenceCAndiSources ReferenceRVCBitwiseSources ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI ReferenceImmediateMuxSemantics ReferenceRFIndexedRead ReferenceRFIndexedReadBindings ParameterizedRFTransitionCone LoExpressionFacts.
From NutProof Require ReferenceCompressedMemoryReadFields ReferenceCompressedMemorySPData.
Module ReferenceCompressedMemoryDataRead.
Definition data_read op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW=>26845%num|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD=>23906%num|_=>22466%num end.
Theorem actual_data_read {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=true ->is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(data_read op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(CompressedMemoryLsuInputFields.CompressedMemoryLsuInputFields.data_index op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. destruct op;move=>Store Selected;try discriminate Store.
 - exact(ReferenceCompressedMemoryReadFields.ReferenceCompressedMemoryReadFields.read_CSWdata view Selected).
 - exact(ReferenceCompressedMemoryReadFields.ReferenceCompressedMemoryReadFields.read_CSDdata view Selected).
 - exact(ReferenceCompressedMemorySPData.ReferenceCompressedMemorySPData.read_CSWSP view Selected).
 - exact(ReferenceCompressedMemorySPData.ReferenceCompressedMemorySPData.read_CSDSP view Selected).
Qed.
Print Assumptions actual_data_read.
End ReferenceCompressedMemoryDataRead.
