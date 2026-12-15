From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceRFStandardSources ReferenceRFIndexedRead ReferenceX0DirectHistory ReferenceMemoryZeroWriteBindings ScalarNodeProjection.
From NutProof Require ReferenceMemoryZeroWriteSourceDirect ReferenceMemoryZeroStoreInstruction ReferenceMemoryZeroStoreValues MemoryZeroStoreInstruction.
Module ReferenceMemoryZeroStore.
Theorem same_history_zero_getter choices k states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 24 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> History Normal Field.
 have Index:=ReferenceMemoryZeroWriteSourceDirect.ReferenceMemoryZeroWriteSourceDirect.normal_zero_index view Normal Field.
 have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read ReferenceMemoryZeroWriteSourceDirect.ReferenceMemoryZeroWriteSourceDirect.data_port view ReferenceMemoryZeroWriteSourceDirect.ReferenceMemoryZeroWriteSourceDirect.port_member.
 change(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Read.
 rewrite Index in Read.
 have Zero:=ReferenceX0DirectHistory.ReferenceX0DirectHistory.actual_view_zero choices k states tokens stores older inputs view History.
 change(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 9763%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Read.
 rewrite Zero in Read.
 have Getter:Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 by exact Read.
 exact Getter.
Qed.
Theorem same_history_zero_write choices k states tokens stores older inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 24 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=>History Pattern SourceZero.
 have Normal:=MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_low_two _ Pattern.
 have Getter:=same_history_zero_getter choices k states tokens stores older inputs view History Normal SourceZero.
 have Compressed:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.normal_store_compressed_zero view Pattern.
 exact(ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.actual_normal_zero view Compressed Getter).
Qed.
Print Assumptions same_history_zero_getter.
Print Assumptions same_history_zero_write.
End ReferenceMemoryZeroStore.
