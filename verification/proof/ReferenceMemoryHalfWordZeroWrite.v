From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceMemoryNarrowZeroValues ReferenceMemoryZeroWriteValues ReferenceMemoryZeroStoreBindings ReferenceMemoryStoreDoubleDataFacts ReferenceMemoryStoreDoubleDataTypes ImmediatePayloadNodeSemantics.
Module ReferenceMemoryHalfWordZeroWrite.
Theorem half_low_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 1(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 15 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 16 ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Pattern Low.
 have Typ:=ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.node64 view 22466%num ltac:(cbn[ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.targets64 List.In];tauto).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30789%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Source:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30789%num 22466%num Typ Node.
 have Extract:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30586%num(@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 30789%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30586%num 30789%num 15 0 Extract.
 have Zero:is_zero(Store.acc 30586%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Value Source Low;reflexivity.
 exact(ReferenceMemoryNarrowZeroValues.ReferenceMemoryNarrowZeroValues.actual_half_zero view Pattern Zero).
Qed.
Theorem word_low_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 31 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 32 ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Pattern Low.
 have Typ:=ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.node64 view 22466%num ltac:(cbn[ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.targets64 List.In];tauto).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30540%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Source:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30540%num 22466%num Typ Node.
 have Extract:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30337%num(@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 30540%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30337%num 30540%num 31 0 Extract.
 have Zero:is_zero(Store.acc 30337%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Value Source Low;reflexivity.
 exact(ReferenceMemoryNarrowZeroValues.ReferenceMemoryNarrowZeroValues.actual_word_zero view Pattern Zero).
Qed.
Print Assumptions half_low_zero.
Print Assumptions word_low_zero.
End ReferenceMemoryHalfWordZeroWrite.
