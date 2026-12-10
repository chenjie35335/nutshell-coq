From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceMemoryZeroWriteValues ReferenceMemoryZeroStoreBindings ReferenceMemoryStoreDoubleDataFacts ReferenceMemoryStoreDoubleDataTypes ImmediatePayloadNodeSemantics.
Module ReferenceMemoryNarrowZeroWrite.
Theorem byte_low_zero {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 7 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 22466%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 8 ->
 Store.acc 9123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 move=> Pattern Low.
 have Typ:=ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.node64 view 22466%num ltac:(cbn[ReferenceMemoryStoreDoubleDataTypes.ReferenceMemoryStoreDoubleDataTypes.targets64 List.In];tauto).
 have Node:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 31013%num(@Eref VarOrder.T 22466%num)ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have Source:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)31013%num 22466%num Typ Node.
 have Extract:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30794%num(@Eprim_unop VarOrder.T(Uextr 7 0)(@Eref VarOrder.T 31013%num))ltac:(apply ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.member_pending;cbn[ReferenceMemoryZeroStoreBindings.ReferenceMemoryZeroStoreBindings.statements List.In];tauto).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)30794%num 31013%num 7 0 Extract.
 have Zero:is_zero(Store.acc 30794%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Value Source Low;reflexivity.
 exact(ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.actual_byte_zero view Pattern Zero).
Qed.
Print Assumptions byte_low_zero.
End ReferenceMemoryNarrowZeroWrite.
