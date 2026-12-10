From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DUTMemoryStoreDoubleDataFacts DUTMemoryStoreDoubleDataTypes DUTMemoryStoreDoubleDataControl DUTMemoryReportDataZeroOpaqueBindings ImmediatePayloadNodeSemantics ALUWritebackPipelineContracts.
Module DUTMemoryStoreDoubleData.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Ltac ft:=apply DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type;cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto.
Ltac nt:=apply DUTMemoryStoreDoubleDataTypes.DUTMemoryStoreDoubleDataTypes.node64;cbn[DUTMemoryStoreDoubleDataTypes.DUTMemoryStoreDoubleDataTypes.targets64 List.In];tauto.
Ltac nm:=cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes List.In];tauto.
Ltac gm:=cbn[DUTMemoryStoreDoubleDataControl.DUTMemoryStoreDoubleDataControl.targets List.In];tauto.
Theorem idle_double_data {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true;true] ->
 Store.acc 95%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Idle Size.
 have G44911:=DUTMemoryStoreDoubleDataControl.DUTMemoryStoreDoubleDataControl.guard_value view 44911%num[::true]Idle Size ltac:(gm).
 have G45457:=DUTMemoryStoreDoubleDataControl.DUTMemoryStoreDoubleDataControl.guard_value view 45457%num[::false]Idle Size ltac:(gm).
 have G45455:=DUTMemoryStoreDoubleDataControl.DUTMemoryStoreDoubleDataControl.guard_value view 45455%num[::false]Idle Size ltac:(gm).
 have G45453:=DUTMemoryStoreDoubleDataControl.DUTMemoryStoreDoubleDataControl.guard_value view 45453%num[::false]Idle Size ltac:(gm).
 have G45451:=DUTMemoryStoreDoubleDataControl.DUTMemoryStoreDoubleDataControl.guard_value view 45451%num[::true]Idle Size ltac:(gm).
 have V7955:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 7955%num 7572%num ltac:(ft)ltac:(nm).
 have[_ V41413]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41413%num 7955%num 63 0(DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.equation view 41413%num _ ltac:(nm)).
 rewrite V7955 DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.extract_fit64 in V41413.
 have V41567:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 41567%num 41413%num ltac:(ft)ltac:(nm).
 have V44949:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_refs view 44949%num 44911%num 41567%num 45023%num ltac:(ft)ltac:(ft)G44911 ltac:(nm).
 have V44950:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 44950%num 44949%num ltac:(ft)ltac:(nm).
 have V45450:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45450%num 45457%num 45456%num false ltac:(nt)G45457 ltac:(nm).
 have V45449:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45449%num 45455%num 45454%num false ltac:(nt)G45455 ltac:(nm).
 have V45447:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45447%num 45453%num 45452%num false ltac:(nt)G45453 ltac:(nm).
 have V45445:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45445%num 45451%num 44950%num true ltac:(ft)G45451 ltac:(nm).
 have V45448:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_value view 45448%num 45450%num 45449%num ltac:(nt)ltac:(nt)ltac:(nm).
 rewrite V45450 V45449 in V45448.
 change(Store.acc 45448%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V45448.
 have V45446:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_value view 45446%num 45448%num 45447%num ltac:(nt)ltac:(nt)ltac:(nm).
 rewrite V45448 V45447 in V45446.
 change(Store.acc 45446%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V45446.
 have V45262:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_value view 45262%num 45446%num 45445%num ltac:(nt)ltac:(nt)ltac:(nm).
 rewrite V45446 V45445 DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_zero_fit ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in V45262.
 have V45250:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 45250%num 45262%num ltac:(nt)ltac:(nm).
 have V44976:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 44976%num 45250%num ltac:(ft)ltac:(nm).
 have V41686:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 41686%num 44976%num ltac:(ft)ltac:(nm).
 have V8169:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 8169%num 41686%num ltac:(ft)ltac:(nm).
 have V95:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 95%num 8169%num ltac:(ft)ltac:(nm).
 rewrite V95 V8169 V41686 V44976 V45250 V45262 V44950 V44949 V41567 V41413 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Print Assumptions idle_double_data.
End DUTMemoryStoreDoubleData.
