From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DUTMemoryStoreDoubleDataFacts DUTMemoryStoreDoubleDataTypes DUTMemoryStoreFormatControl DUTMemoryReportDataZeroOpaqueBindings ImmediatePayloadNodeSemantics ALUWritebackPipelineContracts.
Module DUTMemoryStoreFormatData.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Ltac ft:=apply DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.field_type;cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.fields List.In];tauto.
Ltac nt:=apply DUTMemoryStoreDoubleDataTypes.DUTMemoryStoreDoubleDataTypes.node64;cbn[DUTMemoryStoreDoubleDataTypes.DUTMemoryStoreDoubleDataTypes.targets64 List.In];tauto.
Ltac nm:=cbn[DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes List.In];tauto.
Ltac gm:=cbn[DUTMemoryStoreFormatControl.DUTMemoryStoreFormatControl.targets List.In];tauto.
Lemma repeat_node {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width word:
 TE.vtyp source(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc source(ActualRegisterLane.ActualRegisterLane.lane_store view)=word ->size word=width ->
 List.In(@Snode VarOrder.T sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T source)(@Eref VarOrder.T source)))DUTMemoryReportDataZeroOpaqueBindings.DUTMemoryReportDataZeroOpaqueBindings.nodes ->
 TE.vtyp sink(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(width+width) /\
 Store.acc sink(ActualRegisterLane.ActualRegisterLane.lane_store view)=cat word word.
Proof.
 move=>Typed Value Width Member.
 have Ref:LoCircuit.LoCircuit.value(@Eref VarOrder.T source)(ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=word by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Value.
 exact(ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)sink(@Eref VarOrder.T source)(@Eref VarOrder.T source)width width word word(erefl true)(erefl true)Typed Typed Ref Ref Width Width(DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.equation view sink _ Member)).
Qed.

Definition repeat2(word:bits):=cat word word.
Definition repeat4(word:bits):=repeat2(repeat2 word).
Definition repeat8(word:bits):=repeat2(repeat4 word).
Definition format(a b:bool)(word:bits):bits:=
 LoCircuit.LoCircuit.fit(Fuint 64)(orB
 (LoCircuit.LoCircuit.fit(Fuint 64)(orB
 (LoCircuit.LoCircuit.fit(Fuint 64)(orB
 (if ~~a && ~~b then LoCircuit.LoCircuit.fit(Fuint 64)(repeat8(extract 7 0 word))else zeros 64)
 (if a && ~~b then LoCircuit.LoCircuit.fit(Fuint 64)(repeat4(extract 15 0 word))else zeros 64)))
 (if ~~a && b then LoCircuit.LoCircuit.fit(Fuint 64)(repeat2(extract 31 0 word))else zeros 64)))
 (if a && b then LoCircuit.LoCircuit.fit(Fuint 64)word else zeros 64)).
Theorem idle_format_data {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)a b:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b] ->
 Store.acc 95%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=format a b(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=> Idle Size.
 have G44911:=DUTMemoryStoreFormatControl.DUTMemoryStoreFormatControl.guard_value view a b 44911%num[::true]Idle Size ltac:(gm).
 have G45457:=DUTMemoryStoreFormatControl.DUTMemoryStoreFormatControl.guard_value view a b 45457%num[::~~a && ~~b]Idle Size ltac:(gm).
 have G45455:=DUTMemoryStoreFormatControl.DUTMemoryStoreFormatControl.guard_value view a b 45455%num[::a && ~~b]Idle Size ltac:(gm).
 have G45453:=DUTMemoryStoreFormatControl.DUTMemoryStoreFormatControl.guard_value view a b 45453%num[::~~a && b]Idle Size ltac:(gm).
 have G45451:=DUTMemoryStoreFormatControl.DUTMemoryStoreFormatControl.guard_value view a b 45451%num[::a && b]Idle Size ltac:(gm).
 have V7955:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 7955%num 7572%num ltac:(ft)ltac:(nm).
 have[_ V41413]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)41413%num 7955%num 63 0(DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.equation view 41413%num _ ltac:(nm)).
 rewrite V7955 DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.extract_fit64 in V41413.
 have V41567:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 41567%num 41413%num ltac:(ft)ltac:(nm).
 have V44949:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_refs view 44949%num 44911%num 41567%num 45023%num ltac:(ft)ltac:(ft)G44911 ltac:(nm).
 have V44950:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 44950%num 44949%num ltac:(ft)ltac:(nm).
 have[T45463 V45463]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45463%num 44950%num 7 0(DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.equation view 45463%num _ ltac:(nm)).
 have W45463:size(extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 8:=size_extract 7 0 _.
 have[T45460 V45460]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45460%num 44950%num 15 0(DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.equation view 45460%num _ ltac:(nm)).
 have W45460:size(extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 16:=size_extract 15 0 _.
 have[T45458 V45458]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45458%num 44950%num 31 0(DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.equation view 45458%num _ ltac:(nm)).
 have W45458:size(extract 31 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))= 32:=size_extract 31 0 _.
 have[T45462 V45462]:=repeat_node view 45462%num 45463%num 8 (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) T45463 V45463 W45463 ltac:(nm).
 have W45462:size(cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 16 by rewrite size_cat W45463;reflexivity.
 have[T45461 V45461]:=repeat_node view 45461%num 45462%num 16 _ T45462 V45462 W45462 ltac:(nm).
 have W45461:size(cat (cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))= 32 by rewrite size_cat W45462;reflexivity.
 have[T45456 V45456]:=repeat_node view 45456%num 45461%num 32 _ T45461 V45461 W45461 ltac:(nm).
 have W45456:size(cat (cat (cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))) (cat (cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (cat (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 7 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))))= 64 by rewrite size_cat W45461;reflexivity.
 have[T45459 V45459]:=repeat_node view 45459%num 45460%num 16 (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) T45460 V45460 W45460 ltac:(nm).
 have W45459:size(cat (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 32 by rewrite size_cat W45460;reflexivity.
 have[T45454 V45454]:=repeat_node view 45454%num 45459%num 32 _ T45459 V45459 W45459 ltac:(nm).
 have W45454:size(cat (cat (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) (cat (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 15 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))= 64 by rewrite size_cat W45459;reflexivity.
 have[T45452 V45452]:=repeat_node view 45452%num 45458%num 32 (extract 31 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) T45458 V45458 W45458 ltac:(nm).
 have W45452:size(cat (extract 31 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) (extract 31 0(Store.acc 44950%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))= 64 by rewrite size_cat W45458;reflexivity.
 have V45450:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45450%num 45457%num 45456%num (~~a && ~~b) ltac:(nt)G45457 ltac:(nm).
 have V45449:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45449%num 45455%num 45454%num (a && ~~b) ltac:(nt)G45455 ltac:(nm).
 have V45447:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45447%num 45453%num 45452%num (~~a && b) ltac:(nt)G45453 ltac:(nm).
 have V45445:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.mux_literal view 45445%num 45451%num 44950%num (a && b) ltac:(ft)G45451 ltac:(nm).
 have V45448:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_value view 45448%num 45450%num 45449%num ltac:(nt)ltac:(nt)ltac:(nm).
 have V45446:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_value view 45446%num 45448%num 45447%num ltac:(nt)ltac:(nt)ltac:(nm).
 have V45262:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_value view 45262%num 45446%num 45445%num ltac:(nt)ltac:(nt)ltac:(nm).
 have V45250:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 45250%num 45262%num ltac:(nt)ltac:(nm).
 have V44976:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 44976%num 45250%num ltac:(ft)ltac:(nm).
 have V41686:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 41686%num 44976%num ltac:(ft)ltac:(nm).
 have V8169:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 8169%num 41686%num ltac:(ft)ltac:(nm).
 have V95:=DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.reference view 95%num 8169%num ltac:(ft)ltac:(nm).
 rewrite V95 V8169 V41686 V44976 V45250 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent V45262 V45446 V45448 V45450 V45449 V45447 V45445 V45456 V45454 V45452 V44950 V44949 V41567 V41413 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 rewrite /format /repeat8 /repeat4 /repeat2 !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. reflexivity.
Qed.
Print Assumptions idle_format_data.
End DUTMemoryStoreFormatData.
