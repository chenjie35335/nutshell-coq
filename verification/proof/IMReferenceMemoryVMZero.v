From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMReferenceMemoryVMZeroBindings ReferenceInstructionNormalization ReferenceInstructionNormalizationBindings MscratchWriteOwnerSignal ParameterizedRFTransitionCone.
Module IMReferenceMemoryVMZero.






Definition gates:seq VarOrder.T:=[::30831%num;30607%num;30358%num;28158%num;32547%num;32204%num;31845%num;28508%num;31485%num;31181%num;28864%num].
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Ltac member:=apply NutProof.IMReferenceMemoryVMZeroBindings.IMReferenceMemoryVMZeroBindings.pending;cbn[NutProof.IMReferenceMemoryVMZeroBindings.IMReferenceMemoryVMZeroBindings.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_all_vm_off:Store.acc 14638%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 all(fun id=>is_zero(Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))gates=true.
Proof.
 move=>Root.
 have SourceType:=NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.wire_type view 9650%num(Fuint 64)ltac:(cbn[ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.wires List.In];tauto).
 have[RootType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 14638%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14638%num (@Eref VarOrder.T (9650%num))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 14638%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 9650%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))in RootType. rewrite SourceType in RootType.
 have[T31011 V31011]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 31011%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 31011%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T31011.
 have[T36703 V36703]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 36703%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 36703%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (31011%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36703.
 have[T36702 V36702]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 36702%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 36702%num (@Eref VarOrder.T (36703%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36702.
 have[T36696 V36696]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 36696%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 36696%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (36702%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36696.
 rewrite RootType in T31011.
 change(TE.vtyp 31011%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T31011.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V31011. cbn[LoFirrtl.type_of_fexpr]in V31011. rewrite RootType Root in V31011. change(Store.acc 31011%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V31011.
 rewrite ?T31011 in T36703.
 change(TE.vtyp 36703%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T36703.
 change(Store.acc 36703%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 31011%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36703.
 rewrite V31011 in V36703. change(Store.acc 36703%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V36703.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V36702. cbn[LoFirrtl.type_of_fexpr]in V36702. rewrite T36703 V36703 in V36702. change(Store.acc 36702%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V36702.
 rewrite ?T36703 in T36702.
 change(TE.vtyp 36702%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T36702.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V36696. cbn[LoFirrtl.type_of_fexpr]in V36696. rewrite T36702 V36702 in V36696.
 have Clear36696:is_zero(Store.acc 36696%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V36696;reflexivity.
 have Z30831:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 30831%num 36696%num 36695%num ltac:(member)Clear36696.
 have[T30787 V30787]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 30787%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30787%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T30787.
 have[T36880 V36880]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 36880%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 36880%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (30787%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36880.
 have[T36879 V36879]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 36879%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 36879%num (@Eref VarOrder.T (36880%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36879.
 have[T36873 V36873]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 36873%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 36873%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (36879%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T36873.
 rewrite RootType in T30787.
 change(TE.vtyp 30787%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T30787.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V30787. cbn[LoFirrtl.type_of_fexpr]in V30787. rewrite RootType Root in V30787. change(Store.acc 30787%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V30787.
 rewrite ?T30787 in T36880.
 change(TE.vtyp 36880%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T36880.
 change(Store.acc 36880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 30787%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V36880.
 rewrite V30787 in V36880. change(Store.acc 36880%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V36880.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V36879. cbn[LoFirrtl.type_of_fexpr]in V36879. rewrite T36880 V36880 in V36879. change(Store.acc 36879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V36879.
 rewrite ?T36880 in T36879.
 change(TE.vtyp 36879%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T36879.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V36873. cbn[LoFirrtl.type_of_fexpr]in V36873. rewrite T36879 V36879 in V36873.
 have Clear36873:is_zero(Store.acc 36873%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V36873;reflexivity.
 have Z30607:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 30607%num 36873%num 36872%num ltac:(member)Clear36873.
 have[T30538 V30538]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 30538%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 30538%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T30538.
 have[T37071 V37071]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37071%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37071%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (30538%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37071.
 have[T37070 V37070]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37070%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37070%num (@Eref VarOrder.T (37071%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37070.
 have[T37064 V37064]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37064%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37064%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (37070%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37064.
 rewrite RootType in T30538.
 change(TE.vtyp 30538%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T30538.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V30538. cbn[LoFirrtl.type_of_fexpr]in V30538. rewrite RootType Root in V30538. change(Store.acc 30538%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V30538.
 rewrite ?T30538 in T37071.
 change(TE.vtyp 37071%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37071.
 change(Store.acc 37071%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 30538%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V37071.
 rewrite V30538 in V37071. change(Store.acc 37071%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37071.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V37070. cbn[LoFirrtl.type_of_fexpr]in V37070. rewrite T37071 V37071 in V37070. change(Store.acc 37070%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37070.
 rewrite ?T37071 in T37070.
 change(TE.vtyp 37070%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37070.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V37064. cbn[LoFirrtl.type_of_fexpr]in V37064. rewrite T37070 V37070 in V37064.
 have Clear37064:is_zero(Store.acc 37064%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V37064;reflexivity.
 have Z30358:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 30358%num 37064%num 37063%num ltac:(member)Clear37064.
 have[T28338 V28338]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 28338%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28338%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T28338.
 have[T37262 V37262]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37262%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37262%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (28338%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37262.
 have[T37261 V37261]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37261%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37261%num (@Eref VarOrder.T (37262%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37261.
 have[T37255 V37255]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37255%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37255%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (37261%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37255.
 rewrite RootType in T28338.
 change(TE.vtyp 28338%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T28338.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V28338. cbn[LoFirrtl.type_of_fexpr]in V28338. rewrite RootType Root in V28338. change(Store.acc 28338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V28338.
 rewrite ?T28338 in T37262.
 change(TE.vtyp 37262%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37262.
 change(Store.acc 37262%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 28338%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V37262.
 rewrite V28338 in V37262. change(Store.acc 37262%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37262.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V37261. cbn[LoFirrtl.type_of_fexpr]in V37261. rewrite T37262 V37262 in V37261. change(Store.acc 37261%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37261.
 rewrite ?T37262 in T37261.
 change(TE.vtyp 37261%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37261.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V37255. cbn[LoFirrtl.type_of_fexpr]in V37255. rewrite T37261 V37261 in V37255.
 have Clear37255:is_zero(Store.acc 37255%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V37255;reflexivity.
 have Z28158:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 28158%num 37255%num 37254%num ltac:(member)Clear37255.
 have[T32727 V32727]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 32727%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32727%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T32727.
 have[T38204 V38204]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38204%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38204%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (32727%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38204.
 have[T38203 V38203]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38203%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38203%num (@Eref VarOrder.T (38204%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38203.
 have[T38197 V38197]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38197%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38197%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (38203%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38197.
 rewrite RootType in T32727.
 change(TE.vtyp 32727%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T32727.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V32727. cbn[LoFirrtl.type_of_fexpr]in V32727. rewrite RootType Root in V32727. change(Store.acc 32727%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V32727.
 rewrite ?T32727 in T38204.
 change(TE.vtyp 38204%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38204.
 change(Store.acc 38204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 32727%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V38204.
 rewrite V32727 in V38204. change(Store.acc 38204%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38204.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V38203. cbn[LoFirrtl.type_of_fexpr]in V38203. rewrite T38204 V38204 in V38203. change(Store.acc 38203%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38203.
 rewrite ?T38204 in T38203.
 change(TE.vtyp 38203%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38203.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V38197. cbn[LoFirrtl.type_of_fexpr]in V38197. rewrite T38203 V38203 in V38197.
 have Clear38197:is_zero(Store.acc 38197%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V38197;reflexivity.
 have Z32547:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 32547%num 38197%num 38196%num ltac:(member)Clear38197.
 have[T32384 V32384]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 32384%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32384%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T32384.
 have[T38395 V38395]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38395%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38395%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (32384%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38395.
 have[T38394 V38394]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38394%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38394%num (@Eref VarOrder.T (38395%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38394.
 have[T38388 V38388]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38388%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38388%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (38394%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38388.
 rewrite RootType in T32384.
 change(TE.vtyp 32384%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T32384.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V32384. cbn[LoFirrtl.type_of_fexpr]in V32384. rewrite RootType Root in V32384. change(Store.acc 32384%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V32384.
 rewrite ?T32384 in T38395.
 change(TE.vtyp 38395%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38395.
 change(Store.acc 38395%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 32384%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V38395.
 rewrite V32384 in V38395. change(Store.acc 38395%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38395.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V38394. cbn[LoFirrtl.type_of_fexpr]in V38394. rewrite T38395 V38395 in V38394. change(Store.acc 38394%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38394.
 rewrite ?T38395 in T38394.
 change(TE.vtyp 38394%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38394.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V38388. cbn[LoFirrtl.type_of_fexpr]in V38388. rewrite T38394 V38394 in V38388.
 have Clear38388:is_zero(Store.acc 38388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V38388;reflexivity.
 have Z32204:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 32204%num 38388%num 38387%num ltac:(member)Clear38388.
 have[T32025 V32025]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 32025%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 32025%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T32025.
 have[T38586 V38586]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38586%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38586%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (32025%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38586.
 have[T38585 V38585]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38585%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38585%num (@Eref VarOrder.T (38586%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38585.
 have[T38579 V38579]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38579%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38579%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (38585%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38579.
 rewrite RootType in T32025.
 change(TE.vtyp 32025%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T32025.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V32025. cbn[LoFirrtl.type_of_fexpr]in V32025. rewrite RootType Root in V32025. change(Store.acc 32025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V32025.
 rewrite ?T32025 in T38586.
 change(TE.vtyp 38586%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38586.
 change(Store.acc 38586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 32025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V38586.
 rewrite V32025 in V38586. change(Store.acc 38586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38586.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V38585. cbn[LoFirrtl.type_of_fexpr]in V38585. rewrite T38586 V38586 in V38585. change(Store.acc 38585%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38585.
 rewrite ?T38586 in T38585.
 change(TE.vtyp 38585%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38585.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V38579. cbn[LoFirrtl.type_of_fexpr]in V38579. rewrite T38585 V38585 in V38579.
 have Clear38579:is_zero(Store.acc 38579%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V38579;reflexivity.
 have Z31845:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 31845%num 38579%num 38578%num ltac:(member)Clear38579.
 have[T28688 V28688]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 28688%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28688%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T28688.
 have[T39336 V39336]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 39336%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39336%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (28688%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T39336.
 have[T39335 V39335]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 39335%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39335%num (@Eref VarOrder.T (39336%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T39335.
 have[T39329 V39329]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 39329%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39329%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (39335%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T39329.
 rewrite RootType in T28688.
 change(TE.vtyp 28688%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T28688.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V28688. cbn[LoFirrtl.type_of_fexpr]in V28688. rewrite RootType Root in V28688. change(Store.acc 28688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V28688.
 rewrite ?T28688 in T39336.
 change(TE.vtyp 39336%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T39336.
 change(Store.acc 39336%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 28688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V39336.
 rewrite V28688 in V39336. change(Store.acc 39336%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V39336.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V39335. cbn[LoFirrtl.type_of_fexpr]in V39335. rewrite T39336 V39336 in V39335. change(Store.acc 39335%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V39335.
 rewrite ?T39336 in T39335.
 change(TE.vtyp 39335%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T39335.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V39329. cbn[LoFirrtl.type_of_fexpr]in V39329. rewrite T39335 V39335 in V39329.
 have Clear39329:is_zero(Store.acc 39329%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V39329;reflexivity.
 have Z28508:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 28508%num 39329%num 39328%num ltac:(member)Clear39329.
 have[T31665 V31665]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 31665%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 31665%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T31665.
 have[T38777 V38777]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38777%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38777%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (31665%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38777.
 have[T38776 V38776]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38776%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38776%num (@Eref VarOrder.T (38777%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38776.
 have[T38770 V38770]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38770%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38770%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (38776%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38770.
 rewrite RootType in T31665.
 change(TE.vtyp 31665%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T31665.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V31665. cbn[LoFirrtl.type_of_fexpr]in V31665. rewrite RootType Root in V31665. change(Store.acc 31665%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V31665.
 rewrite ?T31665 in T38777.
 change(TE.vtyp 38777%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38777.
 change(Store.acc 38777%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 31665%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V38777.
 rewrite V31665 in V38777. change(Store.acc 38777%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38777.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V38776. cbn[LoFirrtl.type_of_fexpr]in V38776. rewrite T38777 V38777 in V38776. change(Store.acc 38776%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38776.
 rewrite ?T38777 in T38776.
 change(TE.vtyp 38776%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38776.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V38770. cbn[LoFirrtl.type_of_fexpr]in V38770. rewrite T38776 V38776 in V38770.
 have Clear38770:is_zero(Store.acc 38770%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V38770;reflexivity.
 have Z31485:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 31485%num 38770%num 38769%num ltac:(member)Clear38770.
 have[T31361 V31361]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 31361%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 31361%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T31361.
 have[T38954 V38954]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38954%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38954%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (31361%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38954.
 have[T38953 V38953]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38953%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38953%num (@Eref VarOrder.T (38954%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38953.
 have[T38947 V38947]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 38947%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 38947%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (38953%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T38947.
 rewrite RootType in T31361.
 change(TE.vtyp 31361%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T31361.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V31361. cbn[LoFirrtl.type_of_fexpr]in V31361. rewrite RootType Root in V31361. change(Store.acc 31361%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V31361.
 rewrite ?T31361 in T38954.
 change(TE.vtyp 38954%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38954.
 change(Store.acc 38954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 31361%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V38954.
 rewrite V31361 in V38954. change(Store.acc 38954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38954.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V38953. cbn[LoFirrtl.type_of_fexpr]in V38953. rewrite T38954 V38954 in V38953. change(Store.acc 38953%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V38953.
 rewrite ?T38954 in T38953.
 change(TE.vtyp 38953%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T38953.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V38947. cbn[LoFirrtl.type_of_fexpr]in V38947. rewrite T38953 V38953 in V38947.
 have Clear38947:is_zero(Store.acc 38947%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V38947;reflexivity.
 have Z31181:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 31181%num 38947%num 38946%num ltac:(member)Clear38947.
 have[T29044 V29044]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 29044%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 29044%num (@Eref VarOrder.T (14638%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T29044.
 have[T39145 V39145]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 39145%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39145%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (29044%num)))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T39145.
 have[T39144 V39144]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 39144%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39144%num (@Eref VarOrder.T (39145%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T39144.
 have[T39138 V39138]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 39138%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 39138%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (39144%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T39138.
 rewrite RootType in T29044.
 change(TE.vtyp 29044%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T29044.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V29044. cbn[LoFirrtl.type_of_fexpr]in V29044. rewrite RootType Root in V29044. change(Store.acc 29044%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V29044.
 rewrite ?T29044 in T39145.
 change(TE.vtyp 39145%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T39145.
 change(Store.acc 39145%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 29044%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V39145.
 rewrite V29044 in V39145. change(Store.acc 39145%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V39145.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V39144. cbn[LoFirrtl.type_of_fexpr]in V39144. rewrite T39145 V39145 in V39144. change(Store.acc 39144%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V39144.
 rewrite ?T39145 in T39144.
 change(TE.vtyp 39144%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T39144.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V39138. cbn[LoFirrtl.type_of_fexpr]in V39138. rewrite T39144 V39144 in V39138.
 have Clear39138:is_zero(Store.acc 39138%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V39138;reflexivity.
 have Z28864:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 28864%num 39138%num 39137%num ltac:(member)Clear39138.
 by rewrite /gates /= Z30831 Z30607 Z30358 Z28158 Z32547 Z32204 Z31845 Z28508 Z31485 Z31181 Z28864.
Qed.
End Actual.
End IMReferenceMemoryVMZero.
Print Assumptions IMReferenceMemoryVMZero.actual_all_vm_off.
