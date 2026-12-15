From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require IMReferenceMemoryVMZeroBindings ReferenceInstructionNormalization ReferenceInstructionNormalizationBindings MscratchWriteOwnerSignal ParameterizedRFTransitionCone.
From NutTLBAddresses Require AddressBindings.
Module AddressGates.






Definition gates:seq VarOrder.T:=[::23980%num;24318%num;24589%num;24890%num;26919%num;27280%num;27601%num;27901%num].
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_all_vm_off:Store.acc 14638%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 all(fun id=>is_zero(Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))gates=true.
Proof.
 move=>Root.
 have SourceType:=NutProof.ReferenceInstructionNormalization.ReferenceInstructionNormalization.wire_type view 9650%num(Fuint 64)ltac:(cbn[ReferenceInstructionNormalizationBindings.ReferenceInstructionNormalizationBindings.wires List.In];tauto).
 have[RootType _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 14638%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 14638%num (@Eref VarOrder.T (9650%num))(AddressBindings.AddressBindings.statement_by_index 196 Logic.eq_refl))Logic.eq_refl.
 change(TE.vtyp 14638%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.vtyp 9650%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))in RootType. rewrite SourceType in RootType.
 have[T24160 V24160]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 24160%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24160%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 160 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T24160.
 have[T37984 V37984]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37984%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37984%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (24160%num)))(AddressBindings.AddressBindings.statement_by_index 159 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37984.
 have[T37983 V37983]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37983%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37983%num (@Eref VarOrder.T (37984%num))(AddressBindings.AddressBindings.statement_by_index 158 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37983.
 have[T37977 V37977]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37977%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37977%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (37983%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 157 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37977.
 rewrite RootType in T24160.
 change(TE.vtyp 24160%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T24160.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V24160. cbn[LoFirrtl.type_of_fexpr]in V24160. rewrite RootType Root in V24160. change(Store.acc 24160%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V24160.
 rewrite ?T24160 in T37984.
 change(TE.vtyp 37984%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37984.
 change(Store.acc 37984%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 24160%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V37984.
 rewrite V24160 in V37984. change(Store.acc 37984%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37984.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V37983. cbn[LoFirrtl.type_of_fexpr]in V37983. rewrite T37984 V37984 in V37983. change(Store.acc 37983%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37983.
 rewrite ?T37984 in T37983.
 change(TE.vtyp 37983%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37983.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V37977. cbn[LoFirrtl.type_of_fexpr]in V37977. rewrite T37983 V37983 in V37977.
 have Clear37977:is_zero(Store.acc 37977%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V37977;reflexivity.
 have Z23980:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 23980%num 37977%num 37976%num (AddressBindings.AddressBindings.statement_by_index 156 Logic.eq_refl)Clear37977.
 have[T24498 V24498]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 24498%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24498%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 165 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T24498.
 have[T41229 V41229]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41229%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41229%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (24498%num)))(AddressBindings.AddressBindings.statement_by_index 164 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41229.
 have[T41228 V41228]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41228%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41228%num (@Eref VarOrder.T (41229%num))(AddressBindings.AddressBindings.statement_by_index 163 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41228.
 have[T41222 V41222]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41222%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41222%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41228%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 162 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41222.
 rewrite RootType in T24498.
 change(TE.vtyp 24498%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T24498.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V24498. cbn[LoFirrtl.type_of_fexpr]in V24498. rewrite RootType Root in V24498. change(Store.acc 24498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V24498.
 rewrite ?T24498 in T41229.
 change(TE.vtyp 41229%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T41229.
 change(Store.acc 41229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 24498%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V41229.
 rewrite V24498 in V41229. change(Store.acc 41229%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V41229.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V41228. cbn[LoFirrtl.type_of_fexpr]in V41228. rewrite T41229 V41229 in V41228. change(Store.acc 41228%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V41228.
 rewrite ?T41229 in T41228.
 change(TE.vtyp 41228%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T41228.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V41222. cbn[LoFirrtl.type_of_fexpr]in V41222. rewrite T41228 V41228 in V41222.
 have Clear41222:is_zero(Store.acc 41222%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V41222;reflexivity.
 have Z24318:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 24318%num 41222%num 41221%num (AddressBindings.AddressBindings.statement_by_index 161 Logic.eq_refl)Clear41222.
 have[T24769 V24769]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 24769%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 24769%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 170 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T24769.
 have[T37807 V37807]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37807%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37807%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (24769%num)))(AddressBindings.AddressBindings.statement_by_index 169 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37807.
 have[T37806 V37806]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37806%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37806%num (@Eref VarOrder.T (37807%num))(AddressBindings.AddressBindings.statement_by_index 168 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37806.
 have[T37800 V37800]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37800%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37800%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (37806%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 167 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37800.
 rewrite RootType in T24769.
 change(TE.vtyp 24769%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T24769.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V24769. cbn[LoFirrtl.type_of_fexpr]in V24769. rewrite RootType Root in V24769. change(Store.acc 24769%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V24769.
 rewrite ?T24769 in T37807.
 change(TE.vtyp 37807%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37807.
 change(Store.acc 37807%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 24769%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V37807.
 rewrite V24769 in V37807. change(Store.acc 37807%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37807.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V37806. cbn[LoFirrtl.type_of_fexpr]in V37806. rewrite T37807 V37807 in V37806. change(Store.acc 37806%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37806.
 rewrite ?T37807 in T37806.
 change(TE.vtyp 37806%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37806.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V37800. cbn[LoFirrtl.type_of_fexpr]in V37800. rewrite T37806 V37806 in V37800.
 have Clear37800:is_zero(Store.acc 37800%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V37800;reflexivity.
 have Z24589:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 24589%num 37800%num 37799%num (AddressBindings.AddressBindings.statement_by_index 166 Logic.eq_refl)Clear37800.
 have[T25070 V25070]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 25070%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 25070%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 175 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T25070.
 have[T41048 V41048]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41048%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41048%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (25070%num)))(AddressBindings.AddressBindings.statement_by_index 174 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41048.
 have[T41047 V41047]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41047%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41047%num (@Eref VarOrder.T (41048%num))(AddressBindings.AddressBindings.statement_by_index 173 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41047.
 have[T41041 V41041]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 41041%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 41041%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41047%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 172 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T41041.
 rewrite RootType in T25070.
 change(TE.vtyp 25070%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T25070.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V25070. cbn[LoFirrtl.type_of_fexpr]in V25070. rewrite RootType Root in V25070. change(Store.acc 25070%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V25070.
 rewrite ?T25070 in T41048.
 change(TE.vtyp 41048%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T41048.
 change(Store.acc 41048%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 25070%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V41048.
 rewrite V25070 in V41048. change(Store.acc 41048%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V41048.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V41047. cbn[LoFirrtl.type_of_fexpr]in V41047. rewrite T41048 V41048 in V41047. change(Store.acc 41047%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V41047.
 rewrite ?T41048 in T41047.
 change(TE.vtyp 41047%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T41047.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V41041. cbn[LoFirrtl.type_of_fexpr]in V41041. rewrite T41047 V41047 in V41041.
 have Clear41041:is_zero(Store.acc 41041%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V41041;reflexivity.
 have Z24890:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 24890%num 41041%num 41040%num (AddressBindings.AddressBindings.statement_by_index 171 Logic.eq_refl)Clear41041.
 have[T27099 V27099]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 27099%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27099%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 180 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T27099.
 have[T37630 V37630]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37630%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37630%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (27099%num)))(AddressBindings.AddressBindings.statement_by_index 179 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37630.
 have[T37629 V37629]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37629%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37629%num (@Eref VarOrder.T (37630%num))(AddressBindings.AddressBindings.statement_by_index 178 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37629.
 have[T37623 V37623]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37623%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37623%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (37629%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 177 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37623.
 rewrite RootType in T27099.
 change(TE.vtyp 27099%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T27099.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V27099. cbn[LoFirrtl.type_of_fexpr]in V27099. rewrite RootType Root in V27099. change(Store.acc 27099%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V27099.
 rewrite ?T27099 in T37630.
 change(TE.vtyp 37630%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37630.
 change(Store.acc 37630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 27099%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V37630.
 rewrite V27099 in V37630. change(Store.acc 37630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37630.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V37629. cbn[LoFirrtl.type_of_fexpr]in V37629. rewrite T37630 V37630 in V37629. change(Store.acc 37629%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37629.
 rewrite ?T37630 in T37629.
 change(TE.vtyp 37629%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37629.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V37623. cbn[LoFirrtl.type_of_fexpr]in V37623. rewrite T37629 V37629 in V37623.
 have Clear37623:is_zero(Store.acc 37623%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V37623;reflexivity.
 have Z26919:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 26919%num 37623%num 37622%num (AddressBindings.AddressBindings.statement_by_index 176 Logic.eq_refl)Clear37623.
 have[T27460 V27460]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 27460%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27460%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 185 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T27460.
 have[T40870 V40870]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 40870%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 40870%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (27460%num)))(AddressBindings.AddressBindings.statement_by_index 184 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T40870.
 have[T40869 V40869]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 40869%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 40869%num (@Eref VarOrder.T (40870%num))(AddressBindings.AddressBindings.statement_by_index 183 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T40869.
 have[T40863 V40863]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 40863%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 40863%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (40869%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 182 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T40863.
 rewrite RootType in T27460.
 change(TE.vtyp 27460%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T27460.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V27460. cbn[LoFirrtl.type_of_fexpr]in V27460. rewrite RootType Root in V27460. change(Store.acc 27460%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V27460.
 rewrite ?T27460 in T40870.
 change(TE.vtyp 40870%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T40870.
 change(Store.acc 40870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 27460%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V40870.
 rewrite V27460 in V40870. change(Store.acc 40870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V40870.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V40869. cbn[LoFirrtl.type_of_fexpr]in V40869. rewrite T40870 V40870 in V40869. change(Store.acc 40869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V40869.
 rewrite ?T40870 in T40869.
 change(TE.vtyp 40869%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T40869.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V40863. cbn[LoFirrtl.type_of_fexpr]in V40863. rewrite T40869 V40869 in V40863.
 have Clear40863:is_zero(Store.acc 40863%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V40863;reflexivity.
 have Z27280:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 27280%num 40863%num 40862%num (AddressBindings.AddressBindings.statement_by_index 181 Logic.eq_refl)Clear40863.
 have[T27781 V27781]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 27781%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 27781%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 190 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T27781.
 have[T37453 V37453]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37453%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37453%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (27781%num)))(AddressBindings.AddressBindings.statement_by_index 189 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37453.
 have[T37452 V37452]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37452%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37452%num (@Eref VarOrder.T (37453%num))(AddressBindings.AddressBindings.statement_by_index 188 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37452.
 have[T37446 V37446]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 37446%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 37446%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (37452%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 187 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T37446.
 rewrite RootType in T27781.
 change(TE.vtyp 27781%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T27781.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V27781. cbn[LoFirrtl.type_of_fexpr]in V27781. rewrite RootType Root in V27781. change(Store.acc 27781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V27781.
 rewrite ?T27781 in T37453.
 change(TE.vtyp 37453%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37453.
 change(Store.acc 37453%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 27781%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V37453.
 rewrite V27781 in V37453. change(Store.acc 37453%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37453.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V37452. cbn[LoFirrtl.type_of_fexpr]in V37452. rewrite T37453 V37453 in V37452. change(Store.acc 37452%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V37452.
 rewrite ?T37453 in T37452.
 change(TE.vtyp 37452%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T37452.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V37446. cbn[LoFirrtl.type_of_fexpr]in V37446. rewrite T37452 V37452 in V37446.
 have Clear37446:is_zero(Store.acc 37446%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V37446;reflexivity.
 have Z27601:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 27601%num 37446%num 37445%num (AddressBindings.AddressBindings.statement_by_index 186 Logic.eq_refl)Clear37446.
 have[T28081 V28081]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 28081%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 28081%num (@Eref VarOrder.T (14638%num))(AddressBindings.AddressBindings.statement_by_index 195 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T28081.
 have[T40689 V40689]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 40689%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 40689%num (@Eprim_unop VarOrder.T (Uextr 63 60) (@Eref VarOrder.T (28081%num)))(AddressBindings.AddressBindings.statement_by_index 194 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T40689.
 have[T40688 V40688]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 40688%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 40688%num (@Eref VarOrder.T (40689%num))(AddressBindings.AddressBindings.statement_by_index 193 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T40688.
 have[T40682 V40682]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ 40682%num _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 40682%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (40688%num)) (@Econst VarOrder.T (Fuint 4) [:: false; false; false; true]))(AddressBindings.AddressBindings.statement_by_index 192 Logic.eq_refl))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T40682.
 rewrite RootType in T28081.
 change(TE.vtyp 28081%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64)in T28081.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V28081. cbn[LoFirrtl.type_of_fexpr]in V28081. rewrite RootType Root in V28081. change(Store.acc 28081%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64)in V28081.
 rewrite ?T28081 in T40689.
 change(TE.vtyp 40689%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T40689.
 change(Store.acc 40689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(extract 63 60(Store.acc 28081%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in V40689.
 rewrite V28081 in V40689. change(Store.acc 40689%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V40689.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V40688. cbn[LoFirrtl.type_of_fexpr]in V40688. rewrite T40689 V40689 in V40688. change(Store.acc 40688%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in V40688.
 rewrite ?T40689 in T40688.
 change(TE.vtyp 40688%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T40688.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V40682. cbn[LoFirrtl.type_of_fexpr]in V40682. rewrite T40688 V40688 in V40682.
 have Clear40682:is_zero(Store.acc 40682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V40682;reflexivity.
 have Z27901:=MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 27901%num 40682%num 40681%num (AddressBindings.AddressBindings.statement_by_index 191 Logic.eq_refl)Clear40682.
 cbn[gates all]. by rewrite Z23980 Z24318 Z24589 Z24890 Z26919 Z27280 Z27601 Z27901.
Qed.
End Actual.
End AddressGates.
