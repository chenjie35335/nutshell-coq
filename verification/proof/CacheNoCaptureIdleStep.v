From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require CacheFakeProtocolBindings CacheFakeProtocolFields ReferenceMemoryZeroStoreValues MscratchWriteOwnerSignal MscratchWriteOwnerZero ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module CacheNoCaptureIdleStep.










Definition positions := [::59181;59117;59120;59122;59116;59147;59164;59166].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_59181;lo_module_0_stmt_59117;lo_module_0_stmt_59120;lo_module_0_stmt_59122;lo_module_0_stmt_59116;lo_module_0_stmt_59147;lo_module_0_stmt_59164;lo_module_0_stmt_59166].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter Member).
Qed.
Print Assumptions pending.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma idle_comparisons:
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 5644%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 Store.acc 5636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Idle.
 have Typ:=NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.field_type view 5591%num(Fuint 3)ltac:(cbn[NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.typed_fields List.In];tauto).
 have[_ Equal]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5644%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5644%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 3)[::false;false;false])(@Eref VarOrder.T 5591%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Equal.
 cbn[LoFirrtl.type_of_fexpr]in Equal. rewrite Typ Idle in Equal.
 change(Store.acc 5644%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Equal.
 have[_ Other]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5636%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5636%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5591%num)(@Econst VarOrder.T(Fuint 3)[::true;false;true]))ltac:(member))Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Other.
 cbn[LoFirrtl.type_of_fexpr]in Other. rewrite Typ Idle in Other.
 change(Store.acc 5636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Other.
 exact(conj Equal Other).
Qed.
Theorem idle_response_clear:
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 is_zero(Store.acc 185%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Idle. have[_ Other]:=idle_comparisons Idle.
 have Z5636:is_zero(Store.acc 5636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Other.
 have Z5596:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 5596%num 5636%num 5635%num ltac:(member)Z5636.
 exact(NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 185%num 5596%num Z5596
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 185%num(@Eref VarOrder.T 5596%num)ltac:(eapply NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.connection_pending;cbn[NutProof.CacheFakeProtocolFields.CacheFakeProtocolFields.connections List.In];tauto))).
Qed.
Theorem idle_no_capture_next:
 Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 is_zero(Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 5591%num(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 3.
Proof.
 move=>Idle Hold. have[Select _]:=idle_comparisons Idle.
 have ZState:is_zero(Store.acc 5591%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Idle;exact(zeros_is_zero 3).
 have[_ Capture]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5630%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5630%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 187%num)(@Eref VarOrder.T 156%num))ltac:(member))Logic.eq_refl.
 have[_ Same]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5672%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5672%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 187%num)(@Eref VarOrder.T 156%num))ltac:(member))Logic.eq_refl.
 have Z5672:is_zero(Store.acc 5672%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Same -Capture Hold.
 have Z5669:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 5669%num 5672%num 5671%num ltac:(member)Z5672.
 have Z5643:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5643%num 5669%num 5668%num 5591%num ltac:(rewrite Z5669;exact ZState)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5643%num(@Emux VarOrder.T(@Eref VarOrder.T 5669%num)(@Eref VarOrder.T 5668%num)(@Eref VarOrder.T 5591%num))ltac:(member)).
 have Z5590:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.mux_zero view 5590%num 5644%num 5643%num 5642%num ltac:(rewrite Select;exact Z5643)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5590%num(@Emux VarOrder.T(@Eref VarOrder.T 5644%num)(@Eref VarOrder.T 5643%num)(@Eref VarOrder.T 5642%num))ltac:(member)).
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view 5591%num 3 158%num
 NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_suffix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_prefix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_suffix NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body
 NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_split NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_reg_member NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_before NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_decl_after NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_drive_after.
 rewrite(firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body choices phase[::](firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody 5591%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Logic.eq_refl)in Value.
 have Word:=Some_inj Value.
 have Zero:is_zero(firrtl.LoCircuit.LoCircuit.value NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view))=true.
 { unfold NutProof.CacheFakeProtocolBindings.CacheFakeProtocolBindings.state_driver_body. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
   cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp 5590%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));try reflexivity;
   case:(is_zero(Store.acc 157%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)));
   first[exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext _ _ Z5590)|exact(NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext _ _ Z5590)|apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_zext;reflexivity|apply NutProof.MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_sext;reflexivity]. }
 rewrite Next -Word NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (is_zero_zeros Zero)low_zeros. reflexivity.
Qed.
End Actual.
Print Assumptions idle_response_clear.
Print Assumptions idle_no_capture_next.
End CacheNoCaptureIdleStep.
