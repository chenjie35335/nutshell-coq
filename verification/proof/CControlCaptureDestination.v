From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ImmediatePayloadNodeSemantics DUTRVCBitwiseClass DUTDestinationControlBindings.
From NutProof Require DUTRVCDestinationLookup DUTBitwiseDestinationTypes DUTBitwiseDestinationPorts DUTRawRegisterIndexSemantics.
From NutProof Require CControlDestinationLookup CControlSourceKinds IMCPCCompressedSuccessorShapes CSRRegisterSourceKindWord.
Module CControlCaptureDestination.
Definition writes op:=match op with CControlCaptureDecode.CControlCaptureDecode.O.CBEQZ|CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>false|_=>true end.
Lemma compressed {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 move=>Pattern. have Low:=IMCPCCompressedSuccessorShapes.IMCPCCompressedSuccessorShapes.compressed _ _ Pattern.
 rewrite /DUTRawRegisterSource.DUTRawRegisterSource.is_compressed /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word CSRRegisterSourceKindWord.CSRRegisterSourceKindWord.checker_low2 /DUTRawRegisterSource.DUTRawRegisterSource.instruction. exact Low.
Qed.

Theorem actual_write_enable {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op :
 CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::writes op].
Proof.
 move=>Pattern Clear.
 have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false.
 change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Class.
 rewrite(CControlSourceKinds.CControlSourceKinds.class_tag view op Pattern Clear)in Class.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have Node:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have[_ Value]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 Node.
 rewrite Value Class. destruct op;reflexivity.
Qed.
Theorem actual_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op :
 CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 CControlDestinationLookup.CControlDestinationLookup.destination op.
Proof.
 intros Pattern Clear.
 have Plain:=compressed view op Pattern.
 have Flag:Store.acc 50011%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] by rewrite(DUTRawRegisterSource.DUTRawRegisterSource.actual_compressed_flag_0 view)Plain.
 have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
 have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
 have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
 have N49999:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_introl Logic.eq_refl))).
 have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
 have [_ A49905]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49905 Logic.eq_refl.
 have [_ A50256]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N50256 Logic.eq_refl.
 have Ident:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite A50256 A49905.
 have Control:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::writes op].
 { rewrite Ident. exact(actual_write_enable view op Pattern Clear). }
 have T50263:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 50263%num(or_introl Logic.eq_refl).
 have T49999:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 49999%num(or_intror(or_introl Logic.eq_refl)).
 have N50262:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 50262%num(@Eprim_unop VarOrder.T(Uextr 11 7)(@Eref VarOrder.T 48390%num))ltac:(apply DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_pending;cbn[DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.control_equation_statements List.In];tauto).
 have T50262:=proj1 N50262. change(TE.vtyp 50262%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5)in T50262.
 have A50262:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] _ _ 50262%num 48390%num 11 7 N50262.
 have [_ A49999]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N49999 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A49999. cbn[LoFirrtl.type_of_fexpr]in A49999.
 rewrite T50263 T50262 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Flag ?zext0 in A49999.
 change(Store.acc 49999%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 50263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in A49999.
 have A49904:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase [::] _ _ 49904%num 50256%num 49999%num T49999 N49904.
 have A50263:=CControlDestinationLookup.CControlDestinationLookup.actual_lookup view op Pattern.
 rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))A49904 Control A49999 A50263.
 destruct op;cbn[is_zero];rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent;reflexivity.
Qed.
Theorem actual_write_port {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op :
 CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3343%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::writes op].
Proof.
 intros Pattern Clear.
 rewrite(proj1(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))(actual_write_enable view op Pattern Clear).
 destruct op;reflexivity.
Qed.
Theorem actual_zero_destination {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 3342%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>NoLink Pattern. case Clear:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite(actual_destination view op Pattern Clear). destruct op;try reflexivity. exfalso. exact(NoLink(erefl _)).
 - have Class:=DUTClassBitPatternTags.DUTClassBitPatternTags.actual_class view false. unfold DUTClassBitPatternTags.DUTClassBitPatternTags.effective_class in Class. rewrite Clear in Class.
   change(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4)in Class.
   have All:=DUTDestinationControlBindings.DUTDestinationControlBindings.actual_equations choices phase previous inputs states view false.
   have N49905:=proj1(List.Forall_forall _ _)All _ (or_introl Logic.eq_refl).
   have N50256:=proj1(List.Forall_forall _ _)All _ (or_intror(or_introl Logic.eq_refl)).
   have N49904:=proj1(List.Forall_forall _ _)All _ (or_intror(or_intror(or_intror(or_introl Logic.eq_refl)))).
   have[_ A49905]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)49905%num 49965%num 2 2 N49905.
   have[_ A50256]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)50256%num 49965%num 2 2 N50256.
   have Ident:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 49905%num(ActualRegisterLane.ActualRegisterLane.lane_store view) by rewrite A50256 A49905.
   have Control:Store.acc 50256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Ident A49905 Class.
   have T49999:=DUTBitwiseDestinationTypes.DUTBitwiseDestinationTypes.actual_type5 view 49999%num(or_intror(or_introl Logic.eq_refl)).
   have Gate:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.zero_right_gate choices phase[::]_ _ 49904%num 50256%num 49999%num T49999 N49904.
   rewrite(proj2(DUTBitwiseDestinationPorts.DUTBitwiseDestinationPorts.actual_ports view))Gate Control. reflexivity.
Qed.
End CControlCaptureDestination.
