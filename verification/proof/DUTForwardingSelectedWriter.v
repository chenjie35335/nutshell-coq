From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import UIntForwardingFacts DUTForwardingWriterMatchBindings DUTZeroIndexForwarding ScoreboardSourceBusyView ScoreboardProducerView ScoreboardEXWriterOrigin ScoreboardCoverageBase DUTIssueControlContract EffectiveWriteIntent EffectiveWriteIntentBindings WBUControlFields WBUControlBindings DUTISUOperandNodes DUTISUOperandTypes DUTISUOperandView ReferenceAddPathTypeMembers.
Module DUTForwardingSelectedWriter.







Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma source_member right : List.In (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) [::8099%num;8098%num].
Proof. destruct right; cbn [NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source List.In];tauto. Qed.
Lemma equation_at {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) index sink body :
 index < size dut_isu_operand_statements ->
 nth (@Sskip VarOrder.T) dut_isu_operand_statements index=@Snode VarOrder.T sink body ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) sink body.
Proof.
 move=> Bound Equal.
 have Member:=type_source_nth_member (@Sskip VarOrder.T) dut_isu_operand_statements index Bound.
 rewrite Equal in Member.
 have All:=dut_isu_operand_view_equations choices phase previous inputs states view.
 exact ((proj1 (List.Forall_forall _ _) All) _ Member).
Qed.
Ltac bit_type view := first [apply (DUTZeroIndexForwarding.DUTZeroIndexForwarding.target_type view);cbn [DUTZeroIndexForwarding.DUTZeroIndexForwarding.targets List.In];tauto |
 apply (NutProof.DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.frontier_type view);cbn [dut_isu_operand_type_frontier List.In];tauto].
Ltac front_type view := apply (NutProof.DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.frontier_type view);cbn [dut_isu_operand_type_frontier List.In];tauto.
Theorem ex_selected_ports {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc (8023%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] /\ firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(Store.acc (8021%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true] /\ Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (8019%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct right; cbn [NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]; move=> Selected.
 -
   have E46006:=equation_at view 79 (46006%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num)))) erefl erefl.
   have E46203:=equation_at view 77 (46203%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46216%num)) (@Eref VarOrder.T (46046%num)))) erefl erefl.
   have E46216:=equation_at view 76 (46216%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46218%num)) (@Eref VarOrder.T (46217%num)))) erefl erefl.
   have E46217:=equation_at view 75 (46217%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8098%num)) (@Eref VarOrder.T (8019%num)))) erefl erefl.
   have E46046:=equation_at view 9 (46046%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8021%num)) (@Eref VarOrder.T (8023%num)))) erefl erefl.
   have [FitMatch Unused]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46006%num) (46203%num) (46208%num) ltac:(bit_type view) ltac:(bit_type view) E46006 Selected.
   have Match:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46203%num) _ ltac:(bit_type view) E46203 FitMatch.
   have [FitInner FitProducer]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46203%num) (46216%num) (46046%num) ltac:(bit_type view) ltac:(bit_type view) E46203 Match.
   have Inner:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46216%num) _ ltac:(bit_type view) E46216 FitInner.
   have [Nonzero FitEqual]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46216%num) (46218%num) (46217%num) ltac:(bit_type view) ltac:(bit_type view) E46216 Inner.
   have EqualFlag:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46217%num) _ ltac:(bit_type view) E46217 FitEqual.
   have Producer:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46046%num) _ ltac:(bit_type view) E46046 FitProducer.
   have [Wen Live]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46046%num) (8021%num) (8023%num) ltac:(bit_type view) ltac:(bit_type view) E46046 Producer.
   have [LiveAlias [WenAlias DestAlias]]:=ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases _ _ _ _ _ view.
   have SW:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_width view (8098%num) ltac:(cbn [List.In];tauto).
   have DW:size(Store.acc (8019%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
   { rewrite DestAlias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
   have Same:=NutProof.UIntForwardingFacts.UIntForwardingFacts.equal_five_node_true choices phase [::] _ _ (46217%num) (8098%num) (8019%num) ltac:(front_type view) ltac:(front_type view) SW DW E46217 EqualFlag.
   exact (conj Live (conj Wen Same)).
 -
   have E46007:=equation_at view 15 (46007%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num)))) erefl erefl.
   have E46207:=equation_at view 10 (46207%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46219%num)) (@Eref VarOrder.T (46046%num)))) erefl erefl.
   have E46219:=equation_at view 8 (46219%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46221%num)) (@Eref VarOrder.T (46220%num)))) erefl erefl.
   have E46220:=equation_at view 7 (46220%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8099%num)) (@Eref VarOrder.T (8019%num)))) erefl erefl.
   have E46046:=equation_at view 9 (46046%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (8021%num)) (@Eref VarOrder.T (8023%num)))) erefl erefl.
   have [FitMatch Unused]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46007%num) (46207%num) (46209%num) ltac:(bit_type view) ltac:(bit_type view) E46007 Selected.
   have Match:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46207%num) _ ltac:(bit_type view) E46207 FitMatch.
   have [FitInner FitProducer]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46207%num) (46219%num) (46046%num) ltac:(bit_type view) ltac:(bit_type view) E46207 Match.
   have Inner:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46219%num) _ ltac:(bit_type view) E46219 FitInner.
   have [Nonzero FitEqual]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46219%num) (46221%num) (46220%num) ltac:(bit_type view) ltac:(bit_type view) E46219 Inner.
   have EqualFlag:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46220%num) _ ltac:(bit_type view) E46220 FitEqual.
   have Producer:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46046%num) _ ltac:(bit_type view) E46046 FitProducer.
   have [Wen Live]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46046%num) (8021%num) (8023%num) ltac:(bit_type view) ltac:(bit_type view) E46046 Producer.
   have [LiveAlias [WenAlias DestAlias]]:=ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases _ _ _ _ _ view.
   have SW:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_width view (8099%num) ltac:(cbn [List.In];tauto).
   have DW:size(Store.acc (8019%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
   { rewrite DestAlias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
   have Same:=NutProof.UIntForwardingFacts.UIntForwardingFacts.equal_five_node_true choices phase [::] _ _ (46220%num) (8099%num) (8019%num) ltac:(front_type view) ltac:(front_type view) SW DW E46220 EqualFlag.
   exact (conj Live (conj Wen Same)).
Qed.
Theorem wb_selected_ports {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc (8029%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\ Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (8027%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct right; cbn [NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]; move=> Selected.
 -
   have E46130:=equation_at view 88 (46130%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46200%num)) (@Eref VarOrder.T (46199%num)))) erefl erefl.
   have E46200:=equation_at view 85 (46200%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46210%num)) (@Eref VarOrder.T (8029%num)))) erefl erefl.
   have E46210:=equation_at view 84 (46210%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46212%num)) (@Eref VarOrder.T (46211%num)))) erefl erefl.
   have E46211:=equation_at view 83 (46211%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8098%num)) (@Eref VarOrder.T (8027%num)))) erefl erefl.
   have [FitMatch Unused]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46130%num) (46200%num) (46199%num) ltac:(bit_type view) ltac:(bit_type view) E46130 Selected.
   have Match:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46200%num) _ ltac:(bit_type view) E46200 FitMatch.
   have [FitInner FitQualified]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46200%num) (46210%num) (8029%num) ltac:(bit_type view) ltac:(bit_type view) E46200 Match.
   have Inner:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46210%num) _ ltac:(bit_type view) E46210 FitInner.
   have [Nonzero FitEqual]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46210%num) (46212%num) (46211%num) ltac:(bit_type view) ltac:(bit_type view) E46210 Inner.
   have EqualFlag:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46211%num) _ ltac:(bit_type view) E46211 FitEqual.
   have Qualified:Store.acc (8029%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
   { rewrite (EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view) in FitQualified.
     rewrite (EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view). exact FitQualified. }
   have DestAlias:=WBUControlFields.WBUControlFields.observed_dest view.
   have SW:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_width view (8098%num) ltac:(cbn [List.In];tauto).
   have DW:size(Store.acc (8027%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
   { rewrite DestAlias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
   have Same:=NutProof.UIntForwardingFacts.UIntForwardingFacts.equal_five_node_true choices phase [::] _ _ (46211%num) (8098%num) (8027%num) ltac:(front_type view) ltac:(front_type view) SW DW E46211 EqualFlag.
   exact (conj Qualified Same).
 -
   have E46181:=equation_at view 24 (46181%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46205%num)) (@Eref VarOrder.T (46204%num)))) erefl erefl.
   have E46205:=equation_at view 21 (46205%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46213%num)) (@Eref VarOrder.T (8029%num)))) erefl erefl.
   have E46213:=equation_at view 20 (46213%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46215%num)) (@Eref VarOrder.T (46214%num)))) erefl erefl.
   have E46214:=equation_at view 19 (46214%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (8099%num)) (@Eref VarOrder.T (8027%num)))) erefl erefl.
   have [FitMatch Unused]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46181%num) (46205%num) (46204%num) ltac:(bit_type view) ltac:(bit_type view) E46181 Selected.
   have Match:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46205%num) _ ltac:(bit_type view) E46205 FitMatch.
   have [FitInner FitQualified]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46205%num) (46213%num) (8029%num) ltac:(bit_type view) ltac:(bit_type view) E46205 Match.
   have Inner:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46213%num) _ ltac:(bit_type view) E46213 FitInner.
   have [Nonzero FitEqual]:=NutProof.UIntForwardingFacts.UIntForwardingFacts.and_node_true choices phase [::] _ _ (46213%num) (46215%num) (46214%num) ltac:(bit_type view) ltac:(bit_type view) E46213 Inner.
   have EqualFlag:=NutProof.UIntForwardingFacts.UIntForwardingFacts.fitted_node_true choices phase [::] _ _ (46214%num) _ ltac:(bit_type view) E46214 FitEqual.
   have Qualified:Store.acc (8029%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
   { rewrite (EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view) in FitQualified.
     rewrite (EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write view). exact FitQualified. }
   have DestAlias:=WBUControlFields.WBUControlFields.observed_dest view.
   have SW:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_width view (8099%num) ltac:(cbn [List.In];tauto).
   have DW:size(Store.acc (8027%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
   { rewrite DestAlias NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
   have Same:=NutProof.UIntForwardingFacts.UIntForwardingFacts.equal_five_node_true choices phase [::] _ _ (46214%num) (8099%num) (8027%num) ltac:(front_type view) ltac:(front_type view) SW DW E46214 EqualFlag.
   exact (conj Qualified Same).
Qed.
Lemma selected_positive {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right wb :
 Store.acc (if wb then NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right else NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 0 < to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Selected.
 have [Bound Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view _ (source_member right).
 case Index:(to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=>[|index]; last reflexivity.
 have EncodingZero:=Encoding. rewrite Index in EncodingZero.
 have Zero:Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
 { rewrite -EncodingZero. reflexivity. }
 destruct wb,right; cbn [NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source] in Selected,Zero.
 - have Disabled:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 view Zero.
   rewrite Selected in Disabled. discriminate Disabled.
 - have Disabled:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46181 view Zero.
   rewrite Selected in Disabled. discriminate Disabled.
 - have Disabled:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46006 view Zero.
   rewrite Selected in Disabled. discriminate Disabled.
 - have Disabled:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46007 view Zero.
   rewrite Selected in Disabled. discriminate Disabled.
Qed.
Theorem ex_flag_has_resident_writer {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 0 < to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) < 32 /\
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7680%num) (7588%num) (7586%num)
 (to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=> Selected.
 have Positive:=selected_positive view right false Selected.
 have [Bound Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view _ (source_member right).
 have [Live [Wen Same]]:=ex_selected_ports view right Selected.
 have [LiveAlias [WenAlias DestAlias]]:=ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases _ _ _ _ _ view.
 rewrite LiveAlias (ScoreboardEXWriterOrigin.ScoreboardEXWriterOrigin.ex_valid_observed view) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Live.
 rewrite WenAlias (DUTIssueControlContract.DUTIssueControlContract.observed_wen view) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Wen.
 rewrite (DUTIssueControlContract.DUTIssueControlContract.observed_dest view) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in DestAlias.
 split; first exact Positive. split; first exact Bound.
 unfold ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer.
 split; first by rewrite Live.
 split; first by rewrite Wen.
 rewrite -DestAlias -Same. symmetry. exact Encoding.
Qed.
Theorem wb_flag_has_resident_writer {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 0 < to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) < 32 /\
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7568%num) (7476%num) (7474%num)
 (to_nat(Store.acc (NutProof.ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 move=> Selected.
 have Positive:=selected_positive view right true Selected.
 have [Bound Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view _ (source_member right).
 have [Qualified Same]:=wb_selected_ports view right Selected.
 have [Wen Live]:=(proj1 (EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write_iff view)) Qualified.
 have LiveAlias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (7921%num) (7568%num) 1
 ltac:(apply EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_pending;cbn [EffectiveWriteIntentBindings.EffectiveWriteIntentBindings.control_equation_statements List.In];tauto)
 ltac:(apply WBUControlFields.WBUControlFields.control_type;cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In];tauto).
 rewrite LiveAlias in Live.
 rewrite (WBUControlFields.WBUControlFields.observed_wen_payload view) in Wen.
 have DestAlias:=WBUControlFields.WBUControlFields.observed_dest view.
 split; first exact Positive. split; first exact Bound.
 unfold ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer.
 split; first by rewrite Live.
 split; first by rewrite Wen.
 rewrite -DestAlias -Same. symmetry. exact Encoding.
Qed.
Print Assumptions ex_flag_has_resident_writer.
Print Assumptions wb_flag_has_resident_writer.
End DUTForwardingSelectedWriter.
