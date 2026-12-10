From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTForwardingWriterMatchBindings ScoreboardResidentWriterView ScoreboardProducerView ScoreboardSourceBusyView ScoreboardIndexBits DUTZeroIndexForwarding.
Module DUTWBForwardingWriterExclusion.
Lemma source_member right : List.In (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) [::8099%num;8098%num].
Proof. destruct right; cbn [ForwardingWriterMatchCone.ForwardingWriterMatchCone.source]; [right;left|left]; reflexivity. Qed.
Theorem matching_ex_flags {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 0 < to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer (ActualRegisterLane.ActualRegisterLane.lane_store view) (7680%num) (7588%num) (7586%num)
 (to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 exists blocked wb,
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~blocked] /\
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::wb && ~~blocked].
Proof.
 intros Positive Resident.
 have [Bound Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view _ (source_member right).
 have Width:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_width view _ (source_member right).
 have Nonzero:Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view)<>zeros 5.
 { rewrite <-Encoding. exact (ScoreboardIndexBits.ScoreboardIndexBits.nonzero_encoding _ Positive Bound). }
 have [Live [Wen Dest]]:=ScoreboardResidentWriterView.ScoreboardResidentWriterView.resident_ex_observations view _ Resident.
 have [LiveAlias [WenAlias DestAlias]]:=ScoreboardProducerView.ScoreboardProducerView.ex_producer_aliases _ _ _ _ _ view.
 have LivePort:Store.acc (8023%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite LiveAlias Live. reflexivity. }
 have WenPort:Store.acc (8021%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { rewrite WenAlias Wen. reflexivity. }
 have DestPort:Store.acc (8019%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view).
 { rewrite DestAlias Dest (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_from_nat _ _)). exact Encoding. }
 have [blocked Block]:=DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_46202 view.
 have [wb WBMatch]:exists wb,Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_match right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::wb].
 { destruct right; [exact (DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_46200 view)|exact (DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_46205 view)]. }
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (ForwardingWriterMatchCone.ForwardingWriterMatchCone.frontier right (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view)) blocked wb).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,ForwardingWriterMatchCone.ForwardingWriterMatchCone.frontier.
   constructor.
   - split; last exact WenPort. apply DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.frontier_type.
     cbn [DUTISUOperandTypes.dut_isu_operand_type_frontier List.In]; tauto.
   constructor.
   - split; last exact LivePort. apply DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.frontier_type.
     cbn [DUTISUOperandTypes.dut_isu_operand_type_frontier List.In]; tauto.
   constructor.
   - split; last exact DestPort. apply DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.frontier_type.
     cbn [DUTISUOperandTypes.dut_isu_operand_type_frontier List.In]; tauto.
   constructor.
   - split; last reflexivity. apply DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.frontier_type.
     destruct right; cbn [ForwardingWriterMatchCone.ForwardingWriterMatchCone.source DUTISUOperandTypes.dut_isu_operand_type_frontier List.In]; tauto.
   constructor.
   - split; last exact Block. apply DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_type.
     unfold DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_targets. left; reflexivity.
   constructor.
   - split; last exact WBMatch. apply DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_type.
     destruct right; cbn [ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_match DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.bit_targets List.In]; tauto.
   constructor. }
 exists blocked,wb.
 exact (ForwardingWriterMatchCone.ForwardingWriterMatchCone.matching_writer_flags choices phase [::] _ _ right _ blocked wb Width Nonzero Front
 (DUTForwardingWriterMatchBindings.DUTForwardingWriterMatchBindings.equations view right)).
Qed.
Theorem wb_selected_excludes_ex {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right :
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.ex_flag right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.wb_flag right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 ~ScoreboardCoverageBase.ScoreboardCoverageBase.resident_writer (ActualRegisterLane.ActualRegisterLane.lane_store view) (7680%num) (7588%num) (7586%num)
 (to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intros NoEX YesWB Resident.
 have [Bound Encoding]:=ScoreboardSourceBusyView.ScoreboardSourceBusyView.source_index_properties view _ (source_member right).
 have Positive:0 < to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { case Index:(to_nat (Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=>[|index]; last reflexivity.
   have Zero:Store.acc (ForwardingWriterMatchCone.ForwardingWriterMatchCone.source right) (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
   { rewrite <- Encoding. rewrite Index. reflexivity. }
   destruct right.
   - have Disabled:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 view Zero. rewrite YesWB in Disabled. discriminate Disabled.
   - have Disabled:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46181 view Zero. rewrite YesWB in Disabled. discriminate Disabled. }
 have [blocked [wb [EX WB]]]:=matching_ex_flags view right Positive Resident.
 destruct blocked.
 - rewrite WB in YesWB. destruct wb; discriminate YesWB.
 - rewrite NoEX in EX. discriminate EX.
Qed.
Print Assumptions matching_ex_flags.
Print Assumptions wb_selected_excludes_ex.
End DUTWBForwardingWriterExclusion.
