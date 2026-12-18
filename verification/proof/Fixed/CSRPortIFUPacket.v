From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot.
Module CSRPortIFUPacket.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
Lemma extract39 word:extract 38 0 word=low 39 word.
Proof. symmetry. exact(@low_as_extract 39 word(erefl true)). Qed.
Lemma extract82 word:extract 81 0 word=low 82 word.
Proof. symmetry. exact(@low_as_extract 82 word(erefl true)). Qed.
Lemma low_zext_any n padding word : low n(zext padding word)=low n word.
Proof.
 elim:n word=>[word|n IH word]; first by rewrite !low0.
 destruct word as [|bit tail].
 - by rewrite zext_nil low_zeros low_nil.
 - by rewrite zext_cons !low_cons IH.
Qed.
Lemma packet_width (pc npc index:bits):
 size pc= 39 ->size npc= 39 ->size index= 4 ->size(cat pc(cat npc index))= 82.
Proof. move=>PC NPC Index. by rewrite !size_cat PC NPC Index. Qed.

Lemma p81928:chain S.table S.base regs 82 81928%num 87059%num [::9551].
Proof. vm_compute;reflexivity. Qed.
Lemma p192:chain S.table S.base regs 87 192%num 191%num [::102780].
Proof. vm_compute;reflexivity. Qed.
Lemma t191:check_wire S.table S.base 191%num 87.
Proof. vm_compute;reflexivity. Qed.
Lemma t81928:check_wire S.table S.base 81928%num 82.
Proof. vm_compute;reflexivity. Qed.
Lemma clear191:~~KeyTrie.seen 191%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma p191:List.In lo_module_0_stmt_15707 lo_module_0_stmts.
Proof.
 have M:List.In lo_module_0_stmt_15707 (CheckerWiring.select [::15707]).
 { have Row:CheckerWiring.select [::15707]=[::lo_module_0_stmt_15707] by vm_compute;reflexivity.
   rewrite Row. by left. }
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::15707]);last exact M.
 move=> i [<-|[]]. vm_compute;reflexivity.
Qed.
Lemma m9507:check_node dictionary lo_module_0_stmt_9507.
Proof. vm_compute;reflexivity. Qed.
Lemma m9508:check_node dictionary lo_module_0_stmt_9508.
Proof. vm_compute;reflexivity. Qed.
Lemma m9509:check_node dictionary lo_module_0_stmt_9509.
Proof. vm_compute;reflexivity. Qed.
Lemma m9510:check_node dictionary lo_module_0_stmt_9510.
Proof. vm_compute;reflexivity. Qed.
Lemma m9511:check_node dictionary lo_module_0_stmt_9511.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Theorem actual_packet {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 82(Store.acc 192%num(ActualRegisterLane.lane_store view))=
 cat(extract 38 0(Store.acc 87051%num(ActualRegisterLane.lane_store view)))
 (cat(extract 38 0(Store.acc 87044%num(ActualRegisterLane.lane_store view)))
 (extract 3 0(Store.acc 87086%num(ActualRegisterLane.lane_store view)))).
Proof.
 have snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have[T51617 V51617]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 87085%num 87086%num 3 0(ActualFlatEdgeView.view_nodes view 87085%num _ (snode_is_pending _ _ _ (find_member _ m9507))).
 have[T51616 V51616]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 87084%num 87044%num 38 0(ActualFlatEdgeView.view_nodes view 87084%num _ (snode_is_pending _ _ _ (find_member _ m9508))).
 have[T51614 V51614]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 87082%num 87051%num 38 0(ActualFlatEdgeView.view_nodes view 87082%num _ (snode_is_pending _ _ _ (find_member _ m9509))).
 have[T51615 _]:=ActualFlatEdgeView.view_nodes view 87083%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 87085%num)(@Eref VarOrder.T 87084%num))(snode_is_pending _ _ _ (find_member _ m9510)).
 cbn[LoFirrtl.type_of_fexpr]in T51615. rewrite T51617 T51616 in T51615.
 have[Ignore V51615]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::] _ _ 87083%num
 (@Eref VarOrder.T 87085%num)(@Eref VarOrder.T 87084%num)4 39
 (extract 3 0(Store.acc 87086%num(ActualRegisterLane.lane_store view)))
 (extract 38 0(Store.acc 87044%num(ActualRegisterLane.lane_store view)))
 (erefl true)(erefl true)T51617 T51616 V51617 V51616(size_extract _ _ _)(size_extract _ _ _)
 (ActualFlatEdgeView.view_nodes view 87083%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 87085%num)(@Eref VarOrder.T 87084%num))(snode_is_pending _ _ _ (find_member _ m9510))).
 have Eq:=ActualFlatEdgeView.view_nodes view 87059%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 87083%num)(@Eref VarOrder.T 87082%num))(snode_is_pending _ _ _ (find_member _ m9511)).
 have[_ Packed]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 87059%num _ Eq(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Packed. rewrite T51615 T51614 in Packed.
 rewrite value_binary in Packed. cbn[LoFirrtl.type_of_fexpr]in Packed. rewrite T51615 T51614 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V51614 in Packed.
 have W46713:=path_value snap _ _ _ _ p81928.
 have[word[Eval Pad]]:=ActualFlatEdgeView.view_connections view 191%num(@Eprim_unop VarOrder.T(Upad 87)(@Eref VarOrder.T 81928%num))(connection_pending _ _ p191 clear191).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T(Upad 87)(@Eref VarOrder.T 81928%num))choices phase[::]_ _ _(erefl true))in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Pad.
 change(Store.acc 191%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 191%num(ActualFlatEdgeView.view_types view))(LoFirrtl.eunop_op(Upad 87)(TE.vtyp 81928%num(ActualFlatEdgeView.view_types view))(Store.acc 81928%num(ActualRegisterLane.lane_store view))))in Pad.
 have T191:TE.vtyp 191%num(ActualFlatEdgeView.view_types view)=Fuint 87 :=wire snap _ _ t191.
 have T46713:TE.vtyp 81928%num(ActualFlatEdgeView.view_types view)=Fuint 82 :=wire snap _ _ t81928.
 rewrite T191 T46713 in Pad.
 have Width:size(Store.acc 81928%num(ActualRegisterLane.lane_store view))=82 by rewrite W46713 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.eunop_op]in Pad. rewrite Width in Pad.
 change(Store.acc 191%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)(zext 5(Store.acc 81928%num(ActualRegisterLane.lane_store view))))in Pad.
 have W192:=path_value snap _ _ _ _ p192.
 rewrite W192 Pad W46713 Packed V51615 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite !(low_low _(Logic.eq_refl true:82<=87)) low_zext_any.
 rewrite !(low_low _(leqnn 82)).
 have Size:size(cat(extract 38 0(Store.acc 87051%num(ActualRegisterLane.lane_store view)))
 (cat(extract 38 0(Store.acc 87044%num(ActualRegisterLane.lane_store view)))
 (extract 3 0(Store.acc 87086%num(ActualRegisterLane.lane_store view)))))= 82.
 { exact(packet_width
   (extract 38 0(Store.acc 87051%num(ActualRegisterLane.lane_store view)))
   (extract 38 0(Store.acc 87044%num(ActualRegisterLane.lane_store view)))
   (extract 3 0(Store.acc 87086%num(ActualRegisterLane.lane_store view)))
   (size_extract 38 0 _)(size_extract 38 0 _)(size_extract 3 0 _)). }
 by rewrite -{1}Size low_size.
Qed.
Print Assumptions actual_packet.
End CSRPortIFUPacket.
