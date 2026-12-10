From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require FetchIFUUserBindings ImmediatePayloadNodeSemantics DecoderPriorityProjection FetchRequestUserOrigin.
Module FetchIFUUserPacket.
Lemma extract39 word:extract 38 0 word=low 39 word.
Proof. symmetry. exact(@low_as_extract 39 word(erefl true)). Qed.
Lemma extract82 word:extract 81 0 word=low 82 word.
Proof. symmetry. exact(@low_as_extract 82 word(erefl true)). Qed.
Lemma low39_87 word:low 39(low 87 word)=low 39 word.
Proof. exact(@low_low word 39 87(erefl true)). Qed.
Lemma low39_82 word:low 39(low 82 word)=low 39 word.
Proof. exact(@low_low word 39 82(erefl true)). Qed.
Lemma pc_low word:FetchRequestUserOrigin.FetchRequestUserOrigin.pc word=low 39 word.
Proof. unfold FetchRequestUserOrigin.FetchRequestUserOrigin.pc. rewrite extract39 extract82 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite low39_82 low39_87. reflexivity. Qed.
Lemma packet_width (pc npc index:bits):
 size pc= 39 ->size npc= 39 ->size index= 4 ->size(cat pc(cat npc index))= 82.
Proof. move=>PC NPC Index. by rewrite !size_cat PC NPC Index. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids TE.vtyp.
Ltac field := apply FetchIFUUserBindings.FetchIFUUserBindings.field_type;cbn[FetchIFUUserBindings.FetchIFUUserBindings.typed_fields List.In];tauto.
Ltac pending := apply FetchIFUUserBindings.FetchIFUUserBindings.control_equation_pending;cbn[FetchIFUUserBindings.FetchIFUUserBindings.control_equation_statements List.In];tauto.
Theorem actual_packet {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 82(Store.acc 192%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 cat(extract 38 0(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (cat(extract 38 0(Store.acc 51576%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (extract 3 0(Store.acc 51618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 have[T51617 V51617]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 51617%num 51618%num 3 0(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51617%num _ ltac:(pending)).
 have[T51616 V51616]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 51616%num 51576%num 38 0(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51616%num _ ltac:(pending)).
 have[T51614 V51614]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase [::] _ _ 51614%num 51583%num 38 0(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51614%num _ ltac:(pending)).
 have[T51615 _]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51615%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 51617%num)(@Eref VarOrder.T 51616%num))ltac:(pending).
 cbn[LoFirrtl.type_of_fexpr]in T51615. rewrite T51617 T51616 in T51615.
 have[Ignore V51615]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.cat_node choices phase[::] _ _ 51615%num
 (@Eref VarOrder.T 51617%num)(@Eref VarOrder.T 51616%num)4 39
 (extract 3 0(Store.acc 51618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (extract 38 0(Store.acc 51576%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (erefl true)(erefl true)T51617 T51616 V51617 V51616(size_extract _ _ _)(size_extract _ _ _)
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51615%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 51617%num)(@Eref VarOrder.T 51616%num))ltac:(pending)).
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 51591%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 51615%num)(@Eref VarOrder.T 51614%num))ltac:(pending).
 have[_ Packed]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 51591%num _ Eq(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Packed. rewrite T51615 T51614 in Packed.
 rewrite value_binary in Packed. cbn[LoFirrtl.type_of_fexpr]in Packed. rewrite T51615 T51614 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V51614 in Packed.
 have W46713:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46713%num 51591%num 82 ltac:(pending)ltac:(field).
 have[word[Eval Pad]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 191%num(@Eprim_unop VarOrder.T(Upad 87)(@Eref VarOrder.T 46713%num))ltac:(pending).
 rewrite(LoFormalExpr.LoFormalExpr.invalid_free_value (@Eprim_unop VarOrder.T(Upad 87)(@Eref VarOrder.T 46713%num))choices phase[::]_ _ _(erefl true))in Eval.
 have Equal:=Some_inj Eval. rewrite -Equal in Pad.
 change(Store.acc 191%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(TE.vtyp 191%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(LoFirrtl.eunop_op(Upad 87)(TE.vtyp 46713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))(Store.acc 46713%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Pad.
 have T191:TE.vtyp 191%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 87 by field.
 have T46713:TE.vtyp 46713%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 82 by field.
 rewrite T191 T46713 in Pad.
 have Width:size(Store.acc 46713%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=82 by rewrite W46713 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 cbn[LoFirrtl.eunop_op]in Pad. rewrite Width in Pad.
 change(Store.acc 191%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 87)(zext 5(Store.acc 46713%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Pad.
 have W192:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 192%num 191%num 87 ltac:(pending)ltac:(field).
 rewrite W192 Pad W46713 Packed V51615 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite !(low_low _(Logic.eq_refl true:82<=87)) DecoderPriorityProjection.DecoderPriorityProjection.low_zext_any.
 rewrite !(low_low _(leqnn 82)).
 have Size:size(cat(extract 38 0(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (cat(extract 38 0(Store.acc 51576%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (extract 3 0(Store.acc 51618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))= 82.
 { exact(packet_width
   (extract 38 0(Store.acc 51583%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (extract 38 0(Store.acc 51576%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (extract 3 0(Store.acc 51618%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
   (size_extract 38 0 _)(size_extract 38 0 _)(size_extract 3 0 _)). }
 by rewrite -{1}Size low_size.
Qed.
Print Assumptions actual_packet.
End FetchIFUUserPacket.
