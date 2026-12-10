From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceStoreValidView ReferenceLoadValidView ReferenceStoreWidthView ReferenceLoadWidthView.
Module ReferenceMemoryValidWidth.
Lemma zero_14684_14682 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_14684 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_14684, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682.
 reflexivity.
Qed.
Lemma zero_30580_30548 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_30580 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30580, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548.
 destruct(is_zero(Store.acc 30795%num store)).
 - exact(zero_14684_14682 store).
 - reflexivity.
Qed.
Lemma zero_30581_30549 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_30581 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30581, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549.
 destruct(is_zero(Store.acc 30587%num store)).
 - exact(zero_30580_30548 store).
 - reflexivity.
Qed.
Lemma zero_30331_30299 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_30331 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30331, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299.
 destruct(is_zero(Store.acc 30547%num store)).
 - exact(zero_30580_30548 store).
 - exact(zero_30581_30549 store).
Qed.
Lemma zero_30332_30300 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_30332 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30332, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300.
 destruct(is_zero(Store.acc 30338%num store)).
 - exact(zero_30331_30299 store).
 - reflexivity.
Qed.
Lemma zero_28131_28099 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_28131 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_28131, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099.
 destruct(is_zero(Store.acc 30298%num store)).
 - exact(zero_30331_30299 store).
 - exact(zero_30332_30300 store).
Qed.
Lemma zero_28132_28100 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_28132 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_28132, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100.
 destruct(is_zero(Store.acc 28138%num store)).
 - exact(zero_28131_28099 store).
 - reflexivity.
Qed.
Lemma zero_27594_27563 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_27594 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_27594, ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563.
 destruct(is_zero(Store.acc 28098%num store)).
 - exact(zero_28131_28099 store).
 - exact(zero_28132_28100 store).
Qed.
Lemma zero_26877_26846 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_26877 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_26877, ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846.
 destruct(is_zero(Store.acc 27562%num store)).
 - exact(zero_27594_27563 store).
 - reflexivity.
Qed.
Lemma zero_24581_24550 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_24581 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_24581, ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550.
 destruct(is_zero(Store.acc 26844%num store)).
 - exact(zero_26877_26846 store).
 - reflexivity.
Qed.
Lemma zero_23938_23907 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_23938 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_23938, ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907.
 destruct(is_zero(Store.acc 24549%num store)).
 - exact(zero_24581_24550 store).
 - reflexivity.
Qed.
Lemma zero_14685_14683 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_14685 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_14685, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683.
 destruct(is_zero(Store.acc 23905%num store)).
 - exact(zero_23938_23907 store).
 - reflexivity.
Qed.
Lemma zero_14544_14543 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_14544 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_14544, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543.
 destruct(is_zero(Store.acc 9772%num store)).
 - exact(zero_14684_14682 store).
 - exact(zero_14685_14683 store).
Qed.
Lemma zero_10272_10270 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_10272 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_10272, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270.
 exact(zero_14544_14543 store).
Qed.
Lemma zero_10054_10052 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_10054 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_10054, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052.
 exact(zero_10272_10270 store).
Qed.
Lemma zero_8774_9119 store : is_zero(ReferenceStoreValidView.ReferenceStoreValidView.value_8774 store)=is_zero(ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store).
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_8774, ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119.
 exact(zero_10054_10052 store).
Qed.
Theorem write_valid_width_zero_equal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 is_zero(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [_ [VS VP]]:=ReferenceStoreValidView.ReferenceStoreValidView.field_8774 view.
 have [_ [WS WP]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
 have VL:=low_size(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have WL:=low_size(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite VS in VL. rewrite WS in WL.
 rewrite VL in VP. rewrite WL in WP.
 rewrite VP WP. exact(zero_8774_9119 _).
Qed.
Corollary write_valid_width_nonzero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. by rewrite -(write_valid_width_zero_equal view). Qed.
Print Assumptions write_valid_width_nonzero.
Lemma zero_14714_14686 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_14714 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_14714, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686.
 reflexivity.
Qed.
Lemma zero_32480_32463 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_32480 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_32480, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463.
 destruct(is_zero(Store.acc 32486%num store)).
 - exact(zero_14714_14686 store).
 - reflexivity.
Qed.
Lemma zero_32136_32104 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_32136 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_32136, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104.
 destruct(is_zero(Store.acc 32400%num store)).
 - exact(zero_14714_14686 store).
 - exact(zero_32480_32463 store).
Qed.
Lemma zero_32137_32105 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_32137 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_32137, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105.
 destruct(is_zero(Store.acc 32143%num store)).
 - exact(zero_32136_32104 store).
 - reflexivity.
Qed.
Lemma zero_31777_31745 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_31777 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31777, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745.
 destruct(is_zero(Store.acc 32041%num store)).
 - exact(zero_32136_32104 store).
 - exact(zero_32137_32105 store).
Qed.
Lemma zero_31778_31746 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_31778 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31778, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746.
 destruct(is_zero(Store.acc 31784%num store)).
 - exact(zero_31777_31745 store).
 - reflexivity.
Qed.
Lemma zero_31469_31440 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_31469 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31469, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440.
 destruct(is_zero(Store.acc 31682%num store)).
 - exact(zero_31777_31745 store).
 - exact(zero_31778_31746 store).
Qed.
Lemma zero_31116_31084 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_31116 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31116, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084.
 destruct(is_zero(Store.acc 31377%num store)).
 - exact(zero_31469_31440 store).
 - reflexivity.
Qed.
Lemma zero_31117_31085 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_31117 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31117, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085.
 destruct(is_zero(Store.acc 31123%num store)).
 - exact(zero_31116_31084 store).
 - reflexivity.
Qed.
Lemma zero_28799_28767 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_28799 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28799, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767.
 destruct(is_zero(Store.acc 31021%num store)).
 - exact(zero_31116_31084 store).
 - exact(zero_31117_31085 store).
Qed.
Lemma zero_28800_28768 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_28800 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28800, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768.
 destruct(is_zero(Store.acc 28806%num store)).
 - exact(zero_28799_28767 store).
 - reflexivity.
Qed.
Lemma zero_28442_28410 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_28442 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28442, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410.
 destruct(is_zero(Store.acc 28704%num store)).
 - exact(zero_28799_28767 store).
 - exact(zero_28800_28768 store).
Qed.
Lemma zero_28443_28411 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_28443 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28443, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411.
 destruct(is_zero(Store.acc 28449%num store)).
 - exact(zero_28442_28410 store).
 - reflexivity.
Qed.
Lemma zero_27884_27853 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_27884 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_27884, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853.
 destruct(is_zero(Store.acc 28347%num store)).
 - exact(zero_28442_28410 store).
 - exact(zero_28443_28411 store).
Qed.
Lemma zero_27261_27230 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_27261 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_27261, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230.
 destruct(is_zero(Store.acc 27790%num store)).
 - exact(zero_27884_27853 store).
 - reflexivity.
Qed.
Lemma zero_24872_24841 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_24872 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_24872, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841.
 destruct(is_zero(Store.acc 27167%num store)).
 - exact(zero_27261_27230 store).
 - reflexivity.
Qed.
Lemma zero_24298_24267 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_24298 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_24298, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267.
 destruct(is_zero(Store.acc 24778%num store)).
 - exact(zero_24872_24841 store).
 - reflexivity.
Qed.
Lemma zero_14715_14687 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_14715 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_14715, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687.
 destruct(is_zero(Store.acc 24204%num store)).
 - exact(zero_24298_24267 store).
 - reflexivity.
Qed.
Lemma zero_14546_14545 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_14546 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_14546, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545.
 destruct(is_zero(Store.acc 9772%num store)).
 - exact(zero_14714_14686 store).
 - exact(zero_14715_14687 store).
Qed.
Lemma zero_10275_10273 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_10275 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_10275, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273.
 exact(zero_14546_14545 store).
Qed.
Lemma zero_10057_10055 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_10057 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_10057, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055.
 exact(zero_10275_10273 store).
Qed.
Lemma zero_8781_9135 store : is_zero(ReferenceLoadValidView.ReferenceLoadValidView.value_8781 store)=is_zero(ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store).
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_8781, ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135.
 exact(zero_10057_10055 store).
Qed.
Theorem read_valid_width_zero_equal {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 is_zero(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [_ [VS VP]]:=ReferenceLoadValidView.ReferenceLoadValidView.field_8781 view.
 have [_ [WS WP]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
 have VL:=low_size(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have WL:=low_size(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 rewrite VS in VL. rewrite WS in WL.
 rewrite VL in VP. rewrite WL in WP.
 rewrite VP WP. exact(zero_8781_9135 _).
Qed.
Corollary read_valid_width_nonzero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. by rewrite -(read_valid_width_zero_equal view). Qed.
Print Assumptions read_valid_width_nonzero.
End ReferenceMemoryValidWidth.
