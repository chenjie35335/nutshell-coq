From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceStoreValidView ReferenceLoadValidView.
Module ReferenceMemoryValidBoolean.
Module StoreBits.
Definition bit_14684(store:Store.t):bool := false.
Lemma word_14684 store : ReferenceStoreValidView.ReferenceStoreValidView.value_14684 store=[::bit_14684 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_14684,bit_14684.
 reflexivity.
Qed.
Definition bit_30580(store:Store.t):bool := if is_zero(Store.acc (30795%num) store) then bit_14684 store else true.
Lemma word_30580 store : ReferenceStoreValidView.ReferenceStoreValidView.value_30580 store=[::bit_30580 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30580,bit_30580.
 rewrite word_14684.
 destruct(is_zero(Store.acc 30795%num store));reflexivity.
Qed.
Definition bit_30581(store:Store.t):bool := if is_zero(Store.acc (30587%num) store) then bit_30580 store else true.
Lemma word_30581 store : ReferenceStoreValidView.ReferenceStoreValidView.value_30581 store=[::bit_30581 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30581,bit_30581.
 rewrite word_30580.
 destruct(is_zero(Store.acc 30587%num store));reflexivity.
Qed.
Definition bit_30331(store:Store.t):bool := if is_zero(Store.acc (30547%num) store) then bit_30580 store else bit_30581 store.
Lemma word_30331 store : ReferenceStoreValidView.ReferenceStoreValidView.value_30331 store=[::bit_30331 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30331,bit_30331.
 rewrite word_30580 word_30581.
 destruct(is_zero(Store.acc 30547%num store));reflexivity.
Qed.
Definition bit_30332(store:Store.t):bool := if is_zero(Store.acc (30338%num) store) then bit_30331 store else true.
Lemma word_30332 store : ReferenceStoreValidView.ReferenceStoreValidView.value_30332 store=[::bit_30332 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_30332,bit_30332.
 rewrite word_30331.
 destruct(is_zero(Store.acc 30338%num store));reflexivity.
Qed.
Definition bit_28131(store:Store.t):bool := if is_zero(Store.acc (30298%num) store) then bit_30331 store else bit_30332 store.
Lemma word_28131 store : ReferenceStoreValidView.ReferenceStoreValidView.value_28131 store=[::bit_28131 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_28131,bit_28131.
 rewrite word_30331 word_30332.
 destruct(is_zero(Store.acc 30298%num store));reflexivity.
Qed.
Definition bit_28132(store:Store.t):bool := if is_zero(Store.acc (28138%num) store) then bit_28131 store else true.
Lemma word_28132 store : ReferenceStoreValidView.ReferenceStoreValidView.value_28132 store=[::bit_28132 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_28132,bit_28132.
 rewrite word_28131.
 destruct(is_zero(Store.acc 28138%num store));reflexivity.
Qed.
Definition bit_27594(store:Store.t):bool := if is_zero(Store.acc (28098%num) store) then bit_28131 store else bit_28132 store.
Lemma word_27594 store : ReferenceStoreValidView.ReferenceStoreValidView.value_27594 store=[::bit_27594 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_27594,bit_27594.
 rewrite word_28131 word_28132.
 destruct(is_zero(Store.acc 28098%num store));reflexivity.
Qed.
Definition bit_26877(store:Store.t):bool := if is_zero(Store.acc (27562%num) store) then bit_27594 store else true.
Lemma word_26877 store : ReferenceStoreValidView.ReferenceStoreValidView.value_26877 store=[::bit_26877 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_26877,bit_26877.
 rewrite word_27594.
 destruct(is_zero(Store.acc 27562%num store));reflexivity.
Qed.
Definition bit_24581(store:Store.t):bool := if is_zero(Store.acc (26844%num) store) then bit_26877 store else true.
Lemma word_24581 store : ReferenceStoreValidView.ReferenceStoreValidView.value_24581 store=[::bit_24581 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_24581,bit_24581.
 rewrite word_26877.
 destruct(is_zero(Store.acc 26844%num store));reflexivity.
Qed.
Definition bit_23938(store:Store.t):bool := if is_zero(Store.acc (24549%num) store) then bit_24581 store else true.
Lemma word_23938 store : ReferenceStoreValidView.ReferenceStoreValidView.value_23938 store=[::bit_23938 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_23938,bit_23938.
 rewrite word_24581.
 destruct(is_zero(Store.acc 24549%num store));reflexivity.
Qed.
Definition bit_14685(store:Store.t):bool := if is_zero(Store.acc (23905%num) store) then bit_23938 store else true.
Lemma word_14685 store : ReferenceStoreValidView.ReferenceStoreValidView.value_14685 store=[::bit_14685 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_14685,bit_14685.
 rewrite word_23938.
 destruct(is_zero(Store.acc 23905%num store));reflexivity.
Qed.
Definition bit_14544(store:Store.t):bool := if is_zero(Store.acc (9772%num) store) then bit_14684 store else bit_14685 store.
Lemma word_14544 store : ReferenceStoreValidView.ReferenceStoreValidView.value_14544 store=[::bit_14544 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_14544,bit_14544.
 rewrite word_14684 word_14685.
 destruct(is_zero(Store.acc 9772%num store));reflexivity.
Qed.
Definition bit_10272(store:Store.t):bool := bit_14544 store.
Lemma word_10272 store : ReferenceStoreValidView.ReferenceStoreValidView.value_10272 store=[::bit_10272 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_10272,bit_10272.
 rewrite word_14544.
 reflexivity.
Qed.
Definition bit_10054(store:Store.t):bool := bit_10272 store.
Lemma word_10054 store : ReferenceStoreValidView.ReferenceStoreValidView.value_10054 store=[::bit_10054 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_10054,bit_10054.
 rewrite word_10272.
 reflexivity.
Qed.
Definition bit_8774(store:Store.t):bool := bit_10054 store.
Lemma word_8774 store : ReferenceStoreValidView.ReferenceStoreValidView.value_8774 store=[::bit_8774 store].
Proof.
 unfold ReferenceStoreValidView.ReferenceStoreValidView.value_8774,bit_8774.
 rewrite word_10054.
 reflexivity.
Qed.
End StoreBits.
Module LoadBits.
Definition bit_14714(store:Store.t):bool := false.
Lemma word_14714 store : ReferenceLoadValidView.ReferenceLoadValidView.value_14714 store=[::bit_14714 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_14714,bit_14714.
 reflexivity.
Qed.
Definition bit_32480(store:Store.t):bool := if is_zero(Store.acc (32486%num) store) then bit_14714 store else true.
Lemma word_32480 store : ReferenceLoadValidView.ReferenceLoadValidView.value_32480 store=[::bit_32480 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_32480,bit_32480.
 rewrite word_14714.
 destruct(is_zero(Store.acc 32486%num store));reflexivity.
Qed.
Definition bit_32136(store:Store.t):bool := if is_zero(Store.acc (32400%num) store) then bit_14714 store else bit_32480 store.
Lemma word_32136 store : ReferenceLoadValidView.ReferenceLoadValidView.value_32136 store=[::bit_32136 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_32136,bit_32136.
 rewrite word_14714 word_32480.
 destruct(is_zero(Store.acc 32400%num store));reflexivity.
Qed.
Definition bit_32137(store:Store.t):bool := if is_zero(Store.acc (32143%num) store) then bit_32136 store else true.
Lemma word_32137 store : ReferenceLoadValidView.ReferenceLoadValidView.value_32137 store=[::bit_32137 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_32137,bit_32137.
 rewrite word_32136.
 destruct(is_zero(Store.acc 32143%num store));reflexivity.
Qed.
Definition bit_31777(store:Store.t):bool := if is_zero(Store.acc (32041%num) store) then bit_32136 store else bit_32137 store.
Lemma word_31777 store : ReferenceLoadValidView.ReferenceLoadValidView.value_31777 store=[::bit_31777 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31777,bit_31777.
 rewrite word_32136 word_32137.
 destruct(is_zero(Store.acc 32041%num store));reflexivity.
Qed.
Definition bit_31778(store:Store.t):bool := if is_zero(Store.acc (31784%num) store) then bit_31777 store else true.
Lemma word_31778 store : ReferenceLoadValidView.ReferenceLoadValidView.value_31778 store=[::bit_31778 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31778,bit_31778.
 rewrite word_31777.
 destruct(is_zero(Store.acc 31784%num store));reflexivity.
Qed.
Definition bit_31469(store:Store.t):bool := if is_zero(Store.acc (31682%num) store) then bit_31777 store else bit_31778 store.
Lemma word_31469 store : ReferenceLoadValidView.ReferenceLoadValidView.value_31469 store=[::bit_31469 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31469,bit_31469.
 rewrite word_31777 word_31778.
 destruct(is_zero(Store.acc 31682%num store));reflexivity.
Qed.
Definition bit_31116(store:Store.t):bool := if is_zero(Store.acc (31377%num) store) then bit_31469 store else true.
Lemma word_31116 store : ReferenceLoadValidView.ReferenceLoadValidView.value_31116 store=[::bit_31116 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31116,bit_31116.
 rewrite word_31469.
 destruct(is_zero(Store.acc 31377%num store));reflexivity.
Qed.
Definition bit_31117(store:Store.t):bool := if is_zero(Store.acc (31123%num) store) then bit_31116 store else true.
Lemma word_31117 store : ReferenceLoadValidView.ReferenceLoadValidView.value_31117 store=[::bit_31117 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_31117,bit_31117.
 rewrite word_31116.
 destruct(is_zero(Store.acc 31123%num store));reflexivity.
Qed.
Definition bit_28799(store:Store.t):bool := if is_zero(Store.acc (31021%num) store) then bit_31116 store else bit_31117 store.
Lemma word_28799 store : ReferenceLoadValidView.ReferenceLoadValidView.value_28799 store=[::bit_28799 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28799,bit_28799.
 rewrite word_31116 word_31117.
 destruct(is_zero(Store.acc 31021%num store));reflexivity.
Qed.
Definition bit_28800(store:Store.t):bool := if is_zero(Store.acc (28806%num) store) then bit_28799 store else true.
Lemma word_28800 store : ReferenceLoadValidView.ReferenceLoadValidView.value_28800 store=[::bit_28800 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28800,bit_28800.
 rewrite word_28799.
 destruct(is_zero(Store.acc 28806%num store));reflexivity.
Qed.
Definition bit_28442(store:Store.t):bool := if is_zero(Store.acc (28704%num) store) then bit_28799 store else bit_28800 store.
Lemma word_28442 store : ReferenceLoadValidView.ReferenceLoadValidView.value_28442 store=[::bit_28442 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28442,bit_28442.
 rewrite word_28799 word_28800.
 destruct(is_zero(Store.acc 28704%num store));reflexivity.
Qed.
Definition bit_28443(store:Store.t):bool := if is_zero(Store.acc (28449%num) store) then bit_28442 store else true.
Lemma word_28443 store : ReferenceLoadValidView.ReferenceLoadValidView.value_28443 store=[::bit_28443 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_28443,bit_28443.
 rewrite word_28442.
 destruct(is_zero(Store.acc 28449%num store));reflexivity.
Qed.
Definition bit_27884(store:Store.t):bool := if is_zero(Store.acc (28347%num) store) then bit_28442 store else bit_28443 store.
Lemma word_27884 store : ReferenceLoadValidView.ReferenceLoadValidView.value_27884 store=[::bit_27884 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_27884,bit_27884.
 rewrite word_28442 word_28443.
 destruct(is_zero(Store.acc 28347%num store));reflexivity.
Qed.
Definition bit_27261(store:Store.t):bool := if is_zero(Store.acc (27790%num) store) then bit_27884 store else true.
Lemma word_27261 store : ReferenceLoadValidView.ReferenceLoadValidView.value_27261 store=[::bit_27261 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_27261,bit_27261.
 rewrite word_27884.
 destruct(is_zero(Store.acc 27790%num store));reflexivity.
Qed.
Definition bit_24872(store:Store.t):bool := if is_zero(Store.acc (27167%num) store) then bit_27261 store else true.
Lemma word_24872 store : ReferenceLoadValidView.ReferenceLoadValidView.value_24872 store=[::bit_24872 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_24872,bit_24872.
 rewrite word_27261.
 destruct(is_zero(Store.acc 27167%num store));reflexivity.
Qed.
Definition bit_24298(store:Store.t):bool := if is_zero(Store.acc (24778%num) store) then bit_24872 store else true.
Lemma word_24298 store : ReferenceLoadValidView.ReferenceLoadValidView.value_24298 store=[::bit_24298 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_24298,bit_24298.
 rewrite word_24872.
 destruct(is_zero(Store.acc 24778%num store));reflexivity.
Qed.
Definition bit_14715(store:Store.t):bool := if is_zero(Store.acc (24204%num) store) then bit_24298 store else true.
Lemma word_14715 store : ReferenceLoadValidView.ReferenceLoadValidView.value_14715 store=[::bit_14715 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_14715,bit_14715.
 rewrite word_24298.
 destruct(is_zero(Store.acc 24204%num store));reflexivity.
Qed.
Definition bit_14546(store:Store.t):bool := if is_zero(Store.acc (9772%num) store) then bit_14714 store else bit_14715 store.
Lemma word_14546 store : ReferenceLoadValidView.ReferenceLoadValidView.value_14546 store=[::bit_14546 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_14546,bit_14546.
 rewrite word_14714 word_14715.
 destruct(is_zero(Store.acc 9772%num store));reflexivity.
Qed.
Definition bit_10275(store:Store.t):bool := bit_14546 store.
Lemma word_10275 store : ReferenceLoadValidView.ReferenceLoadValidView.value_10275 store=[::bit_10275 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_10275,bit_10275.
 rewrite word_14546.
 reflexivity.
Qed.
Definition bit_10057(store:Store.t):bool := bit_10275 store.
Lemma word_10057 store : ReferenceLoadValidView.ReferenceLoadValidView.value_10057 store=[::bit_10057 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_10057,bit_10057.
 rewrite word_10275.
 reflexivity.
Qed.
Definition bit_8781(store:Store.t):bool := bit_10057 store.
Lemma word_8781 store : ReferenceLoadValidView.ReferenceLoadValidView.value_8781 store=[::bit_8781 store].
Proof.
 unfold ReferenceLoadValidView.ReferenceLoadValidView.value_8781,bit_8781.
 rewrite word_10057.
 reflexivity.
Qed.
End LoadBits.
Definition store_selected store := StoreBits.bit_14685 store.
Theorem store_valid_characterization {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 ~~is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && store_selected(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_[Width Norm]]:=ReferenceStoreValidView.ReferenceStoreValidView.field_8774 view.
 have Low:=low_size(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Width in Low.
 rewrite -Low Norm StoreBits.word_8774.
 unfold store_selected,StoreBits.bit_8774,StoreBits.bit_10054,StoreBits.bit_10272,StoreBits.bit_14544,StoreBits.bit_14684.
 destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 destruct(StoreBits.bit_14685(ActualRegisterLane.ActualRegisterLane.lane_store view));reflexivity.
Qed.
Print Assumptions store_valid_characterization.
Definition load_selected store := LoadBits.bit_14715 store.
Theorem load_valid_characterization {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 ~~is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && load_selected(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[_[Width Norm]]:=ReferenceLoadValidView.ReferenceLoadValidView.field_8781 view.
 have Low:=low_size(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Width in Low.
 rewrite -Low Norm LoadBits.word_8781.
 unfold load_selected,LoadBits.bit_8781,LoadBits.bit_10057,LoadBits.bit_10275,LoadBits.bit_14546,LoadBits.bit_14714.
 destruct(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));first reflexivity.
 destruct(LoadBits.bit_14715(ActualRegisterLane.ActualRegisterLane.lane_store view));reflexivity.
Qed.
Print Assumptions load_valid_characterization.
End ReferenceMemoryValidBoolean.
