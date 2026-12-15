From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require MemoryWidthEnableReferenceValid MemoryLoadAddressEnableWidthGate
 MemoryStoreDataEnableWidthGate MemoryStoreAddressEnableWidthGate.
From NutProof Require ReferenceMemoryValidBoolean ReferenceMemoryAlignmentExact.
From NutProof Require IMCExceptionFaultRows IMCExceptionFaultRowsAddress.

Module IMCExceptionQueueReference.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionFaultRows.IMCExceptionFaultRows IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.
Definition alignment i := match i with
 | SH=>Some 30587%num | SW=>Some 30338%num | SD=>Some 28138%num
 | _=>load_alignment i end.
Definition fault_address i (s:Store.t) := match i with
 | SH=>is_zero (extract 0 0 (Store.acc 36890%num s)) = false
 | SW=>is_zero (extract 1 0 (Store.acc 37081%num s)) = false
 | SD=>is_zero (extract 2 0 (Store.acc 37272%num s)) = false
 | _=>address_condition i s end.
Definition off (flag:option VarOrder.T) (s:Store.t) :=
 match flag with None=>false | Some f=>is_zero (Store.acc f s) end.
Definition covers i id flag :=
 (id != key i) || match flag with None=>false | Some f=>alignment i == Some f end.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).

Lemma failed_flag i f : fault_address i wires -> alignment i = Some f ->
 is_zero (Store.acc f wires) = true.
Proof.
 move=> Bad Eq.
 destruct i; cbn [alignment load_alignment] in Eq; try discriminate Eq; injection Eq as Eq; subst f.
 - exact ((proj1 (load_failed_from_address view LH)) Bad).
 - exact ((proj1 (load_failed_from_address view LW)) Bad).
 - exact ((proj1 (load_failed_from_address view LHU)) Bad).
 - exact ((proj1 (load_failed_from_address view LWU)) Bad).
 - exact ((proj1 (load_failed_from_address view LD)) Bad).
 - have Flag : Store.acc 30587%num wires = [::is_zero (extract 0 0 (Store.acc 36890%num wires))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_30587 view.
   rewrite Flag.
   exact (proj1 (inactive_bit _) Bad).
 - have Flag : Store.acc 30338%num wires = [::is_zero (extract 1 0 (Store.acc 37081%num wires))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_30338 view.
   rewrite Flag.
   exact (proj1 (inactive_bit _) Bad).
 - have Flag : Store.acc 28138%num wires = [::is_zero (extract 2 0 (Store.acc 37272%num wires))] :=
     ReferenceMemoryAlignmentExact.ReferenceMemoryAlignmentExact.exact_28138 view.
   rewrite Flag.
   exact (proj1 (inactive_bit _) Bad).
Qed.

(* An inactive row or a failed alignment test leaves the previous
   selection untouched. No alignment test is added to compressed rows. *)
Lemma skip_row i :
 is_zero (Store.acc (key i) wires) = false -> fault_address i wires ->
 forall id flag fallback,
 id \in map class_id all_rows -> covers i id flag ->
 (if is_zero (Store.acc id wires) then fallback
  else if off flag wires then fallback else true) = fallback.
Proof.
 move=> Active Bad id flag fallback In. unfold covers. move/orP=>[Other|Match].
 - have At := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ In.
   apply List.in_map_iff in At as [r [Eq Member]]. subst id.
   by rewrite (other_class_zero view i r Active Member Other).
 - destruct flag as [f|]; last discriminate Match.
   move/eqP: Match=> Match.
   rewrite /off (failed_flag i f Bad Match).
   by case: (is_zero (Store.acc id wires)).
Qed.

Theorem inactive i :
 is_zero (Store.acc (key i) wires) = false -> fault_address i wires ->
 ~~is_zero (Store.acc 8774%num wires) = false /\
 ~~is_zero (Store.acc 8781%num wires) = false.
Proof.
 move=> Active Bad.
 have Skip := skip_row i Active Bad.
 have StoreOff : store_selected wires = false.
 {
   transitivity (StoreBits.bit_23938 wires);
     first exact (Skip 23905%num None (StoreBits.bit_23938 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_24581 wires);
     first exact (Skip 24549%num None (StoreBits.bit_24581 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_26877 wires);
     first exact (Skip 26844%num None (StoreBits.bit_26877 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_27594 wires);
     first exact (Skip 27562%num None (StoreBits.bit_27594 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_28131 wires);
     first exact (Skip 28098%num (Some 28138%num) (StoreBits.bit_28131 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_30331 wires);
     first exact (Skip 30298%num (Some 30338%num) (StoreBits.bit_30331 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_30580 wires);
     first exact (Skip 30547%num (Some 30587%num) (StoreBits.bit_30580 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (StoreBits.bit_14684 wires);
     first exact (Skip 30795%num None (StoreBits.bit_14684 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   reflexivity. }
 have LoadOff : load_selected wires = false.
 {
   transitivity (LoadBits.bit_24298 wires);
     first exact (Skip 24204%num None (LoadBits.bit_24298 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_24872 wires);
     first exact (Skip 24778%num None (LoadBits.bit_24872 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_27261 wires);
     first exact (Skip 27167%num None (LoadBits.bit_27261 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_27884 wires);
     first exact (Skip 27790%num None (LoadBits.bit_27884 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_28442 wires);
     first exact (Skip 28347%num (Some 28449%num) (LoadBits.bit_28442 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_28799 wires);
     first exact (Skip 28704%num (Some 28806%num) (LoadBits.bit_28799 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_31116 wires);
     first exact (Skip 31021%num (Some 31123%num) (LoadBits.bit_31116 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_31469 wires);
     first exact (Skip 31377%num None (LoadBits.bit_31469 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_31777 wires);
     first exact (Skip 31682%num (Some 31784%num) (LoadBits.bit_31777 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_32136 wires);
     first exact (Skip 32041%num (Some 32143%num) (LoadBits.bit_32136 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   transitivity (LoadBits.bit_14714 wires);
     first exact (Skip 32400%num (Some 32486%num) (LoadBits.bit_14714 wires) Logic.eq_refl ltac:(destruct i; reflexivity)).
   reflexivity. }
 by rewrite (store_valid_characterization view) (load_valid_characterization view) StoreOff LoadOff !andbF.
Qed.
Local Notation enabled := (fun n code =>
 (OX_P.expr_true choices phase [::] (OX_F.PropertyEnable n)
   lo_module_0_ports lo_module_0_stmts code (view_state view))).
Theorem disabled_assertions i :
 is_zero (Store.acc (key i) wires) = false -> fault_address i wires ->
 (~ enabled 78 lo_assert_78_enable) /\
 (~ enabled 79 lo_assert_79_enable) /\
 (~ enabled 80 lo_assert_80_enable) /\
 (~ enabled 81 lo_assert_81_enable) /\
 (~ enabled 82 lo_assert_82_enable).
Proof.
 move=> Active Bad. have [S L] := inactive i Active Bad.
 have NS : ~ enabled 78 lo_assert_78_enable.
 { move=> E.
   have V := MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.write_enable_valid view E.
   by rewrite V in S. }
 have NL : ~ enabled 81 lo_assert_81_enable.
 { move=> E.
   have V := MemoryWidthEnableReferenceValid.MemoryWidthEnableReferenceValid.read_enable_valid view E.
   by rewrite V in L. }
 split; first exact NS.
 split; first exact (fun E=> NS (MemoryStoreDataEnableWidthGate.MemoryStoreDataEnableWidthGate.data_enable_width_enable view E)).
 split; first exact (fun E=> NS (MemoryStoreAddressEnableWidthGate.MemoryStoreAddressEnableWidthGate.address_enable_width_enable view E)).
 split; first exact NL.
 exact (fun E=> NL (MemoryLoadAddressEnableWidthGate.MemoryLoadAddressEnableWidthGate.address_enable_width_enable view E)).
Qed.
End Actual.
Print Assumptions disabled_assertions.
Print Assumptions failed_flag.
Print Assumptions inactive.
End IMCExceptionQueueReference.
