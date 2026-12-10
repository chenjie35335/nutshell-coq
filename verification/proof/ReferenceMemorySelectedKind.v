From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceMemorySelectedRow ReferenceMemorySelectedRowMapping.
Module ReferenceMemorySelectedKind.
Definition kind_rows (write:bool) := if write then take 8 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors else drop 8 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Definition store_kind d := nth false (from_nat 7 (DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag d)) 3.
Definition kind_compatible write r d := ReferenceMemorySelectedRowMapping.ReferenceMemorySelectedRowMapping.compatible r d && (store_kind d == write).
Lemma kind_table_complete write : all(fun r=>has(kind_compatible write r)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors)(kind_rows write)=true.
Proof. destruct write;vm_compute;reflexivity. Qed.
Lemma kind_rows_member write r : List.In r(kind_rows write) ->List.In r ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Proof.
 intros Member. rewrite -(cat_take_drop 8 ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors).
 apply List.in_or_app. destruct write;[left|right];exact Member.
Qed.
Lemma guards_true : map ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard(kind_rows true)=[::30795%num;30547%num;30298%num;28098%num;27562%num;26844%num;24549%num;23905%num].
Proof. vm_compute. reflexivity. Qed.
Lemma all_write_classes_zero store :
 (forall r,List.In r(kind_rows true)->is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)store)=true) ->
 ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119 store=from_nat 7 0.
Proof.
 intros AllZero.
 have ClassZero guard : List.In guard [::30795%num;30547%num;30298%num;28098%num;27562%num;26844%num;24549%num;23905%num] ->is_zero(Store.acc guard store)=true.
 { intros Member. rewrite -guards_true in Member.
   apply List.in_map_iff in Member as[r[Equal RM]]. rewrite -Equal. exact(AllZero r RM). }
 have Zero30795:=ClassZero 30795%num ltac:(cbn[List.In];tauto).
 have Zero30547:=ClassZero 30547%num ltac:(cbn[List.In];tauto).
 have Zero30298:=ClassZero 30298%num ltac:(cbn[List.In];tauto).
 have Zero28098:=ClassZero 28098%num ltac:(cbn[List.In];tauto).
 have Zero27562:=ClassZero 27562%num ltac:(cbn[List.In];tauto).
 have Zero26844:=ClassZero 26844%num ltac:(cbn[List.In];tauto).
 have Zero24549:=ClassZero 24549%num ltac:(cbn[List.In];tauto).
 have Zero23905:=ClassZero 23905%num ltac:(cbn[List.In];tauto).
 unfold ReferenceStoreWidthView.ReferenceStoreWidthView.value_9119, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10052, ReferenceStoreWidthView.ReferenceStoreWidthView.value_10270, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14543, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14683, ReferenceStoreWidthView.ReferenceStoreWidthView.value_23907, ReferenceStoreWidthView.ReferenceStoreWidthView.value_24550, ReferenceStoreWidthView.ReferenceStoreWidthView.value_26846, ReferenceStoreWidthView.ReferenceStoreWidthView.value_27563, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28100, ReferenceStoreWidthView.ReferenceStoreWidthView.value_28099, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30300, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30299, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30549, ReferenceStoreWidthView.ReferenceStoreWidthView.value_30548, ReferenceStoreWidthView.ReferenceStoreWidthView.value_14682.
 rewrite !Zero30795 !Zero30547 !Zero30298 !Zero28098 !Zero27562 !Zero26844 !Zero24549 !Zero23905.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;reflexivity.
Qed.
Lemma guards_false : map ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard(kind_rows false)=[::32400%num;32041%num;31682%num;31377%num;31021%num;28704%num;28347%num;27790%num;27167%num;24778%num;24204%num].
Proof. vm_compute. reflexivity. Qed.
Lemma all_read_classes_zero store :
 (forall r,List.In r(kind_rows false)->is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)store)=true) ->
 ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135 store=from_nat 7 0.
Proof.
 intros AllZero.
 have ClassZero guard : List.In guard [::32400%num;32041%num;31682%num;31377%num;31021%num;28704%num;28347%num;27790%num;27167%num;24778%num;24204%num] ->is_zero(Store.acc guard store)=true.
 { intros Member. rewrite -guards_false in Member.
   apply List.in_map_iff in Member as[r[Equal RM]]. rewrite -Equal. exact(AllZero r RM). }
 have Zero32400:=ClassZero 32400%num ltac:(cbn[List.In];tauto).
 have Zero32041:=ClassZero 32041%num ltac:(cbn[List.In];tauto).
 have Zero31682:=ClassZero 31682%num ltac:(cbn[List.In];tauto).
 have Zero31377:=ClassZero 31377%num ltac:(cbn[List.In];tauto).
 have Zero31021:=ClassZero 31021%num ltac:(cbn[List.In];tauto).
 have Zero28704:=ClassZero 28704%num ltac:(cbn[List.In];tauto).
 have Zero28347:=ClassZero 28347%num ltac:(cbn[List.In];tauto).
 have Zero27790:=ClassZero 27790%num ltac:(cbn[List.In];tauto).
 have Zero27167:=ClassZero 27167%num ltac:(cbn[List.In];tauto).
 have Zero24778:=ClassZero 24778%num ltac:(cbn[List.In];tauto).
 have Zero24204:=ClassZero 24204%num ltac:(cbn[List.In];tauto).
 unfold ReferenceLoadWidthView.ReferenceLoadWidthView.value_9135, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10055, ReferenceLoadWidthView.ReferenceLoadWidthView.value_10273, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14545, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14687, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24267, ReferenceLoadWidthView.ReferenceLoadWidthView.value_24841, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27230, ReferenceLoadWidthView.ReferenceLoadWidthView.value_27853, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28411, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28410, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28768, ReferenceLoadWidthView.ReferenceLoadWidthView.value_28767, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31085, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31084, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31440, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31746, ReferenceLoadWidthView.ReferenceLoadWidthView.value_31745, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32105, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32104, ReferenceLoadWidthView.ReferenceLoadWidthView.value_32463, ReferenceLoadWidthView.ReferenceLoadWidthView.value_14686.
 rewrite !Zero32400 !Zero32041 !Zero31682 !Zero31377 !Zero31021 !Zero28704 !Zero28347 !Zero27790 !Zero27167 !Zero24778 !Zero24204.
 repeat match goal with |- context[if ?condition then _ else _]=>destruct condition end;reflexivity.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Definition valid_identifier write : VarOrder.T := if write then 8774%num else 8781%num.
Definition width_identifier write : VarOrder.T := if write then 9119%num else 9135%num.
Lemma all_kind_classes_zero_width write :
 (forall r,List.In r(kind_rows write)->is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=true) ->
 Store.acc(width_identifier write)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 intros AllZero. destruct write.
 - have Zero:=all_write_classes_zero _ AllZero.
   have[_[Size Project]]:=ReferenceStoreWidthView.ReferenceStoreWidthView.field_9119 view.
   have Low:=low_size(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Size in Low.
   rewrite Low in Project. change(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0).
   rewrite Project. exact Zero.
 - have Zero:=all_read_classes_zero _ AllZero.
   have[_[Size Project]]:=ReferenceLoadWidthView.ReferenceLoadWidthView.field_9135 view.
   have Low:=low_size(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Size in Low.
   rewrite Low in Project. change(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0).
   rewrite Project. exact Zero.
Qed.
Theorem active_kind_class write :
 is_zero(Store.acc(valid_identifier write)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists r,List.In r(kind_rows write) /\is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Active.
 destruct(ReferenceMemorySelectedRow.ReferenceMemorySelectedRow.finite_choice _ (fun r=>is_zero(Store.acc(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.class_guard r)(ActualRegisterLane.ActualRegisterLane.lane_store view)))(kind_rows write)) as[Found|AllZero];first exact Found.
 have Zero:=all_kind_classes_zero_width write AllZero.
 destruct write.
 - change(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0)in Zero.
   change(is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   rewrite(ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.write_valid_width_zero_equal view)Zero in Active. discriminate Active.
 - change(Store.acc 9135%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0)in Zero.
   change(is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false)in Active.
   rewrite(ReferenceMemoryValidWidth.ReferenceMemoryValidWidth.read_valid_width_zero_equal view)Zero in Active. discriminate Active.
Qed.
Theorem normalized_selected_kind write :
 is_zero(Store.acc(valid_identifier write)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\store_kind d=write /\
 andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Proof.
 intros Active.
 destruct(active_kind_class write Active) as[r[RM Class]].
 have Match:=ReferenceMemorySelectedRow.ReferenceMemorySelectedRow.active_class_matches view r(kind_rows_member write r RM)Class.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (kind_table_complete write)RM.
 destruct(ReferenceMemorySelectedRowMapping.ReferenceMemorySelectedRowMapping.has_witness _ _ _ Table) as[d[DM Compatible]].
 unfold kind_compatible in Compatible. move/andP:Compatible=>[Compatible /eqP Kind].
 unfold ReferenceMemorySelectedRowMapping.ReferenceMemorySelectedRowMapping.compatible in Compatible. move/andP:Compatible=>[/eqP Mask /eqP Literal].
 exists d. split;first exact DM. split;first exact Kind.
 rewrite -Mask -Literal. exact Match.
Qed.
Theorem raw_selected_kind write :
 is_zero(Store.acc(valid_identifier write)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists d,List.In d DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\store_kind d=write /\
 andB(low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal d.
Proof.
 intros Active. destruct(normalized_selected_kind write Active) as[d[DM[Kind Match]]].
 have Either:is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct write;[left|right];exact Active. }
 have Word:=ReferenceMemoryInstructionActive.ReferenceMemoryInstructionActive.memory_valid_instruction_input view Either.
 rewrite Word low_low in Match;last exact Logic.eq_refl.
 exists d. exact(conj DM(conj Kind Match)).
Qed.
End Actual.
Print Assumptions raw_selected_kind.
End ReferenceMemorySelectedKind.
