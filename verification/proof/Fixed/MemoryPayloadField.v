From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples MscratchWriteOwnerZero.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation RFPortJointWindow CheckerWiring CheckerRoutes MemoryDataSizes MemoryLaneReference
 CSRPortResetWarm CSRPortResetFacts EventPortCommit CSRPortIssueCapture CSRPortIssueRegisters
 MemoryDataRequest MemoryWidthOwner MemoryWidthReference MemoryWidthSame MemoryWidthEX MemoryDataBypass
 MemoryDataAddressReference MemoryDataQueueDataReference MemoryDataQueueDataChecker
 MemoryDataQueueDataCapture MemoryDataQueueDataFormat MemoryPayloadGate MemoryPayloadHeld
 MemoryPayloadQueue MemoryPayloadAddress MemoryPayloadDecode MemoryPayloadOrigin.
From NutFixed Require Import MemoryPayloadAddressCheck MemoryPayloadDataCheck MemoryDataQueueDataMask.
Module MemoryPayloadField.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadQueue.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table TE.vtyp R.eval_module.
Local Notation mask_width:=MemoryDataQueueDataMask.MemoryDataQueueDataMask.width.
Local Notation predicate:=MemoryPayloadDataCheck.predicate_exact.
Local Notation data_dec:=MemoryDataAddressReference.MemoryDataAddressReference.decode.
Local Notation chosen:=MemoryPayloadAddress.first_hit.
Local Notation bank:=MemoryPayloadAddress.rows.
Local Notation select:=MemoryDataSizes.MemoryDataSizes.selected.
Local Notation tag:=MemoryDataSizes.MemoryDataSizes.tag.
Definition field (f:item) choices phase states:=
 match f with
 |LoadLocation=>property load_addr choices phase states
 |StoreLocation=>property store_addr choices phase states
 |StoreValue=>lo_assert_backend_wbu_checker_checker_assert_6_81 choices phase states
 end.
Definition reached f choices phase st:=
 match f with
 | LoadLocation=>enabled load_addr choices phase st
 | StoreLocation=>enabled store_addr choices phase st
 | StoreValue=>MemoryPayloadGate.on choices phase st 81 10103%num 10102%num
 end.
Definition width_on f choices ph st:=enabled (MemoryWidthReference.check (direction f)) choices ph st.
Definition source_data r s:=Store.acc (MemoryPayloadDecode.store_src (data_dec r)) s.
Definition agrees (f:item) r a b s word:=
 if f is StoreValue then low (mask_width a b) word=low (mask_width a b) (source_data r s)
 else C.fit (Fuint 64) word=MemoryPayloadAddress.chosen r s.
Section Sample.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma gate f:reached f choices phase state -> width_on f choices phase state.
Proof.
 destruct f;[exact (MemoryPayloadGate.address snap true)|exact (MemoryPayloadGate.address snap false)|
    exact (MemoryPayloadGate.data snap)].
Qed.
Lemma data r a b word:
 reached StoreValue choices phase state ->
 chosen (bank false) s=Some r -> select (MemoryWidthReference.opcode false) s=Some (tag a b) ->
 Store.acc 10681%num s=word ->size word = 64 ->
 (field StoreValue choices phase states <-> agrees StoreValue r a b s word).
Proof.
 move=> On Pick Sel Left W.
 have Gate:=MemoryPayloadGate.data snap On.
 have [Live _]:=MemoryLaneReference.access snap false 82 10105%num Gate.
 have Dec:=MemoryPayloadDecode.store _ a b r Sel Pick.
 have Size:=MemoryDataQueueDataMask.MemoryDataQueueDataMask.reference_width snap a b Sel (negbTE Live).
 have [Ty Mask]:=MemoryDataQueueDataMask.MemoryDataQueueDataMask.value snap a b 10678%num (mask_width a b)
    Size ltac:(by left).
 have Right:=MemoryDataQueueDataReference.MemoryDataQueueDataReference.store snap a b Size _ Dec (negbTE Live).
 have Pred:=predicate snap a b _ word W Left Right Ty Mask.
 have Local:=instance_free_all_instances_at_root 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 81 choices phase lo_assert_81_enable
   lo_assert_81_predicate states nutcore_top_lookup nutcore_instance_free.
 rewrite (S.root snap) in Local. split.
 - move=> Check. have [_ V]:=proj1 Local Check On.
   change (Some (Store.acc 10101%num s)=Some [::true]) in V.
   exact (proj1 Pred (Some_inj V)).
 move=> Eq. apply (proj2 Local). move=> _. split.
 - have T:=S.predicate_type 10101%num MemoryDataQueueDataChecker.MemoryDataQueueDataChecker.bit.
   unfold S.canonical,S.base in T. exact T.
 change (Some (Store.acc 10101%num s)=Some [::true]). exact (f_equal (@Some bits) (proj2 Pred Eq)).
Qed.
Lemma address load r:
 enabled (MemoryPayloadAddressCheck.check load) choices phase state ->
 chosen (bank load) s=Some r ->
 (property (MemoryPayloadAddressCheck.check load) choices phase states <->
 C.fit (Fuint 64) (Store.acc (left_source (MemoryPayloadAddressCheck.channel load)) s)=MemoryPayloadAddress.chosen r s).
Proof.
 move=> On Pick. rewrite (MemoryPayloadAddressCheck.exact_address snap load).
 split;first by move=> H;exact (H On r Pick).
 move=> E _ z Q. rewrite Pick in Q. injection Q as K. subst z. exact E.
Qed.
Theorem exact_field f r a b word:
 reached f choices phase state ->chosen (bank (direction f)) s=Some r ->
 select (MemoryWidthReference.opcode (direction f)) s=Some (tag a b) ->
 Store.acc (tap f) s=word ->size word = 64 ->
 (field f choices phase states <-> agrees f r a b s word).
Proof.
 move=> On Pick Sel Left W. destruct f.
 - rewrite -Left. exact (address true r On Pick).
 - rewrite -Left. exact (address false r On Pick).
 exact (data r a b word On Pick Sel Left W).
Qed.
Lemma gated f:(reached f choices phase state ->field f choices phase states) ->field f choices phase states.
Proof.
 move=> H. destruct f.
 - apply (proj2 (MemoryPayloadAddressCheck.exact_address snap true)).
   move=> On. exact (proj1 (MemoryPayloadAddressCheck.exact_address snap true) (H On) On).
 - apply (proj2 (MemoryPayloadAddressCheck.exact_address snap false)).
   move=> On. exact (proj1 (MemoryPayloadAddressCheck.exact_address snap false) (H On) On).
 have Local:=instance_free_all_instances_at_root 0%num [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 81 choices phase lo_assert_81_enable
   lo_assert_81_predicate states nutcore_top_lookup nutcore_instance_free.
 rewrite (S.root snap) in Local. apply (proj2 Local). move=> On. exact (proj1 Local (H On) On).
Qed.
End Sample.
Definition audit:=(@exact_field,@gated).
Print Assumptions audit.
End MemoryPayloadField.
