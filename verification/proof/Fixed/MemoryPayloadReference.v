From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot RFPortObservation TLBAddressRunScope TLBAddressQueueMemory TLBPairedQueue TLBWalkLink
 TLBAddressFields TLBPageAddressShape TLBAddressSourceCore MemoryPayloadSelect MemoryPayloadVisible
 MemoryPayloadSource MemoryPayloadValid MemoryPayloadEnable.
Module MemoryPayloadReference.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ProtocolRun ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 TLBAddressQueueMemory.TLBAddressQueueMemory TLBAddressSourceCore.TLBAddressSourceCore.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation check:=TLBAddressRunScope.check.
Local Notation reference:=TLBAddressRunScope.reference.
Definition n l:=match l with Level2=>0|Level1=>1|Level0=>2 end.
Definition arm l:=match l with Level2=>MemoryPayloadSource.arm0|Level1=>MemoryPayloadSource.arm1|Level0=>MemoryPayloadSource.arm2 end.
Definition page l s:=match l with
 |Level0=>TLBAddressFields.ppn true (Store.acc 21029%num s)
 |Level1=>TLBWalkLink.page Level0 s
 |Level2=>TLBWalkLink.page Level1 s end.
Definition source l s a:=TLBAddressFields.ref_addr (page l s) (TLBAddressFields.vpn_index (n l) (Store.acc a s)).
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma chosen l a:arm l s=Some a ->Store.acc (reference l) s=source l s a.
Proof.
 move=> Key. have Word:Store.acc (reference l) s=MemoryPayloadSelect.word s (n l) (arm l s).
 { destruct l.
   - exact (MemoryPayloadSource.value0 snap).
   - exact (MemoryPayloadSource.value1 snap).
   - exact (MemoryPayloadSource.value2 snap). }
 rewrite Key in Word. destruct l;exact Word.
Qed.
Theorem issuer l:enabled (check l) choices phase st ->
 is_zero (Store.acc 11610%num s)=false /\
 exists a g,arm l s=Some a /\ List.In (a,g) MemoryPayloadValid.rows /\
 is_zero (Store.acc g s)=false /\ Store.acc (reference l) s=source l s a.
Proof.
 move=> On.
 have [A [B D]]:=MemoryPayloadEnable.valid snap.
 have E:MemoryPayloadVisible.nz s 11610%num /\
   MemoryPayloadVisible.owns MemoryPayloadValid.rows s (arm l s).
 { destruct l.
   - exact (MemoryPayloadValid.origin0 snap (A On)).
   - exact (MemoryPayloadValid.origin1 snap (B On)).
   - exact (MemoryPayloadValid.origin2 snap (D On)). }
 destruct E as [Live [a [g [Key [In Active]]]]].
 split;first exact Live. exists a,g.
 exact (conj Key (conj In (conj Active (chosen l a Key)))).
Qed.
Lemma projected l a:
 arm l s=Some a ->
 Store.acc (rhs (check l)) s=source l s a.
Proof. move=> Key. exact (Logic.eq_trans (TLBAddressRunScope.actual snap l) (chosen l a Key)). Qed.
End Runtime.
Definition audit:=(@issuer,@projected).
Print Assumptions audit.
End MemoryPayloadReference.
