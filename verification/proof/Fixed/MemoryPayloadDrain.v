From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortJointZeroPath
 TLBAddressQueuePorts TLBAddressQueueMemory TLBPairedQueue TLBReadMuxGeneral TLBPTERead.
From firrtl Require Import LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import MemoryPayloadKeep MemoryPayloadPull MemoryPayloadValid EventPortCommit RFPortObservation RFPortStorage.
Module MemoryPayloadDrain.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero
 ActualFlatEdgeView ActualRegisterLane.
Definition source l:=match l with Level0=>19039%num|Level1=>19036%num|Level2=>19033%num end.
Lemma checked l:hit (MemoryPayloadPull.request l) (ref (source l)).
Proof. destruct l;vm_compute;reflexivity. Qed.
Definition event s:=~~is_zero (Store.acc 2%num s) || ~~is_zero (Store.acc 8990%num s).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem cause l:MemoryPayloadKeep.removed l s ->event s.
Proof.
 move=> On. have /orP[/orP[Low|Pull]|/andP[Live _]]:=MemoryPayloadPull.cause snap l On.
 - apply/orP. by left.
 - have [_ V]:=read snap _ _ (checked l) Logic.eq_refl.
   rewrite /ref value_ref in V. rewrite V in Pull.
   have Active:=EventPortCommit.EventPortCommit.unfit _ _ (negbTE Pull).
   apply/orP. right. apply negbT. apply (EventPortCommit.EventPortCommit.from_reference snap).
   destruct l.
   + exact (proj1 (MemoryPayloadValid.origin0 snap Active)).
   + exact (proj1 (MemoryPayloadValid.origin1 snap Active)).
   + exact (proj1 (MemoryPayloadValid.origin2 snap Active)).
 apply/orP. by right.
Qed.
End Runtime.
Theorem history choices start xs final stores:
 RFObservation.logged choices start xs final stores ->
 forall r, List.In r stores ->forall l,MemoryPayloadKeep.removed l r ->event r.
Proof.
 move=> Log. induction Log as [|p prev tail i next st Log IH Eval Root].
 - by move=> r [].
 move=> r [E|In];last exact (IH r In).
 subst r. have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 exact (cause (RFStorage.snapshot v)).
Qed.
Theorem drained choices start xs final stores l:
 RFObservation.logged choices start xs final stores ->
 forall segment, (forall r,List.In r segment -> List.In r stores) ->
 has (MemoryPayloadKeep.removed l) segment ->has event segment.
Proof.
 move=> Log. elim=> [|r tail IH] In;first discriminate.
 cbn [has]. move=> /orP[Now|Later];apply/orP.
 - left. exact (history _ _ _ _ _ Log r (In r (or_introl Logic.eq_refl)) l Now).
 right. exact (IH (fun z Hz=>In z (or_intror Hz)) Later).
Qed.
Theorem cleared choices initial xs prev b ref r old span:
 RFObservation.logged choices initial xs prev (ref::span++r::old) ->
 TLBPairedQueue.accepted b r -> TLBPairedQueue.empty b ref ->
 has event (span++[::r]).
Proof.
 move=> Log On Empty.
 apply (drained _ _ _ _ _ b Log);last exact (MemoryPayloadKeep.emptied _ _ _ _ _ _ _ _ _ Log On Empty).
 move=> z In. right. clear Log On Empty. elim:span In=>[|u tail IH].
 - by move=> [E|[]];left.
 move=> [E|I];first by left. right. exact (IH I).
Qed.
Print Assumptions cleared.
End MemoryPayloadDrain.
