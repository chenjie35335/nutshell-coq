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
From NutFixed Require Import MemoryPayloadAccepted TLBAddressPath TLBAddressBuilders TLBAddressCursor
 RFPortObservation RFPortStorage.
From NutFixed Require Import MemoryPayloadLevel.
Module MemoryPayloadPortTag.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Notation key:= TLBAddressQueuePorts.TLBAddressQueuePorts.fire.
Local Notation bit:=TLBAddressPath.bit.
Local Notation row:=MemoryPayloadAccepted.row.
Local Notation route:=MemoryPayloadAccepted.route.
Definition slot l:=match l with Level0=>10674%num|Level1=>10669%num|Level2=>10664%num end.
Definition code l:=match l with Level0=>num 2 [::false;true]|Level1=>num 1 [::true]|Level2=>num 1 [::false] end.
Definition page l:=match l with Level0=>[::true;true]|Level1=>[::false;true]|Level2=>[::true;false] end.
Lemma columns l:hit (slot l) (bin (Bcomp Beq) (ref 9651%num) (code l)).
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma twins:
 hit 4282%num (bin Band (ref 3644%num) (ref 3607%num)) &&
 hit 5093%num (bin Band (ref 3644%num) (ref 3607%num)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Import MemoryPayloadLevel.
Lemma twin :Store.acc 5093%num s=Store.acc 4282%num s.
Proof.
 have /andP[First Last]:=twins.
 have [_ V]:=read snap _ _ First Logic.eq_refl.
 have [_ X]:=read snap _ _ Last Logic.eq_refl.
 by rewrite X V.
Qed.
Lemma issued a b:
 Store.acc 4296%num s=[::a;b] ->TLBReadMuxGeneral.TLBReadMuxGeneral.selected s ->
 Store.acc 9651%num s=decrement a b.
Proof.
 move=> Level /andP[/andP[/andP[Cold One] Two] Resp].
 have /andP[F /andP[U /andP[Z /andP[D /andP[E /andP[G /andP[H I]]]]]]]:=links.
 have [T A]:=read snap _ _ F Logic.eq_refl.
 rewrite /bin /ref /num LoExpressionFacts.value_binary value_ref value_literal in A.
 cbn [bin ref num LoFirrtl.type_of_fexpr] in T,A. rewrite (wire snap _ _ TLBAddressBuilders.t4296) in T A.
 rewrite Level in A.
 have [Ty B]:=read snap _ _ U Logic.eq_refl.
 cbn [ref LoFirrtl.type_of_fexpr] in Ty,B. rewrite T in Ty B.
 change (Store.acc 5100%num s=C.fit (Fuint 2)
     (low (size (Store.acc 5194%num s)-1) (Store.acc 5194%num s))) in B.
 have Input:@MemoryPayloadLevel.holds state te 5100%num (decrement a b).
 { split;first exact Ty. split;last reflexivity. rewrite B A. by destruct a,b. }
 have Blank:@MemoryPayloadLevel.holds state te 5023%num [::false;false].
 { have [W P]:=read snap _ _ Z Logic.eq_refl.
   exact (conj W (conj P Logic.eq_refl)). }
 have [V [Output _]]:=MemoryPayloadLevel.mux snap _ _ _ _ _ _ H Blank
   (MemoryPayloadLevel.mux snap _ _ _ _ _ _ G Blank (MemoryPayloadLevel.mux snap _ _ _ _ _ _ E (MemoryPayloadLevel.mux snap _ _ _ _ _ _ D Input Blank) Blank)).
 have [_ Ended]:=read snap _ _ I Logic.eq_refl.
 cbn [ref LoFirrtl.type_of_fexpr] in Ended.
 rewrite V value_ref Output /bit Cold One Two twin Resp in Ended.
 rewrite (CheckerWiring.path_value snap _ _ _ _ path) Ended.
 by destruct a,b.
Qed.
Theorem accepted l a b :
 Store.acc 4296%num s=[::a;b] ->TLBPairedQueue.accepted l s ->
 [::a;b]=page l.
Proof.
 move=> Level Accept.
 have [T Eq]:=read snap _ _ (columns l) ltac:(by destruct l).
 have Ty:TE.vtyp (slot l) te=Fuint 1.
 { cbn [bin ref LoFirrtl.type_of_fexpr] in T. rewrite ?(wire snap _ _ (proj2 (andP roots))) in T. exact T. }
 have Flag:is_zero (Store.acc (slot l) s)=false.
 { case Q:(is_zero (Store.acc (slot l) s));last reflexivity.
   have C0:=MemoryPayloadAccepted.certified l.
   have Low:is_zero (Store.acc (key l) s)=true.
   { destruct l;exact (MemoryPayloadLevel.off snap _ _ _ _ _ _ _ _ _ _ _ C0 Ty Q). }
   exact (False_rect _ ((negP Accept) Low)). }
 have Value:=issued a b Level (MemoryPayloadAccepted.from_queue snap l Accept).
 destruct l;rewrite Eq /bin /ref /code /num LoExpressionFacts.value_binary value_literal value_ref in Flag;
   cbn [LoFirrtl.type_of_fexpr] in Flag;rewrite (wire snap _ _ (proj2 (andP roots))) Value in Flag;
   destruct a,b;try discriminate;reflexivity.
Qed.
End Runtime.
Print Assumptions accepted.
End MemoryPayloadPortTag.
