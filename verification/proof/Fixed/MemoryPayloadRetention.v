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
 TLBReadMuxGeneral TLBAddressPath.
From NutFixed Require Import MemoryPayloadReceipt MemoryPayloadLevel TLBAddressCursor RFPortStorage.
Module MemoryPayloadRetention.
Import CheckerRows.CheckerRows TLBAddressQueueMemory.TLBAddressQueueMemory ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MemoryPayloadReceipt.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation reg:=TLBAddressCursor.reg.
Local Notation lev:=TLBAddressCursor.Level.
Local Notation bit:=TLBAddressPath.bit.
Local Notation port:=MemoryPayloadLevel.port.
Definition valid z:=TLBAddressPath.advance z -> forall d,TLBPairedQueue.accepted (port d) z ->
 bit z 5171%num=d.
Theorem history choices init start xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final stores ->
 (exists state,C.state_at [::] final=Some state /\ size (Store.acc (reg lev) (C.next_registers state))= 2) /\
 (forall r,List.In r stores -> valid r).
Proof.
 move=> Init Log. induction Log as [|p prev tail i next st Log IH Eval Root].
 - have [old [At Z]]:=TLBAddressCursor.initial choices init start lev Init.
   split;last by move=> r [].
   exists old. split;first exact At. by rewrite Z.
 have [[old [At Size]] Older]:=IH.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same. subst st.
 split.
 - exists (view_state v). split;first exact (view_root v).
   by rewrite (TLBAddressCursor.next v lev) fit_uint_low size_low.
 move=> r [E|In];last exact (Older _ In).
 subst r. move=> Adv d Accept.
 have W:size (Store.acc (reg lev) (lane_store v))= 2
   by rewrite (TLBAddressCursor.carry v lev _ At).
 exact (MemoryPayloadLevel.tag (RFStorage.snapshot v) d W Adv Accept).
Qed.
(* Level is determined by the physical parent queue, not supplied by
   an additional equality test on the leaf/walk selector. *)
Definition linked l ref xs y prev r:=
 match parent l with
 |None=>TLBAddressPath.start r
 |Some p=>~~TLBAddressPath.start r && retained p ref (gap l ref xs y++offset update prev) r
 end.
Definition retained_read l ref xs:=
 match TLBWalkLink.witness l ref xs with
 |None=>false
 |Some(y,prev)=>delivered l ref &&
   if scan update prev is Some(r,older) then linked l ref xs y prev r else false
 end.
Lemma advance r:update r -> ~~TLBAddressPath.start r -> TLBAddressPath.advance r.
Proof. move=> Up No. unfold update in Up. by rewrite (negbTE No) in Up. Qed.
Lemma same l ref xs y prev r:valid r -> update r -> linked l ref xs y prev r ->
 matching l ref xs y prev r.
Proof.
 move=> V Up Link.
 destruct l;last exact Link.
 - have /andP[Start /andP[/andP[_ Accept] _]]:=Link.
   exact (introT andP (conj Link (introT eqP (V (advance _ Up Start) false Accept)))).
 have /andP[Start /andP[/andP[_ Accept] _]]:=Link.
 exact (introT andP (conj Link (introT eqP (V (advance _ Up Start) true Accept)))).
Qed.
Lemma in_tail (r:Store.t) left right:List.In r right ->List.In r (left++right).
Proof. by elim:left=>[|a t IH] In;last (right;exact (IH In)). Qed.
Theorem classified l ref xs:
 (forall r,List.In r xs -> valid r) -> retained_read l ref xs -> fresh l ref xs.
Proof.
 move=> H. unfold retained_read,fresh.
 case W:(TLBWalkLink.witness l ref xs)=>[[y prev]|];last discriminate.
 move=> /andP[Active Taken]. apply/andP. split;first exact Active.
 case U:(scan update prev)=>[[r past]|] in Taken;last discriminate. rewrite U.
 have [Cut _]:=witnessed _ _ _ _ _ W.
 have [Split Up]:=cut _ _ _ _ U.
 have In:List.In r xs.
 { rewrite Cut. apply in_tail. rewrite {1}Split. apply in_tail. by left. }
 exact (same _ _ _ _ _ _ (H _ In) Up Taken).
Qed.
Definition audit:=(@history,@classified).
Print Assumptions audit.
End MemoryPayloadRetention.
