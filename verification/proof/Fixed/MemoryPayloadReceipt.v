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
Module MemoryPayloadReceipt.
Import CheckerRows.CheckerRows TLBAddressQueueMemory.TLBAddressQueueMemory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Local Notation selected:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Local Notation accepted:=TLBPairedQueue.accepted.
Definition update z:=TLBAddressPath.start z || TLBAddressPath.advance z.
Fixpoint offset (f:Store.t->bool) (events:seq Store.t):=
 match events with
 |[::]=>[::]
 |z::zs=>if f z then [::] else z::offset f zs
 end.
Fixpoint scan (f:Store.t->bool) (zs:seq Store.t):option(Store.t*seq Store.t):=
   if zs is z::zt then if f z then Some(z,zt) else scan f zt else None.
Lemma cut f (xs:seq Store.t) (x:Store.t) rest :
 scan f xs=Some(x,rest) ->
 xs=offset f xs++x::rest /\ f x=true.
Proof.
 elim:xs=>[|z zs IH];first discriminate.
 cbn [offset scan]. case E:(f z).
 - move=> [<- <-]. exact (conj Logic.eq_refl E).
 move=> Found. have [Split On]:=IH Found.
 exact (conj (f_equal (cons z) Split) On).
Qed.
Definition gap l ref cut (y:Store.t) :=
 if TLBPairedQueue.empty l ref then [::] else
   offset (accepted l) cut ++ [::y].
Lemma as_scan l xs:TLBWalkLink.written l xs=scan (accepted l) xs.
Proof. elim:xs=>[|z zs IH];first by []. cbn [scan TLBWalkLink.written]. by rewrite IH. Qed.
Lemma witnessed l ref xs y previous:
 TLBWalkLink.witness l ref xs=Some(y,previous) ->
 xs=gap l ref xs y++previous /\
 (if TLBPairedQueue.empty l ref then y=ref else accepted l y=true).
Proof.
 rewrite /TLBWalkLink.witness /gap.
 case E:(TLBPairedQueue.empty l ref);first by move=> [<- <-].
 move=> Found.
 rewrite as_scan in Found. have [Split On]:=cut (accepted l) xs y previous Found.
 split;last exact On.
 rewrite -catA. exact Split.
Qed.
Lemma launched xs r older:
 scan update xs=Some(r,older) -> TLBWalkLink.launch xs=Some r.
Proof.
 elim:xs=>[|z zs IH];first discriminate.
 cbn [scan TLBWalkLink.launch]. rewrite /update.
 case:(TLBAddressPath.start z || TLBAddressPath.advance z);last exact IH.
 by move=> [<- _].
Qed.
Lemma untouched l span rest : has (accepted l) span=false ->
 TLBWalkLink.written l (span++rest)=TLBWalkLink.written l rest.
Proof.
 elim:span=>[|z zs IH];first by [].
 cbn [cat TLBWalkLink.written has]. case:(accepted l z);first discriminate.
 exact IH.
Qed.
(* A child consumes the data reported by the very response which started
   the next read if this port retained its report through intervening cycles. *)
Definition retained parent ref span r:=
 ~~ TLBPairedQueue.empty parent ref && accepted parent r && ~~ has (accepted parent) span.
Lemma partner parent ref span r past:
 retained parent ref span r ->
 TLBWalkLink.witness parent ref (span++r::past)=Some(r,past).
Proof.
 move=> /andP[/andP[Full Accept] No].
 rewrite /TLBWalkLink.witness (negbTE Full) (untouched _ _ _ (negbTE No)).
 cbn [TLBWalkLink.written]. by rewrite Accept.
Qed.
Lemma child l parent ref xs y prev r past :
 TLBWalkLink.witness l ref xs=Some(y,prev) ->
 scan update prev=Some(r,past) ->
 retained parent ref (gap l ref xs y++offset update prev) r ->
 forall tail,TLBWalkLink.witness parent ref (xs++tail)=Some(r,past++tail).
Proof.
 move=> Witness Update Saved tail.
 have [D _]:=witnessed _ _ _ _ _ Witness.
 have [E _]:=cut _ _ _ _ Update.
 have Split:xs=(gap l ref xs y++offset update prev)++r::past.
 { rewrite -catA. exact (Logic.eq_trans D (f_equal (cat (gap l ref xs y)) E)). }
 rewrite Split -catA. exact (partner _ _ _ _ _ Saved).
Qed.
Definition delivered l ref:=~~TLBPairedQueue.empty l ref || selected ref.
Definition parent l:=match l with Level0=>None|Level1=>Some Level0|Level2=>Some Level1 end.
Definition matching l ref xs y prev r:=
 match parent l with
 |None=>TLBAddressPath.start r
 |Some p=>~~TLBAddressPath.start r && retained p ref (gap l ref xs y++offset update prev) r &&
   (TLBAddressPath.bit r 5171%num == if l is Level1 then true else false)
 end.
Definition fresh l ref xs:=
 match TLBWalkLink.witness l ref xs with
 |None=>false
 |Some(y,prev)=>delivered l ref &&
   if scan update prev is Some(r,older) then matching l ref xs y prev r else false
 end.
Lemma provenance l ref xs:
 fresh l ref xs ->
 exists y prev r older,
  delivered l ref /\ TLBWalkLink.witness l ref xs=Some(y,prev) /\
  scan update prev=Some(r,older) /\ matching l ref xs y prev r.
Proof.
 rewrite /fresh. case W:(TLBWalkLink.witness l ref xs)=>[[y prev]|];last discriminate.
 move=> /andP[High Taken].
 case E:(scan update prev)=>[[r past]|] in Taken;last discriminate.
 exists y,prev,r,past. exact (conj High (conj Logic.eq_refl (conj E Taken))).
Qed.
Definition audit:=(@provenance,@child,@launched).
Print Assumptions audit.
End MemoryPayloadReceipt.
