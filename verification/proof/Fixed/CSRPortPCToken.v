From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortPCFIFO CSRPortPCResolved CSRPortPCAdjacency CSRPortPCPulse
 CSRPortPCEntry CSRPortPCSpan CSRPortPCXGate.
From NutFixed Require Import CSRPortPCFrame.
Module CSRPortPCToken.
Import CSRPortPCFrame.CSRPortPCFrame.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCAdjacency.CSRPortPCAdjacency CSRPortPCPulse.CSRPortPCPulse
 CSRPortPCSpan.CSRPortPCSpan CSRPortPCXGate.CSRPortPCXGate.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition clean s:=~~(cold s || clear s).
Definition origin past a p:=
 exists after before,past=after++p::before /\ all clean after /\ clean p /\ push p=true /\ a=tip before.
Fixpoint links past a (q:seq (option (Store.t*bool))) b:Prop:=
 if q is tok::rest then
  if tok is Some(p,true) then origin past a p /\ links past (predicted p) rest b else False
 else a=b.
Definition tracked x past:=clear x=false ->links past (base x past) (walk past) (tip past).
Lemma carry x past a p:clean x ->origin past a p ->origin (x::past) a p.
Proof.
 move=> Clean [after [before [Cut [Ok Rest]]]].
 exists (x::after),before. split;first by rewrite Cut.
 exact (conj (introT andP (conj Clean Ok)) Rest).
Qed.
Lemma enqueue x past a q:
 clean x ->links past a q (tip past) ->
 links (x::past) a (q++(if push x then [::Some(x,true)] else [::])) (tip (x::past)).
Proof.
 move=> Clean. have No:=negbTE Clean.
 have Both:=Clean. rewrite /clean negb_or in Both. have [Warm Open]:=andP Both.
 elim:q a=>[|tok q IH] a.
 - move=> Eq. cbn [tip]. rewrite (negbTE Warm) (negbTE Open).
   case P:(push x);last exact Eq.
   split;last reflexivity.
   exists [::],past. exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Clean (conj P Eq)))).
 destruct tok as [[p flag]|];last by move=> [].
 destruct flag;last by move=> [].
 move=> [Here Rest]. exact (conj (carry _ _ _ _ Clean Here) (IH _ Rest)).
Qed.
Lemma advance x y past:
 tracked x past -> gates x y past -> bus x y past ->tracked y (x::past).
Proof.
 move=> Prior G Read Open.
 case R:(cold x).
 - have H:=cleared _ _ _ G (or_introl R) Open.
   cbn [walk] in H |- *. rewrite R in H |- *. exact H.
 case F0:(clear x).
 - have H:=cleared _ _ _ G (or_intror F0) Open.
   cbn [walk] in H |- *. rewrite R F0 in H |- *. exact H.
 have Clean:clean x by rewrite /clean R F0.
 have Old:=Prior F0.
 cbn [walk]. rewrite R F0. apply (enqueue _ _ _ _ Clean).
 case P:(pop x).
 - have [p [Q [_ Target]]]:=Read P.
   have Start:base y (x::past)=predicted p.
   { unfold base. by rewrite (proj1 G) /arriving R F0 P Target. }
   rewrite Start Q. rewrite Q in Old. cbn [drop delta]. rewrite drop0. exact (proj2 Old).
 by rewrite (hold _ _ _ G R F0 Open P) /delta drop0.
Qed.
Definition grant x past:=
 forall p,walk past=Some(p,true)::behead (walk past) ->
 origin past (base x past) p ->base x past=front p.
Theorem dispatch x y past:
 tracked x past -> gates x y past -> bus x y past ->
 (CSRPortPCEntry.CSRPortPCEntry.ready y ->pop x=true ->clean x ->grant x past) ->
 CSRPortPCEntry.CSRPortPCEntry.demand x y past.
Proof.
 move=> Old [Arrive [Fire [Active [Issue _]]]] Read Select Ready Hit.
 have On:occupied y=true by rewrite /occupied (proj1 Ready).
 have P:pop x=true by rewrite /pop Hit.
 rewrite Arrive /arriving in On. have /andP[/andP[N C0] _]:=On.
 have Warm:=negbTE N. have No:=negbTE C0.
 have [p [Q [PC _]]]:=Read P.
 have H:=Old No. rewrite Q in H.
 have Clean:clean x by rewrite /clean Warm No.
 have Entry:=Select Ready P Clean p Q (proj1 H).
 rewrite PC -Entry /base Fire Warm No.
 case L:(launched x);first by rewrite (Active L).
 case O:(occupied x);last reflexivity.
 by rewrite (Issue P O) in L.
Qed.
Print Assumptions advance.
Print Assumptions dispatch.
End CSRPortPCToken.
