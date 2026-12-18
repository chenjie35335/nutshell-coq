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
From NutFixed Require Import CSRPortPCFIFO CSRPortPCResolved CSRPortPCAdjacency PCPortReference.
Module CSRPortPCSpan.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCAdjacency.CSRPortPCAdjacency.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition front p:=pc (C.fit (Fuint 39) (Store.acc 3387%num p)).
Definition predicted p:=pc (C.fit (Fuint 39) (Store.acc 3386%num p)).
Definition occupied x:=~~is_zero (Store.acc 7680%num x).
Definition base x past := if occupied x then pc (Store.acc 8406%num x) else pending (x::past).
Definition boot:=PCPortReference.PCPortReference.boot.
Fixpoint tip (past:seq Store.t):bits :=
 if past is x::older then
  if cold x then boot
  else if clear x then pc (Store.acc 8561%num x)
  else if push x then predicted x else tip older
 else boot.
Fixpoint span (a:bits) (q:seq (option (Store.t*bool))) (b:bits):Prop :=
 if q is tok::rest then
  if tok is Some (p,true) then a=front p /\ span (predicted p) rest b else False
 else a=b.
Definition valid x past:=clear x=false -> span (base x past) (walk past) (tip past).
Lemma last a q b x:
 span a q b -> b=front x -> span a (q++[::Some(x,true)]) (predicted x).
Proof.
 elim:q a=>[|tok q IH] a.
 - move=> E B. exact (conj (Logic.eq_trans E B) Logic.eq_refl).
 destruct tok as [[p flag]|];last by move=> [].
 destruct flag;last by move=> [].
 move=> [V Rest] B. exact (conj V (IH _ Rest B)).
Qed.
Lemma first a q b p :
 span a q b -> q=Some(p,true)::behead q ->
 a=front p /\ span (predicted p) (behead q) b.
Proof.
 move=> V Eq. by rewrite Eq in V.
Qed.
Lemma consume x past p :
 valid x past -> clear x=false -> walk past=Some(p,true)::behead (walk past) ->
 base x past=front p /\ span (predicted p) (behead (walk past)) (tip past).
Proof. move=> Valid No. exact (first _ _ _ _ (Valid No)). Qed.
Definition relay x y past:=
 if pop x then exists packet,walk past=Some(packet,true)::behead (walk past) /\ base y (x::past)=predicted packet
 else base y (x::past)=base x past.
Lemma propagate x y past:
 valid x past -> clear y=false -> cold x=false -> clear x=false ->
 relay x y past -> (push x=true -> tip past=front x) ->
 span (base y (x::past)) (walk (x::past)) (tip (x::past)).
Proof.
 move=> Old Next Warm No Path Source.
 have Queue:span (base y (x::past)) (drop (delta (pop x)) (walk past)) (tip past).
 { unfold relay in Path. case:(pop x) in Path |- *.
   - have [p [E A]]:=Path. rewrite A.
     have Front:=proj2 (consume _ _ _ Old No E).
     by case:(walk past) Front E=>[|z zs];rewrite /delta /= ?drop0.
   rewrite /delta drop0 Path. exact (Old No). }
 cbn [walk tip]. rewrite Warm No /=.
 case E:(push x);first exact (last _ _ _ _ Queue (Source E)).
 by rewrite cats0.
Qed.
Print Assumptions propagate.
End CSRPortPCSpan.
