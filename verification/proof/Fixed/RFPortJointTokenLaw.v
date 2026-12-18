From NutFixed Require SharedCircuitAliases.
From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import LSUResponseStateCone.
Module RFJointTokenLaw.
Module K:=LSUResponseStateCone.LSUResponseStateCone.
Export SharedCircuitAliases.ExportCircuit.
Definition linked (token marked:bool) (state:bits):=
 token=true -> marked=false -> state=[::true;false].
Definition step (token marked ready valid pf fresh:bool) :=
 fresh || (token && ~~((ready && valid) || pf)).
Definition keep (marked ready valid:bool) :=
 ~~(ready && valid) && (marked || valid).
Lemma split_step token marked ready valid pf fresh:
 step token marked ready valid pf fresh=true ->
 keep marked ready valid=false ->
 fresh=true \/ (token=true /\ marked=false /\ ((valid && ~~marked) || pf)=false).
Proof.
 by destruct fresh,token,marked,ready,valid,pf;vm_compute;intros;try discriminate;auto.
Qed.
Theorem law token marked r v pf enable valid reqready ready reqvalid page partial a b :
 linked token marked [::a;b] ->
 (reqvalid=true -> [::a;b]=[::false;false]) ->
 linked (step token marked r v pf (reqvalid && reqready && enable)) (keep marked r v)
    (C.fit (Fuint 2) (from_nat 2 (K.next ((v && ~~marked) || pf) enable valid reqready ready reqvalid page partial a b))).
Proof.
 move=> Prior Zero T A. have [Fresh|[Active [Clear Done]]]:=split_step _ _ _ _ _ _ T A.
 - have /andP[/andP[Valid Accept] E]:=Fresh.
   have B:=Zero Valid. injection B as X Y.
   by rewrite X Y /K.next Valid Accept E.
 - have B:=Prior Active Clear. injection B as X Y.
   by rewrite X Y /K.next Done.
Qed.
Print Assumptions law.
End RFJointTokenLaw.
