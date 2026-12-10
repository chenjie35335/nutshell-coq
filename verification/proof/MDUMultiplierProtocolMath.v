From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module MDUMultiplierProtocolMath.
Definition population(a b c d:bool):nat:=a+b+c+d.
Definition invariant cooldown busy a b c d:bool:=
 (cooldown<=4)&&(population a b c d<=1)&&
 (if cooldown==0 then busy==(a||b||c||d)
 else ~~busy&&(match cooldown with 1=>~~a&& ~~b&& ~~c|2=>~~a&& ~~b|3=>~~a|_=>true end)).
Definition next_cooldown(reset:bool)cooldown:=if reset then 4 else cooldown.-1.
Theorem accepted_excludes_pending cooldown busy a b c d valid:
 invariant cooldown busy a b c d=true ->
 (0<cooldown ->valid=false) ->
 valid&& ~~busy=true ->a=false /\ b=false /\ c=false /\ d=false.
Proof.
 destruct cooldown as[|[|[|[|[|rest]]]]];destruct busy,a,b,c,d,valid;cbn[invariant population];intros Inv Quiet Fire;try discriminate Inv;try discriminate Fire;try(specialize(Quiet erefl);discriminate Quiet);repeat split;reflexivity.
Qed.
Theorem transition_preserves cooldown busy a b c d valid reset:
 invariant cooldown busy a b c d=true ->
 (0<cooldown ->valid=false) ->
 invariant(next_cooldown reset cooldown)(~~reset&& ~~d&&(valid||busy))(valid&& ~~busy)a b c=true.
Proof.
 destruct cooldown as[|[|[|[|[|rest]]]]];destruct busy,a,b,c,d,valid,reset;cbn[invariant population next_cooldown];intros Inv Quiet;try discriminate Inv;try(specialize(Quiet erefl);discriminate Quiet);reflexivity.
Qed.
Lemma initial:invariant 0 false false false false false=true.
Proof. reflexivity. Qed.
Print Assumptions accepted_excludes_pending.
Print Assumptions transition_preserves.
End MDUMultiplierProtocolMath.
