From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
Module CSRPortIFUPipeOrder.
Section Pipe.
Variable A:Type.
Definition collect (s:option A):= if s is Some v then [::v] else [::].
Definition chain (fifo:seq A) cached relay:=fifo ++ collect cached ++ collect relay.
Definition after_cache (cached relay:option A) (transfer accept vm:bool) (request:A) :=
 if accept then (if vm then relay else Some request)
 else if transfer then None else cached.
Definition after_relay (relay:option A) (accept vm fire:bool) (request:A):=
 if vm then (if fire then Some request else if accept then None else relay) else None.
Definition tick (history:seq A) (pop fire:bool) (request:A):=
 (if pop then behead history else history) ++ (if fire then [::request] else [::]).
Lemma bridge c r send insert vm fire (req resp:A):
 (send=true -> c=Some resp) ->
 (insert=true -> c=None) ->
 (vm=false -> r=None /\ insert=fire) ->
 (vm=true -> insert=true -> r<>None) ->
 (vm=true -> fire=true -> r<>None -> insert=true) ->
 (if send then [::resp] else [::]) ++
 collect (after_cache c r send insert vm req) ++ collect (after_relay r insert vm fire req)=
 (collect c ++ collect r) ++ (if fire then [::req] else [::]).
Proof.
 move=> Send Insert Direct Own Ready.
 destruct vm.
 - destruct insert.
   + have C:=Insert Logic.eq_refl. subst c.
     destruct send;first discriminate (Send Logic.eq_refl).
     destruct fire; by rewrite ?cats0.
   + destruct fire.
     * have R:r=None.
       { destruct r;last reflexivity.
         have E:=Ready Logic.eq_refl Logic.eq_refl ltac:(discriminate). discriminate. }
       subst r. destruct send.
       -- rewrite (Send Logic.eq_refl). reflexivity.
       -- by destruct c.
     * destruct send.
       -- rewrite (Send Logic.eq_refl). by rewrite cats0.
       -- by rewrite cats0.
 - have [R I]:=Direct Logic.eq_refl. subst r insert.
   destruct send.
   + rewrite (Send Logic.eq_refl) in Insert. rewrite (Send Logic.eq_refl).
     destruct fire;first discriminate (Insert Logic.eq_refl).
     reflexivity.
   + destruct fire.
     * rewrite (Insert Logic.eq_refl). reflexivity.
     * by rewrite cats0.
Qed.
Theorem advance fifo c r pop send insert vm fire (req resp:A):
 (pop=true -> fifo<>[::]) ->
 (send=true -> c=Some resp) ->
 (insert=true -> c=None) ->
 (vm=false -> r=None /\ insert=fire) ->
 (vm=true -> insert=true -> r<>None) ->
 (vm=true -> fire=true -> r<>None -> insert=true) ->
 chain ((if pop then behead fifo else fifo) ++ (if send then [::resp] else [::]))
   (after_cache c r send insert vm req) (after_relay r insert vm fire req)=
 tick (chain fifo c r) pop fire req.
Proof.
 move=> Legal E C B V U.
 have Link:=bridge _ _ _ _ _ _ req _ E C B V U.
 rewrite /chain /tick -catA Link catA.
 destruct pop;last reflexivity.
 destruct fifo;last reflexivity.
 exfalso. exact (Legal Logic.eq_refl Logic.eq_refl).
Qed.
End Pipe.
Print Assumptions advance.
End CSRPortIFUPipeOrder.
