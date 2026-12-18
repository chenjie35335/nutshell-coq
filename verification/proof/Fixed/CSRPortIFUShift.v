From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import CSRPortIFUPipeOrder.
Module CSRPortIFUShift.
Import CSRPortIFUPipeOrder.CSRPortIFUPipeOrder.
Section Strip.
Variable A:Type.
Definition box (b:bool) (tag:A):= if b then Some tag else None.
Lemma cached (active live send take vm:bool) (tag old req:A):
 (vm=true -> take=true -> live=true) ->
 box (take || (active && ~~send)) (if take then (if vm then old else req) else tag)=
 after_cache A (box active tag) (box live old) send take vm req.
Proof.
 move=> Transfer. destruct take.
 - destruct vm;last reflexivity. by rewrite (Transfer Logic.eq_refl Logic.eq_refl).
 by destruct active,send.
Qed.
Lemma held (live take vm fire load released:bool) (old req:A):
 (vm=false -> live=false) ->
 (vm=true -> load=fire) ->
 (vm=true -> released=take) ->
 box (load && vm || live && ~~released) (if load then req else old)=
 after_relay A (box live old) take vm fire req.
Proof.
 move=> Direct Load Release.
 destruct vm.
 - rewrite (Load Logic.eq_refl) (Release Logic.eq_refl). by destruct live,take,fire.
 rewrite (Direct Logic.eq_refl). by destruct load.
Qed.
Theorem shift (fifo:seq A) (active live pop send take vm fire load released:bool) (req tag old:A):
 (pop=true ->fifo<>[::]) ->
 (send=true ->active=true) ->
 (take=true ->active=false) ->
 (vm=false ->live=false /\ take=fire) ->
 (vm=true ->take=true ->live=true) ->
 (vm=true ->fire=true ->live=true ->take=true) ->
 (vm=true ->load=fire) ->
 (vm=true ->released=take) ->
 chain A ((if pop then behead fifo else fifo) ++ (if send then [::tag] else [::]))
 (box (take || (active && ~~send)) (if take then (if vm then old else req) else tag))
 (box (load && vm || live && ~~released) (if load then req else old))=
 tick A (chain A fifo (box active tag) (box live old)) pop fire req.
Proof.
 move=> Legal Send Available Direct Consume Replace Load Release.
 rewrite (cached _ _ _ _ _ tag old req Consume)
   (held _ _ _ _ _ _ old req (fun H=>proj1 (Direct H)) Load Release).
 apply advance;first exact Legal.
 - move=> Trigger. by rewrite (Send Trigger).
 - move=> Trigger. by rewrite (Available Trigger).
 - move=> H. have [A0 A1]:=Direct H. by rewrite A0 A1;split.
 - move=> H T. by rewrite (Consume H T).
 - move=> H F N. apply (Replace H F). case L:live;first reflexivity.
   rewrite L in N. exfalso. exact (N Logic.eq_refl).
Qed.
End Strip.
Print Assumptions shift.
End CSRPortIFUShift.
