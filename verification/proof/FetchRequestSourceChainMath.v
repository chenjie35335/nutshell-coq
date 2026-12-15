From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchRequestTagHistory FetchRequestUserOrigin FetchAcceptedPNPCSuccessor.
Module FetchRequestSourceChainMath.

Definition request_pc(request:Store.t):bits:=FetchRequestUserOrigin.FetchRequestUserOrigin.pc(Store.acc 192%num request).
Definition request_npc(request:Store.t):bits:=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num request).
Fixpoint chain_from(start:bits)(tags:seq NutProof.FetchRequestTagHistory.FetchRequestTagHistory.source)(finish:bits):Prop:=
 match tags with
 | [::]=>start=finish
 | Some(_,request)::rest=>start=request_pc request /\chain_from(request_npc request)rest finish
 | None::_=>False
 end.
Definition connected(tags:seq NutProof.FetchRequestTagHistory.FetchRequestTagHistory.source)(finish:bits):Prop:=exists start,chain_from start tags finish.
Definition pending_list(pending:NutProof.FetchRequestTagHistory.FetchRequestTagHistory.source):seq NutProof.FetchRequestTagHistory.FetchRequestTagHistory.source:=match pending with None=>[::]|Some tag=>[::Some tag]end.
Lemma pending_none:pending_list None=[::]. Proof. reflexivity. Qed.
Lemma pending_some id request:pending_list(Some(id,request))=[::Some(id,request)]. Proof. reflexivity. Qed.
Theorem connected_nil finish:connected [::] finish.
Proof. exists finish. reflexivity. Qed.
Theorem connected_pop_prefix prefix suffix finish:
 connected(prefix++suffix)finish ->connected(behead prefix++suffix)finish.
Proof.
 case:prefix=>[|[[id request]|]prefix];first exact(fun H=>H).
 - move=>[start[_ Tail]]. exists(request_npc request). exact Tail.
 - move=>[start Impossible]. contradiction.
Qed.
Lemma chain_append tags start endpoint id request:
 chain_from start tags endpoint ->request_pc request=endpoint ->
 chain_from start(tags++[::Some(id,request)])(request_npc request).
Proof.
 elim:tags start=>[|[[head_id head_request]|]rest IH]start /=.
 - move=>Same PC. split;[by rewrite Same PC|reflexivity].
 - move=>[Head Tail]PC. split;first exact Head. exact(IH _ Tail PC).
 - move=>Impossible. contradiction.
Qed.
Theorem connected_append tags endpoint id request:
 connected tags endpoint ->request_pc request=endpoint ->
 connected(tags++[::Some(id,request)])(request_npc request).
Proof. move=>[start Chain]PC. exists start. exact(chain_append _ _ _ _ _ Chain PC). Qed.
End FetchRequestSourceChainMath.
Print Assumptions FetchRequestSourceChainMath.connected_append.
