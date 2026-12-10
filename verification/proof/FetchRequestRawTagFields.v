From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchRequestTagHistory FetchRequestUserOrigin FetchRequestNextPC FetchAcceptedPNPCSuccessor FetchIFUUser ParameterizedRFTransitionCone.
Module FetchRequestRawTagFields.
Module C:=LoCircuit.LoCircuit.
Module T:=FetchRequestTagHistory.FetchRequestTagHistory.
Module U:=FetchRequestUserOrigin.FetchRequestUserOrigin.
Module N:=FetchRequestNextPC.FetchRequestNextPC.
Module S:=FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.
Module I:=FetchIFUUser.FetchIFUUser.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma pc id request:
 C.fit(Fuint 39)(U.pc(T.value(Some(id,request))))=U.pc(Store.acc 192%num request).
Proof.
 rewrite !I.pc_low /T.value !P.fit_uint_low.
 by rewrite (low_low _ (Logic.eq_refl true:39<=87))(low_low _ (leqnn 39)).
Qed.
Lemma npc_word word:N.next_pc(C.fit(Fuint 87)word)=S.npc word.
Proof.
 rewrite /N.next_pc /S.npc P.fit_uint_low /high !size_low.
 do 87 (let bit:=fresh "bit" in destruct word as[|bit word];[reflexivity|]).
 reflexivity.
Qed.
Lemma npc id request:
 N.next_pc(T.value(Some(id,request)))=S.npc(Store.acc 192%num request).
Proof. exact(npc_word _). Qed.
Print Assumptions pc.
Print Assumptions npc.
End FetchRequestRawTagFields.
