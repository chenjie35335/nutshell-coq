From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require FetchRequestTagHistory FetchRequestUserOrigin FetchRequestNextPC FetchAcceptedPNPCSuccessor FetchIFUUser ParameterizedRFTransitionCone.
Module FetchRequestRawTagFields.







Lemma pc id request:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(NutProof.FetchRequestUserOrigin.FetchRequestUserOrigin.pc(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request))))=NutProof.FetchRequestUserOrigin.FetchRequestUserOrigin.pc(Store.acc 192%num request).
Proof.
 rewrite !NutProof.FetchIFUUser.FetchIFUUser.pc_low /NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite (low_low _ (Logic.eq_refl true:39<=87))(low_low _ (leqnn 39)).
Qed.
Lemma npc_word word:NutProof.FetchRequestNextPC.FetchRequestNextPC.next_pc(firrtl.LoCircuit.LoCircuit.fit(Fuint 87)word)=NutProof.FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc word.
Proof.
 rewrite /NutProof.FetchRequestNextPC.FetchRequestNextPC.next_pc /NutProof.FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /high !size_low.
 do 87 (let bit:=fresh "bit" in destruct word as[|bit word];[reflexivity|]).
 reflexivity.
Qed.
Lemma npc id request:
 NutProof.FetchRequestNextPC.FetchRequestNextPC.next_pc(NutProof.FetchRequestTagHistory.FetchRequestTagHistory.value(Some(id,request)))=NutProof.FetchAcceptedPNPCSuccessor.FetchAcceptedPNPCSuccessor.npc(Store.acc 192%num request).
Proof. exact(npc_word _). Qed.
Print Assumptions pc.
Print Assumptions npc.
End FetchRequestRawTagFields.
