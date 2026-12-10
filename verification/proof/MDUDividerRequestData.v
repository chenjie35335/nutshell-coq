From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerRequestGhost MDUDividerCaptureFields MDUResetCountdownHistory ParameterizedRFTransitionCone.
Module MDUDividerRequestData.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module C:=MDUDividerCaptureFields.MDUDividerCaptureFields.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition data_facts store req:Prop:=
 Store.acc 44505%num store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44879%num(G.launch req)) /\
 Store.acc 44503%num store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 44875%num(G.launch req)) /\
 Store.acc 44501%num store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 44874%num(G.launch req)) /\
 Store.acc 44499%num store=LoCircuit.LoCircuit.fit(Fuint 65)(Store.acc 44872%num(G.launch req)).
Theorem history_data choices k states tokens stores current:
 G.history choices k states tokens stores current ->
 forall previous inputs(view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req,
 current=Some req ->data_facts(L.lane_store view)req.
Proof.
 move=>History. induction History as[ii initial k inputs states view Init Eval|k older i0 s0 i1 s1 tokens stores current entry v0 v1 Past IH Entry Eval];move=>previous nextinputs now req At.
 - discriminate At.
 - rewrite -(MDUResetCountdownHistory.MDUResetCountdownHistory.same_store v1 now).
   have[AS[QS[Divisor Dividend]]]:=C.current_fields choices _ _ _ _ _ _ _ v0 v1.
   unfold G.advance in At.
   case Reset:(is_zero(Store.acc 1297%num(L.lane_store v0)))in At;last discriminate At.
   case New:(is_zero(Store.acc 44523%num(L.lane_store v0)))in At.
   + case Output:(is_zero(Store.acc 44420%num(L.lane_store v0)))in At;last discriminate At.
     have[OldAS[OldQS[OldDivisor OldDividend]]]:=IH older i0 v0 req At.
     rewrite New OldAS P.fit_idempotent in AS.
     rewrite New OldQS P.fit_idempotent in QS.
     rewrite New OldDivisor P.fit_idempotent in Divisor.
     rewrite New OldDividend P.fit_idempotent in Dividend.
     exact(conj AS(conj QS(conj Divisor Dividend))).
   + rewrite At in Entry. have Birth:=proj2 Entry.
     destruct Birth as[Cycle[Launch[Slot[Saved Tail]]]].
     unfold data_facts. rewrite Launch.
     rewrite New in AS,QS,Divisor,Dividend.
     exact(conj AS(conj QS(conj Divisor Dividend))).
Qed.
Print Assumptions history_data.
End MDUDividerRequestData.
