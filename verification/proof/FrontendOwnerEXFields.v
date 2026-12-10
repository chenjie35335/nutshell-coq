From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendOwnerLiveSources IssuePacketPCOwnerChain IssuePredictionOwnerGhost.
Module FrontendOwnerEXFields.
Module F:=FrontendOwnerLiveSources.FrontendOwnerLiveSources.
Module J:=F.J. Module L:=F.L. Module P:=F.P. Module A:=F.A.
Module G:=IssuePredictionOwnerGhost.IssuePredictionOwnerGhost.
Theorem actual_fields choices initial whole current entry last origins items sources owners owner:
 J.flow choices initial whole current entry last origins items sources owners ->
 F.T.ex_token(P.tokens choices current)=Some owner ->
 exists id capture,owners owner=Some(id,capture) /\ DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices id capture /\
 Store.acc 7676%num(A.lane_store(P.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51299%num capture) /\
 Store.acc 7674%num(A.lane_store(P.actual choices current))=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 51298%num capture).
Proof.
 move=>Flow Slot.
 have[issue[id[capture[At[Source[Event[PC[PNPC Branch]]]]]]]]:=F.live_source _ _ _ _ _ _ _ _ _ _ owner Flow(or_introl Slot).
 have History:=F.history _ _ _ _ _ _ _ _ _ _ Flow.
 have EXPC:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc _ _ _ _ _ _ _(P.actual choices current)owner issue History Slot At.
 have EXPNPC:=G.same_owner_ex _ _ _ _ _ _ _ owner issue(P.actual choices current)History Slot At.
 unfold G.predicted in EXPNPC. rewrite At in EXPNPC. cbn[F.X.field_value]in EXPNPC.
 rewrite PC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in EXPC.
 rewrite PNPC ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in EXPNPC.
 exists id,capture. exact(conj Source(conj Event(conj EXPC EXPNPC))).
Qed.
Print Assumptions actual_fields.
End FrontendOwnerEXFields.
