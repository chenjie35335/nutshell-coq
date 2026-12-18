From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
From NutFixed Require Import TLBExecution.
Module EdgeSnapshot.
Import ActualFlatEdgeView ActualRegisterLane.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation state := (view_state v).
Local Notation s := (lane_store v).
Local Notation te := (view_types v).
Lemma snapshot : S.snapshot choices phase states state te.
Proof.
 constructor; first exact (view_root v).
 - move=> x Absent. have Same : TE.find x te = TE.find x S.base.
   { eapply S.X.x0_settle_type_frame; [exact (view_settle v)|exact (S.no_node x Absent)]. }
   exact (S.find_type _ _ _ Same).
 - move=> x b M. exact (view_nodes v x b (snode_is_pending _ _ _ M)).
 - exact (view_connections v).
Qed.
End Runtime.
Print Assumptions snapshot.
End EdgeSnapshot.
