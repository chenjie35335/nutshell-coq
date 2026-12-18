From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointDispatch
 RFPortJointLoadIdle RFPortJointLoadPolicy RFPortJointLoadDispatch LSUIdleHistory.
Module RFJointIdleHistory.
Local Opaque lo_module_0_stmts.
Theorem always choices inputs : lo_assumptions_along choices inputs ->
 RFJointLoadIdle.always choices inputs.
Proof.
 move=> Along start xs rest previous sample states v Init Whole Exec.
 exact (proj1 (LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (sample::rest)
   previous sample states v Init Along Whole Exec)).
Qed.
Theorem requests base rest effects choices inputs :
 lo_assumptions_along choices inputs ->
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base RFJointLoadIdle.load rest effects) ->
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base RFJointLoadDispatch.request rest effects).
Proof.
 move=> Along. exact (RFJointLoadIdle.reduce _ _ _ _ _ (always _ _ Along)).
Qed.
Print Assumptions requests.
End RFJointIdleHistory.
