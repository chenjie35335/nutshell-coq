From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortReference RFPortIMC RFPortJoint
 RFPortJointWide RFPortLoadEffects RFPortCLUIEffect RFPortJointCSR.
Module RFJointAll.
Module J:=RFJoint.
(* Local effect cover. This interface retains the per-family source and timing
   premises. The history interface discharges them for particular families. *)
Definition rules:=J.union RFJointWide.rules
 (J.union RFLoads.accepts (J.union RFCLUI.accepts RFJointCSR.accepts)).
Theorem checked:J.proved rules.
Proof. exact (J.combine _ _ RFJointWide.checked
 (J.combine _ _ RFLoads.checked (J.combine _ _ RFCLUI.checked RFJointCSR.checked))). Qed.
Definition supported choices inputs result :=
 forall e, List.In e ReferenceLayout.lanes -> J.obligation rules e choices inputs result.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 supported choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (RFJointAssertions.all_registers rules checked choices inputs result). Qed.
Print Assumptions checked.
Print Assumptions generated.
End RFJointAll.
