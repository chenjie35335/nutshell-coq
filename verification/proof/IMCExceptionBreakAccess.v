From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCExceptionObservationBoundary IMCExceptionBreakPacket.
Module IMCExceptionBreakAccess.
Import IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.
Import IMCExceptionBreakPacket.IMCExceptionBreakPacket.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

(* A winning guard by itself permits lower guards to be high. Once
   physical same-owner sources are included, the apparent exception
   for EBREAK and a simultaneous IAF is unreachable in this domain. *)
Definition access_clear_at_commit choices samples :=
 observed choices samples (fun d _=>is_zero(Store.acc 41530%num d)=true).
Theorem priority_exact choices samples :
 event_inputs choices samples ->
 (priority_inputs choices samples <-> access_clear_at_commit choices samples).
Proof.
 move=>Events. split.
 - intros Priority initial Init ex before after records Run A B Bound Valid.
   have [_ [_ Cover]]:=Events initial Init ex before after records Run A B Bound Valid.
   have Limit:=Priority initial Init ex before after records Run A B Bound Valid.
   exact((proj1(priority_window choices initial _ ex before after
       (proj1 A) (proj1 B) Valid Cover)) Limit).
 - intros Clear initial Init ex before after records Run A B Bound Valid Access.
   by rewrite (Clear initial Init ex before after records Run A B Bound Valid) in Access.
Qed.
End IMCExceptionBreakAccess.
