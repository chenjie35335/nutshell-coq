From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require GeneralCommitObservation PipelineResetCoherence ActualReferenceReset.
From NutProof Require IMCExceptionSavedReset IMCExceptionSavedInvalid IMCExceptionFaultOwnerCommit IMCExceptionFaultOwnerValid.
Module IMCExceptionSavedStartup.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import IMCExceptionTrapRetiming.IMCExceptionTrapRetiming.
Import IMCExceptionSavedReset.IMCExceptionSavedReset.
Import IMCExceptionSavedInvalid.IMCExceptionSavedInvalid.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

Section Startup.
Context {choices} {reset_inputs:seq (VarOrder.T*bits)} {initial i0 s0 p1 i1 s1 p2 i2 s2}
 (first:edge_view choices (LoFormalExpr.LoFormalExpr.Cycle 0) initial i0 s0)
 (second:edge_view choices p1 s0 i1 s1)
 (third:edge_view choices p2 s1 i2 s2).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
   1 [::lo_module_0] 0%num [::] [::] reset_inputs true=Some initial.
Hypothesis Reset:is_zero (Store.acc 1297%num (lane_store first))=false.
Hypothesis Clear1:is_zero (Store.acc 1297%num (lane_store second))=true.
Hypothesis Clear2:is_zero (Store.acc 1297%num (lane_store third))=true.

(* Only the startup beat is reset. The first two delayed DUT values
   come from the formal initial store, and the third is the reset EX
   update. The checker is inactive for both later beats. *)
Lemma hot : is_zero (Store.acc 8902%num (lane_store first))=false.
Proof. by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal first). Qed.

Theorem first_saved tag :
 paired tag (lane_store first) (LoCircuit.LoCircuit.next_registers (view_state first)).
Proof. exact(paired_first first Init tag hot). Qed.

Theorem second_saved tag :
 paired tag (lane_store second) (LoCircuit.LoCircuit.next_registers (view_state second)).
Proof.
 have ResetWB:is_zero (Store.acc 7922%num (lane_store first))=false
   by rewrite (proj2 (PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ first)).
 have Bubble:=GeneralCommitObservation.reference_valid_two_views_reset choices _ _ _ _ _ _ _ first second ResetWB.
 have RefClear:is_zero (Store.acc 8902%num (lane_store second))=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal second).
 rewrite /paired (one_edge first second tag) (invalid second tag RefClear Bubble) (ref_carry first second tag).
 by rewrite (initial_dut first Init tag false) (reference_reset first tag hot).
Qed.

Theorem third_saved tag :
 paired tag (lane_store third) (LoCircuit.LoCircuit.next_registers (view_state third)).
Proof.
 have Bubble:Store.acc 9772%num (lane_store third)=[::false]
   by rewrite (IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.commit_slot first second third)
      Reset /= andbF.
 have RefClear:is_zero (Store.acc 8902%num (lane_store third))=true
   by rewrite (ActualReferenceReset.ActualReferenceReset.reference_reset_equal third).
 have OnReset:is_zero (Store.acc 41544%num (lane_store first))=false
   by rewrite (IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.reset_alias first).
 apply (paired_hold first second third tag (second_saved tag)).
 - by rewrite (dut_reset first tag OnReset) (initial_dut first Init tag false).
 - exact(invalid third tag RefClear Bubble).
Qed.
End Startup.
End IMCExceptionSavedStartup.
