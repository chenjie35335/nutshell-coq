From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel RFInitializationBase ReferenceRFSharedMetadata
 ReferenceRFSharedFrameCertificates ReferenceRFSharedRegisterView.
Module ReferenceRFSharedInitialization.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.

(* This theorem describes the resetting=true evaluator initialization, whose
   inactive-self register policy produces zero. It does not assume an external
   reset input is asserted and does not constrain an arbitrary edge state. *)
Theorem initial_lane_zero p choices inputs states :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false.
Proof.
 move=> Member Run.
 have [_ After] := NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_declaration_frames p Member.
 exact (NutProof.RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]
   (0%num) [::] [::] inputs states lo_module_0_ports lo_module_0_stmts
   (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)
   (take (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts)
   Logic.eq_refl (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_declaration_split p Member) After
   (NutProof.ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_pending_frame p Member) Run).
Qed.

(* M.lanes covers precisely architectural indices 1..31, as established by
   M.lanes_cover_nonzero_registers. Each fact is about the same actual root
   state, not a separate existential state chosen independently per lane. *)
Theorem initial_all_nonzero_rf_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 List.Forall (fun p =>
   Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.current_values state) = nseq 64 false /\
   Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers state) = nseq 64 false) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Proof.
 move=> Run.
 have [state [Root Existing]] := NutProof.RFInitializationBase.RFInitializationBase.initial_rf_lanes_zero choices inputs states Run.
 exists state. split; first exact Root.
 apply List.Forall_forall. move=> p Member.
 have [lane_state [LaneRoot [Current Next]]] := initial_lane_zero p choices inputs states Member Run.
 rewrite Root in LaneRoot.
 have Equal := Some_inj LaneRoot. subst lane_state.
 exact (conj Current Next).
Qed.
Print Assumptions initial_lane_zero.
Print Assumptions initial_all_nonzero_rf_zero.
End ReferenceRFSharedInitialization.
