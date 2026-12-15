From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic ReferenceRFSharedMetadata
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection.
Module ReferenceRFSharedPositionCertificates.






Definition declaration_position p := nth 0 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.statement_positions p) 0.
Definition drive_position p := nth 0 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.statement_positions p) 1.

(* One traversal of the statements, with a shared lane table. Only register
   declarations and connection/invalid targets consult the table. Equality
   of the actual statements at these positions is certified separately. *)
Definition position_check position (st:firrtl.LoCircuit.LoCircuit.stmt) := match st with
 | Sreg reg => all (fun p =>
     if rid reg == NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p then position == declaration_position p else true) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes
 | Sfcnct sink _ | Sinvalid sink => all (fun p =>
     if sink == NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p then position == drive_position p else true) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes
 | _ => true end.
Fixpoint position_scan offset (ss:seq firrtl.LoCircuit.LoCircuit.stmt) : bool := match ss with
 | [::] => true
 | st::tail => position_check offset st && position_scan offset.+1 tail end.
Lemma all_lane_positions_certificate : position_scan 0 lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_lanes_initial_known_certificate :
 all (fun p => NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p \in nut_initial_known) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions all_lane_positions_certificate.
Print Assumptions all_lanes_initial_known_certificate.
End ReferenceRFSharedPositionCertificates.
