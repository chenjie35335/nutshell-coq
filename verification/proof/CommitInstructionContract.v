From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane CommitInstructionBindings WBUALUWireFacts.



Theorem commit_instruction_next choices phase previous sample states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (8387%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 64) (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have [word [Value Next]] := NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view (8387%num) 64 (7923%num)
 NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_prefix NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_suffix NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_drive_prefix NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_drive_suffix NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_driver_body
 NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_split NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_drive_split NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_reg_member NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_before NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_after NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_drive_after.
 change (Some (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = Some word) in Value.
 have Equal := Some_inj Value. by rewrite -Equal in Next.
Qed.
Theorem commit_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (8387%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) =
 NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 64) (Store.acc (7920%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Next := commit_instruction_next choices first_phase older first_inputs middle before.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after (8387%num) 64 (7923%num) NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_prefix NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_suffix
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_split NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_decl_after NutProof.CommitInstructionBindings.CommitInstructionBindings.instruction_pending_frame.
 by rewrite Carry Next ?wbu_fit64_idempotent.
Qed.
Print Assumptions commit_instruction_next.
Print Assumptions commit_instruction_two_views.
