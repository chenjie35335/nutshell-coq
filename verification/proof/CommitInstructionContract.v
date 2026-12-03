From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane CommitInstructionBindings WBUALUWireFacts.
Module IB := CommitInstructionBindings.CommitInstructionBindings.
Module IV := ActualFlatEdgeView.ActualFlatEdgeView.
Module IL := ActualRegisterLane.ActualRegisterLane.
Theorem commit_instruction_next choices phase previous sample states
 (view:IV.edge_view choices phase previous sample states) :
 Store.acc (8387%num) (IV.C.next_registers (IV.view_state view)) =
 IV.C.fit (Fuint 64) (Store.acc (7920%num) (IL.lane_store view)).
Proof.
 have [word [Value Next]] := IL.lane_driver_value view (8387%num) 64 (7923%num)
 IB.instruction_decl_prefix IB.instruction_decl_suffix IB.instruction_drive_prefix IB.instruction_drive_suffix IB.instruction_driver_body
 IB.instruction_decl_split IB.instruction_drive_split IB.instruction_reg_member IB.instruction_decl_before IB.instruction_decl_after IB.instruction_drive_after.
 change (Some (Store.acc (7920%num) (IL.lane_store view)) = Some word) in Value.
 have Equal := Some_inj Value. by rewrite -Equal in Next.
Qed.
Theorem commit_instruction_two_views choices first_phase phase older first_inputs middle inputs states
 (before:IV.edge_view choices first_phase older first_inputs middle)
 (after:IV.edge_view choices phase middle inputs states) :
 Store.acc (8387%num) (IL.lane_store after) =
 IV.C.fit (Fuint 64) (Store.acc (7920%num) (IL.lane_store before)).
Proof.
 have Next := commit_instruction_next choices first_phase older first_inputs middle before.
 have Carry := IL.lane_current_carry after (8387%num) 64 (7923%num) IB.instruction_decl_prefix IB.instruction_decl_suffix
 (IV.view_state before) (IV.view_root before) IB.instruction_decl_split IB.instruction_decl_after IB.instruction_pending_frame.
 by rewrite Carry Next ?wbu_fit64_idempotent.
Qed.
Print Assumptions commit_instruction_next.
Print Assumptions commit_instruction_two_views.
