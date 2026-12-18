From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import LoRFRegisterFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel TLBExecution TLBRegisters.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module TLBRegisterWidths.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma next_field {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) id width clk before after :
 lo_module_0_stmts=before++@Sreg VarOrder.T
   (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register id width clk)::after ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside id) before ->
 all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside id) after ->
 size (Store.acc id (C.next_registers (view_state view))) = width.
Proof.
 move=> Declaration Before After.
 have Fits:=view_fits view. rewrite Declaration in Fits.
 have Bound:=LoRFRegisterFacts.LoRFRegisterFacts.reset_and_fit_inactive_self
   choices phase [::] before after (view_known view) (lane_store view) (view_types view)
   (view_raw_regs view) (C.next_registers (view_state view)) id width clk Before After Fits.
 by rewrite Bound fit_uint_low size_low.
Qed.
Definition d_widths (s:Store.t) :=
 size (Store.acc (4227%num) s) = 1 /\
 size (Store.acc (4274%num) s) = 64 /\
 size (Store.acc (4276%num) s) = 64 /\
 size (Store.acc (4277%num) s) = 32 /\
 size (Store.acc (4279%num) s) = 64 /\
 size (Store.acc (4281%num) s) = 1.
Lemma d_next {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 d_widths (C.next_registers (view_state view)).
Proof.
 unfold d_widths. repeat split.
 - exact (next_field view (4227%num) 1 (3624%num) ProtocolDRegs.r4227_decl_prefix ProtocolDRegs.r4227_decl_suffix ProtocolDRegs.r4227_decl_split ProtocolDRegs.r4227_decl_before ProtocolDRegs.r4227_decl_after).
 - exact (next_field view (4274%num) 64 (3624%num) ProtocolDRegs.r4274_decl_prefix ProtocolDRegs.r4274_decl_suffix ProtocolDRegs.r4274_decl_split ProtocolDRegs.r4274_decl_before ProtocolDRegs.r4274_decl_after).
 - exact (next_field view (4276%num) 64 (3624%num) ProtocolDRegs.r4276_decl_prefix ProtocolDRegs.r4276_decl_suffix ProtocolDRegs.r4276_decl_split ProtocolDRegs.r4276_decl_before ProtocolDRegs.r4276_decl_after).
 - exact (next_field view (4277%num) 32 (3624%num) ProtocolDRegs.r4277_decl_prefix ProtocolDRegs.r4277_decl_suffix ProtocolDRegs.r4277_decl_split ProtocolDRegs.r4277_decl_before ProtocolDRegs.r4277_decl_after).
 - exact (next_field view (4279%num) 64 (3624%num) ProtocolDRegs.r4279_decl_prefix ProtocolDRegs.r4279_decl_suffix ProtocolDRegs.r4279_decl_split ProtocolDRegs.r4279_decl_before ProtocolDRegs.r4279_decl_after).
 - exact (next_field view (4281%num) 1 (3624%num) ProtocolDRegs.r4281_decl_prefix ProtocolDRegs.r4281_decl_suffix ProtocolDRegs.r4281_decl_split ProtocolDRegs.r4281_decl_before ProtocolDRegs.r4281_decl_after).
Qed.
Definition i_widths (s:Store.t) :=
 size (Store.acc (5929%num) s) = 1 /\
 size (Store.acc (5976%num) s) = 64 /\
 size (Store.acc (5978%num) s) = 64 /\
 size (Store.acc (5979%num) s) = 32 /\
 size (Store.acc (5981%num) s) = 64 /\
 size (Store.acc (5983%num) s) = 1.
Lemma i_next {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states):
 i_widths (C.next_registers (view_state view)).
Proof.
 unfold i_widths. repeat split.
 - exact (next_field view (5929%num) 1 (5767%num) ProtocolIRegs.r5929_decl_prefix ProtocolIRegs.r5929_decl_suffix ProtocolIRegs.r5929_decl_split ProtocolIRegs.r5929_decl_before ProtocolIRegs.r5929_decl_after).
 - exact (next_field view (5976%num) 64 (5767%num) ProtocolIRegs.r5976_decl_prefix ProtocolIRegs.r5976_decl_suffix ProtocolIRegs.r5976_decl_split ProtocolIRegs.r5976_decl_before ProtocolIRegs.r5976_decl_after).
 - exact (next_field view (5978%num) 64 (5767%num) ProtocolIRegs.r5978_decl_prefix ProtocolIRegs.r5978_decl_suffix ProtocolIRegs.r5978_decl_split ProtocolIRegs.r5978_decl_before ProtocolIRegs.r5978_decl_after).
 - exact (next_field view (5979%num) 32 (5767%num) ProtocolIRegs.r5979_decl_prefix ProtocolIRegs.r5979_decl_suffix ProtocolIRegs.r5979_decl_split ProtocolIRegs.r5979_decl_before ProtocolIRegs.r5979_decl_after).
 - exact (next_field view (5981%num) 64 (5767%num) ProtocolIRegs.r5981_decl_prefix ProtocolIRegs.r5981_decl_suffix ProtocolIRegs.r5981_decl_split ProtocolIRegs.r5981_decl_before ProtocolIRegs.r5981_decl_after).
 - exact (next_field view (5983%num) 1 (5767%num) ProtocolIRegs.r5983_decl_prefix ProtocolIRegs.r5983_decl_suffix ProtocolIRegs.r5983_decl_split ProtocolIRegs.r5983_decl_before ProtocolIRegs.r5983_decl_after).
Qed.
End TLBRegisterWidths.
Print Assumptions TLBRegisterWidths.d_next.
Print Assumptions TLBRegisterWidths.i_next.
