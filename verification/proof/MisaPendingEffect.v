From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchPendingEffect MscratchHistoryFrames MisaRegisterBindings MisaRegisterStep.
Module MisaPendingEffect.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module E:=MscratchPendingEffect.MscratchPendingEffect.
Module B:=MisaRegisterBindings.MisaRegisterBindings.
Definition effect:=E.effect.
Definition actual_effect {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) cycle ex wb checker : effect :=
 let store:=C.current_values (V.view_state view) in
 let next:=C.next_registers (V.view_state view) in
 E.Effect cycle ex wb checker (Store.acc (7678%num) store) (Store.acc (41537%num) store)
 (Store.acc (43683%num) store) (Store.acc (43706%num) store) (Store.acc (43902%num) store)
 (~~is_zero (Store.acc (43804%num) store)) (~~is_zero (Store.acc (43316%num) store))
 (~~is_zero (Store.acc (41544%num) store)) (~~is_zero (Store.acc (43903%num) store))
 (Store.acc (41911%num) store) (Store.acc (41911%num) next) (Store.acc (41912%num) next).
Definition delayed_contract (e:effect) : Prop :=E.effect_delayed e=C.fit (Fuint 64) (E.effect_old e).
Lemma actual_delayed {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) cycle ex wb checker :
 delayed_contract (actual_effect view cycle ex wb checker).
Proof.
 unfold delayed_contract,actual_effect. cbn [E.effect_delayed E.effect_old].
 exact (MisaRegisterStep.MisaRegisterStep.misa_delay_next view).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env nut_initial_known.
Lemma dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41911%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ B.misa_dut_initial_known). Qed.
Lemma delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41912%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ B.misa_delay_initial_known). Qed.
Lemma commits_to_next_view choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0) (v1:V.edge_view choices p1 s0 i1 s1) cycle ex wb checker :
 Store.acc (41911%num) (C.current_values (V.view_state v1))=E.effect_new (actual_effect v0 cycle ex wb checker) /\
 Store.acc (41912%num) (C.current_values (V.view_state v1))=E.effect_delayed (actual_effect v0 cycle ex wb checker).
Proof.
 unfold actual_effect. cbn [E.effect_new E.effect_delayed].
 split.
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41911%num) 64 (41545%num)
 B.misa_dut_decl_prefix B.misa_dut_decl_suffix (V.view_state v0) (V.view_root v0)
 B.misa_dut_decl_split B.misa_dut_decl_after dut_pending_frame).
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41912%num) 64 (41545%num)
 B.misa_delay_decl_prefix B.misa_delay_decl_suffix (V.view_state v0) (V.view_root v0)
 B.misa_delay_decl_split B.misa_delay_decl_after delay_pending_frame).
Qed.
Print Assumptions actual_delayed.
Print Assumptions commits_to_next_view.
End MisaPendingEffect.
