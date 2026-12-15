From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchPendingEffect MscratchHistoryFrames MisaRegisterBindings MisaRegisterStep.
Module MisaPendingEffect.




Definition effect:=NutProof.MscratchPendingEffect.MscratchPendingEffect.effect.
Definition actual_effect {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle ex wb checker : effect :=
 let store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 let next:=firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 NutProof.MscratchPendingEffect.MscratchPendingEffect.Effect cycle ex wb checker (Store.acc (7678%num) store) (Store.acc (41537%num) store)
 (Store.acc (43683%num) store) (Store.acc (43706%num) store) (Store.acc (43902%num) store)
 (~~is_zero (Store.acc (43804%num) store)) (~~is_zero (Store.acc (43316%num) store))
 (~~is_zero (Store.acc (41544%num) store)) (~~is_zero (Store.acc (43903%num) store))
 (Store.acc (41911%num) store) (Store.acc (41911%num) next) (Store.acc (41912%num) next).
Definition delayed_contract (e:effect) : Prop :=NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_delayed e=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_old e).
Lemma actual_delayed {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle ex wb checker :
 delayed_contract (actual_effect view cycle ex wb checker).
Proof.
 unfold delayed_contract,actual_effect. cbn [NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_delayed NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_old].
 exact (MisaRegisterStep.MisaRegisterStep.misa_delay_next view).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known.
Lemma dut_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41911%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_initial_known). Qed.
Lemma delay_pending_frame : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (41912%num)) nut_pending.
Proof. exact (MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_initial_known). Qed.
Lemma commits_to_next_view choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) cycle ex wb checker :
 Store.acc (41911%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_new (actual_effect v0 cycle ex wb checker) /\
 Store.acc (41912%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))=NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_delayed (actual_effect v0 cycle ex wb checker).
Proof.
 unfold actual_effect. cbn [NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_new NutProof.MscratchPendingEffect.MscratchPendingEffect.effect_delayed].
 split.
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41911%num) 64 (41545%num)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_dut_decl_after dut_pending_frame).
 - exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 (41912%num) 64 (41545%num)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_prefix NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_suffix (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state v0) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)
 NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_split NutProof.MisaRegisterBindings.MisaRegisterBindings.misa_delay_decl_after delay_pending_frame).
Qed.
Print Assumptions actual_delayed.
Print Assumptions commits_to_next_view.
End MisaPendingEffect.
