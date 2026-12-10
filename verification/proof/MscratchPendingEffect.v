From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MscratchActualStep MscratchWriteHold MscratchRegisterStep.
Module MscratchPendingEffect.
(* Physical events are extracted from real views. Slots are supplied by the
 common token history; this file does not claim the missing token/effect join. *)
Record effect := Effect {
 effect_cycle : nat;
 effect_ex_token : option nat;
 effect_wb_token : option nat;
 effect_checker_token : option nat;
 effect_ex_instruction : bits;
 effect_csr_instruction : bits;
 effect_address : bits;
 effect_wdata : bits;
 effect_masked : bits;
 effect_permission_gate : bool;
 effect_illegal_access : bool;
 effect_reset : bool;
 effect_write : bool;
 effect_old : bits;
 effect_new : bits;
 effect_delayed : bits
}.
Definition actual_effect {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle ex wb checker : effect :=
 let store := NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view in
 let next := LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view) in
 Effect cycle ex wb checker
 (Store.acc (7678%num) store) (Store.acc (41537%num) store)
 (Store.acc (43683%num) store) (Store.acc (43706%num) store) (Store.acc (43833%num) store)
 (~~is_zero (Store.acc (43804%num) store)) (~~is_zero (Store.acc (43316%num) store))
 (~~is_zero (Store.acc (41544%num) store)) (~~is_zero (Store.acc (43834%num) store))
 (Store.acc (41899%num) store) (Store.acc (41899%num) next) (Store.acc (41900%num) next).
Definition physical_contract (e : effect) : Prop :=
 effect_new e = (if effect_reset e then LoCircuit.LoCircuit.fit (Fuint 64) [::false]
 else if effect_write e then LoCircuit.LoCircuit.fit (Fuint 64) (effect_masked e)
 else LoCircuit.LoCircuit.fit (Fuint 64) (effect_old e)) /\
 effect_delayed e = LoCircuit.LoCircuit.fit (Fuint 64) (effect_old e).
Lemma actual_effect_contract {choices phase previous inputs states}
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) cycle ex wb checker :
 physical_contract (actual_effect view cycle ex wb checker).
Proof.
 unfold physical_contract, actual_effect.
 cbn [effect_new effect_reset effect_write effect_masked effect_old effect_delayed].
 split.
 - case Reset: (is_zero (Store.acc (41544%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + case Write: (is_zero (Store.acc (43834%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
     * exact (NutProof.MscratchWriteHold.MscratchWriteHold.hold view Reset Write).
     * exact (NutProof.MscratchWriteHold.MscratchWriteHold.write view Reset Write).
   + exact (NutProof.MscratchActualStep.MscratchActualStep.reset view Reset).
 - exact (NutProof.MscratchRegisterStep.MscratchRegisterStep.mscratch_delay_next view).
Qed.
Inductive history (choices : LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> LoCircuit.LoCircuit.circuit_state -> seq effect -> Prop :=
| first : forall initial_inputs initial k inputs states
 (view : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::] initial inputs false = Some states ->
 history choices k states [::]
| advance : forall k older i0 s0 i1 s1 events ex wb checker
 (v0 : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1 : NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 history choices k s0 events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 history choices k.+1 s1 (actual_effect v0 k ex wb checker :: events).
Theorem history_physical choices k states events : history choices k states events ->
 List.Forall physical_contract events.
Proof.
 move=> History. induction History.
 - constructor.
 - constructor; [exact (actual_effect_contract v0 k ex wb checker)|exact IHHistory].
Qed.
Print Assumptions actual_effect_contract.
Print Assumptions history_physical.
End MscratchPendingEffect.
