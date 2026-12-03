From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane WBUControlBindings
 WBUControlFields WBUValidCycle RFWriteCone LoExpressionFacts.
Module WBUControlContract.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac cmember := cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto.
Ltac ctype := apply WBUControlFields.WBUControlFields.control_type; cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto.
Lemma rfwen_from_payload_and_valid {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7875%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (8029%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true].
Proof.
 move=> Payload Live.
 have PayloadType : TE.vtyp (7875%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by ctype.
 have ValidType : TE.vtyp (7921%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 by ctype.
 have Member : List.In lo_module_0_stmt_55733 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply WBUControlBindings.WBUControlBindings.control_equation_pending. cmember. }
 have Equation := ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8611%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (7875%num)) (@Eref VarOrder.T (7921%num))) Member.
 have [_ Sink] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ Equation Logic.eq_refl.
 rewrite value_binary in Sink. cbn [LoFirrtl.type_of_fexpr] in Sink.
 rewrite PayloadType ValidType !RFWriteCone.RFWriteCone.value_ref Payload Live in Sink.
 change (Store.acc (8611%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true]) in Sink.
 have C0 : Store.acc (8028%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (8611%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply WBUControlFields.WBUControlFields.control_reference; [cmember|cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 have C1 : Store.acc (8029%num) (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (8028%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply WBUControlFields.WBUControlFields.control_reference; [cmember|cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 rewrite C1 C0 Sink. reflexivity.
Qed.
Theorem controls_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 is_zero (Store.acc (8256%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = false ->
 is_zero (Store.acc (1297%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 is_zero (Store.acc (8320%num) (ActualRegisterLane.ActualRegisterLane.lane_store before)) = true ->
 Store.acc (7967%num) (ActualRegisterLane.ActualRegisterLane.lane_store before) = from_nat 3 0 ->
 Store.acc (7962%num) (ActualRegisterLane.ActualRegisterLane.lane_store before) = from_nat 5 1 ->
 Store.acc (41698%num) (ActualRegisterLane.ActualRegisterLane.lane_store before) = [::true] ->
 Store.acc (7879%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = from_nat 3 0 /\
 Store.acc (8027%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = from_nat 5 1 /\
 Store.acc (8029%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = [::true] /\
 Store.acc (7921%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = [::true].
Proof.
 move=> Enable NoReset NoFlush Fu Dest Wen.
 have [FuCaptured [DestCaptured WenCaptured]] := WBUControlFields.WBUControlFields.control_fields_two_views choices first_phase phase older first_inputs middle inputs states before after Enable.
 have Live := WBUValidCycle.WBUValidCycle.valid_two_views choices first_phase phase older first_inputs middle inputs states before after Enable NoReset NoFlush.
 have Payload : Store.acc (7875%num) (ActualRegisterLane.ActualRegisterLane.lane_store after) = [::true].
 { rewrite WenCaptured Wen. reflexivity. }
 have Write := rfwen_from_payload_and_valid after Payload Live.
 split; first by rewrite FuCaptured Fu.
 split; first by rewrite DestCaptured Dest.
 by split.
Qed.
Theorem actual_controls_two_cycles choices first_phase phase older first_inputs middle inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::] older first_inputs false = Some middle ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] middle inputs false = Some states ->
 exists before after, LoCircuit.LoCircuit.state_at [::] middle = Some before /\ LoCircuit.LoCircuit.state_at [::] states = Some after /\
 (is_zero (Store.acc (8256%num) (LoCircuit.LoCircuit.current_values before)) = false ->
 is_zero (Store.acc (1297%num) (LoCircuit.LoCircuit.current_values before)) = true ->
 is_zero (Store.acc (8320%num) (LoCircuit.LoCircuit.current_values before)) = true ->
 Store.acc (7967%num) (LoCircuit.LoCircuit.current_values before) = from_nat 3 0 ->
 Store.acc (7962%num) (LoCircuit.LoCircuit.current_values before) = from_nat 5 1 ->
 Store.acc (41698%num) (LoCircuit.LoCircuit.current_values before) = [::true] ->
 Store.acc (7879%num) (LoCircuit.LoCircuit.current_values after) = from_nat 3 0 /\
 Store.acc (8027%num) (LoCircuit.LoCircuit.current_values after) = from_nat 5 1 /\
 Store.acc (8029%num) (LoCircuit.LoCircuit.current_values after) = [::true] /\
 Store.acc (7921%num) (LoCircuit.LoCircuit.current_values after) = [::true]).
Proof.
 move=> BeforeRun AfterRun.
 have [before _] := ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices first_phase older first_inputs middle BeforeRun.
 have [after _] := ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices phase middle inputs states AfterRun.
 exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state before),(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
 split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root before). split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 exact (controls_two_views choices first_phase phase older first_inputs middle inputs states before after).
Qed.
Print Assumptions actual_controls_two_cycles.
End WBUControlContract.
