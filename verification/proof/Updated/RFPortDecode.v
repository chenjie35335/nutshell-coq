From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import RFReadComparison LoExpressionFacts.
From NutUpdated Require Import RFPortCertificates RFPortRegister RFPortTransition TLBExecution.
Import ActualFlatEdgeView ActualRegisterLane DUTRFSharedMetadata DUTRFSharedTransitionView.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutUpdated Require Import RFPortRead RFPortRun.
Import DUTRFIndexedReadCore.
Module RFDecode.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp lanes.
Section Port.
Context {choices phase previous inputs states} (view:edge_view choices phase previous inputs states).
Local Notation te := (view_types view).
Local Notation s := (lane_store view).
Lemma bank_type i : List.In i indices -> TE.vtyp (bank_register i) te = Fuint 64.
Proof.
 move=> M. have In : List.In i (map rf_index lanes) by rewrite lanes_cover_nonzero_registers.
 apply List.in_map_iff in In as [p [Eq Member]]. subst i.
 change (TE.vtyp (RFTrace.bank (rf_index p)) te = Fuint 64).
 rewrite -(RFTrace.bank_id p Member).
 exact (lane_register_type p choices phase previous inputs states view Member).
Qed.

(* The initial validif is used for its type only. Once the selected
   nonzero input has been reached, no later comparison can replace it. *)
Lemma mux_prefix right selected :
 selected < 32 -> Store.acc (read_index right) s = from_nat 5 selected ->
 forall n, n < 32 ->
 TE.vtyp (mux_identifier right n) te = Fuint 64 /\
 (0 < selected -> selected <= n ->
   Store.acc (mux_identifier right n) s = C.fit (Fuint 64) (Store.acc (bank_register selected) s)).
Proof.
 move=> Bound Value. elim=> [|n IH] Limit.
 - have T := proj1 (view_nodes view (mux_identifier right 0) (first_body right)
     (read_node right _ _ ltac:(right; by left))).
   split.
   + change (TE.vtyp (mux_identifier right 0) te = TE.vtyp (bank_register 0) te) in T.
     rewrite T. exact (lane_type_from_frame view _ _ slot0_base slot0_frame).
   + move=> Pos Le. have Bad := leq_trans Pos Le. discriminate Bad.
 - have [PriorType Prior] := IH (ltnW Limit).
   have In : List.In n.+1 indices.
   { unfold indices. apply iota_contains; first lia. apply/ltP. exact Limit. }
   have B := bank_type _ In.
   have Node := view_nodes view (mux_identifier right n.+1) (mux_body right n.+1)
     (read_node right _ _ ltac:(unfold items; do 4 right; exact (List.in_map (fun k => @Snode VarOrder.T (mux_identifier right k) (mux_body right k)) indices n.+1 In))).
   have [NodeType Val] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
   unfold mux_body in NodeType,Val. cbn [LoFirrtl.type_of_fexpr Nat.pred] in NodeType.
   rewrite B PriorType in NodeType. split; first exact NodeType.
   move=> Positive Reached.
   have Check := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ literal_checks In.
   move/andP: Check => [/andP [/andP [/eqP Width WidthBound] /eqP Encoding] NumberBound].
   have DestWidth : size (Store.acc (read_index right) s) = 5 by rewrite Value size_from_nat.
   have Decode := comparison_normalized (read_parameters right n.+1) te s
     (read_index_type view right) DestWidth Width WidthBound Encoding.
   change (C.value (comparison (read_parameters right n.+1)) s te =
     [:: Store.acc (read_index right) s == from_nat 5 n.+1]) in Decode.
   rewrite Value (RFReadComparison.RFReadComparison.encoded_five_equal _ _ Bound NumberBound) in Decode.
   rewrite (value_mux64 _ (@Eref VarOrder.T (bank_register n.+1))
     (@Eref VarOrder.T (mux_identifier right n)) s te B PriorType) in Val.
   cbn [LoFirrtl.type_of_fexpr Nat.pred] in Val. rewrite B PriorType Decode !value_ref in Val.
   case Same: (selected == n.+1) in Val.
   + move/eqP: Same => ->. exact Val.
   + have Earlier : selected <= n.
     { move/ltP: Positive => P. move/leP: Reached => R.
       have Different : selected <> n.+1 by move=> Eq; rewrite Eq eqxx in Same.
       apply/leP. lia. }
     rewrite (Prior Positive Earlier) in Val.
     exact (eq_trans Val (fit_idempotent 64 (Store.acc (bank_register selected) s))).
Qed.

Theorem actual_gated_bank_read right :
 let index := to_nat (Store.acc (read_index right) s) in
 Store.acc (gated_output right) s =
 if index == 0 then zeros 64 else C.fit (Fuint 64) (Store.acc (bank_register index) s).
Proof.
 cbn zeta. set index := to_nat (Store.acc (read_index right) s).
 have [Bound Encoding] := actual_source_index view right.
 have G := view_nodes view (zero_guard right) (guard_body right)
    (read_node right _ _ ltac:(by left)).
 have [_ Guard] := node_legacy _ _ _ _ _ _ _ G Logic.eq_refl.
 unfold guard_body in Guard.
 rewrite (zero_comparison_value te s _ index (read_index_type view right) Encoding Bound) in Guard.
 change (Store.acc (zero_guard right) s = [::index == 0]) in Guard.
 have [LastType LastValue] := mux_prefix right index Bound Encoding 31 (erefl true).
 have Out := view_nodes view (read_output right) (last_body right)
    (read_node right _ _ ltac:(do 2 right; by left)).
 have [OutputType Output] := node_legacy _ _ _ _ _ _ _ Out Logic.eq_refl.
 unfold last_body in OutputType, Output. cbn [LoFirrtl.type_of_fexpr] in OutputType, Output.
 rewrite LastType in OutputType,Output. rewrite value_ref in Output.
 have Gate := view_nodes view (gated_output right) (gate_body right)
    (read_node right _ _ ltac:(do 3 right; by left)).
 have [_ Final] := node_legacy _ _ _ _ _ _ _ Gate Logic.eq_refl.
 unfold gate_body in Final. rewrite value_mux in Final.
 cbn [LoFirrtl.type_of_fexpr] in Final. rewrite OutputType !value_ref Guard in Final.
 case Zero: (index == 0) in Final *; first exact Final.
 have Positive : 0 < index by rewrite lt0n /negb Zero.
 have Le : index <= 31 := Bound.
 rewrite Output (LastValue Positive Le) !fit_idempotent in Final.
 change (Store.acc (gated_output right) s =
   C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64) (Store.acc (bank_register index) s)))) in Final.
 by rewrite zext0 fit_idempotent in Final.
Qed.
End Port.
Print Assumptions actual_gated_bank_read.
End RFDecode.
