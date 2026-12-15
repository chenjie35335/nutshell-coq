From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
From NutProof Require IMCExceptionTrapBindings.

Module IMCExceptionTrapUpdate.
Import IMCExceptionTrapBindings.IMCExceptionTrapBindings.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp.
Lemma member i : i < size nodes ->
 List.In (nth (@Sskip VarOrder.T) nodes i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Bound. apply pending. exact(nth_list_member _ _ _ _ Bound). Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Local Notation wires := (ActualRegisterLane.ActualRegisterLane.lane_store view).
Lemma mux i w dst guard a b :
 i < size nodes ->
 nth (@Sskip VarOrder.T) nodes i = @Snode VarOrder.T dst
    (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 (a,Fuint w) \in fields -> (b,Fuint w) \in fields ->
 Store.acc dst wires = low w (if is_zero (Store.acc guard wires) then Store.acc b wires else Store.acc a wires).
Proof.
 move=>Bound Entry Left Right.
 have In:=member i Bound. rewrite Entry in In.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (field_type view _ _ Left) (field_type view _ _ Right) Nat.max_id maxnn subnn !zext0 in Value.
 rewrite Value. case:(is_zero (Store.acc guard wires));apply fit_uint_low.
Qed.

(* Covers both the machine trap and the pass-through arm, including
   simultaneous normal writes. The regular writer need not be disabled. *)
Theorem mepc_mcause_arbitration :
 let machine := ~~ is_zero (Store.acc 42680%num wires) && is_zero (Store.acc 42784%num wires) in
 Store.acc 41990%num wires = low 64 (if machine then Store.acc 42794%num wires else Store.acc 42683%num wires) /\
 Store.acc 41992%num wires = low 64 (if machine then Store.acc 42795%num wires else Store.acc 42685%num wires).
Proof.
 cbv beta zeta.
 rewrite (mux 256 64 41990%num 42680%num 42684%num 42683%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 257 64 41992%num 42680%num 42686%num 42685%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 254 64 42684%num 42784%num 42683%num 42794%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 255 64 42686%num 42784%num 42685%num 42795%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 case:(is_zero (Store.acc 42680%num wires));case:(is_zero (Store.acc 42784%num wires));
 cbn [negb andb];split;first [reflexivity|exact(low_low _ (leqnn 64))].
Qed.
Theorem mtval_arbitration :
 let clear := (~~ is_zero (Store.acc 42680%num wires) && is_zero (Store.acc 42784%num wires)) && ~~ is_zero (Store.acc 42807%num wires) in
 Store.acc 41991%num wires = if clear then zeros 64 else
    low 64 (if is_zero (Store.acc 43598%num wires) then Store.acc 43596%num wires else Store.acc 43597%num wires).
Proof.
 cbv beta zeta.
 have In:List.In lo_module_0_stmt_20746 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(member 281 Logic.eq_refl).
 unfold lo_module_0_stmt_20746 in In.
 have [_ Value]:=node_legacy _ _ _ _ _ _ _ (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (field_type view 42681%num 64 Logic.eq_refl) in Value.
 have Selected:Store.acc 42783%num wires = if is_zero (Store.acc 42807%num wires) then low 64 (Store.acc 42681%num wires) else zeros 64.
 { rewrite Value. case:(is_zero (Store.acc 42807%num wires));last reflexivity.
   change (LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc 42681%num wires))=low 64 (Store.acc 42681%num wires)).
   by rewrite zext0 fit_uint_low. }
 rewrite (mux 283 64 41991%num 42680%num 42682%num 42681%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         (mux 282 64 42682%num 42784%num 42681%num 42783%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
         Selected
         (mux 280 64 42681%num 43598%num 43597%num 43596%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 case:(is_zero (Store.acc 42680%num wires));case:(is_zero (Store.acc 42784%num wires));case:(is_zero (Store.acc 42807%num wires));
 cbn [negb andb];repeat rewrite (low_low _ (leqnn 64));reflexivity.
Qed.
End Actual.
Print Assumptions mepc_mcause_arbitration.
Print Assumptions mtval_arbitration.
End IMCExceptionTrapUpdate.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView LoExecuteLastEdge.

Module IMCExceptionExternalIRQ.
Definition clear (s: Store.t) : Prop :=
 Store.acc 43594%num s=[::false] /\ Store.acc 44340%num s=[::false] /\ Store.acc 44346%num s=[::false].

Lemma in_bounds (A:Type) (fallback:A) xs i :
 i < size xs -> List.In (nth fallback xs i) xs.
Proof.
 elim: xs i => [|head tail IH] [|i] //= Bound; first by left.
 right. apply IH. exact Bound.
Qed.
Definition positions : seq nat := [::18917;18911;18905].
Definition nodes : seq (fstmt VarOrder.T) :=
 [::lo_module_0_stmt_18917;lo_module_0_stmt_18911;lo_module_0_stmt_18905].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in In. apply List.in_map_iff in In as [i [E M]]. subst st.
   apply in_bounds. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds M).
 - destruct st;try discriminate;reflexivity.
Qed.
Lemma ties :
 List.In lo_module_0_stmt_18917 (LoCircuit.LoCircuit.pending lo_module_0_stmts) /\
 List.In lo_module_0_stmt_18911 (LoCircuit.LoCircuit.pending lo_module_0_stmts) /\
 List.In lo_module_0_stmt_18905 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 split;[|split];apply pending;cbn[nodes List.In];tauto.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma literal_zero sink :
 List.In (@Snode VarOrder.T sink (@Econst VarOrder.T (Fuint 1) [::false]))
   (LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 Store.acc sink (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Member.
 have [_ [word [Value Sink]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 change(Some [::false]=Some word) in Value. injection Value as Same. subst word. exact Sink.
Qed.
Theorem actual : clear (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)).
Proof.
 have [A [B C]]:=ties.
 split;first exact(literal_zero _ A). split;[exact(literal_zero _ B)|exact(literal_zero _ C)].
Qed.
End Actual.

(* A reached prefix in DUTFrontendPipelineExecution has length id+1.
   This general form does not require any constraints on initial, samples
   or the starting cycle, and makes no assertion about an empty prefix. *)
Theorem after_nonempty choices start sample rest initial final state :
 LoFormalCircuit.LoFormalCircuit.execute_samples choices start [::lo_module_0] 0%num (sample::rest) initial=Some final ->
 LoCircuit.LoCircuit.state_at [::] final=Some state ->
 clear (LoCircuit.LoCircuit.current_values state).
Proof.
 move=>Run Root.
 have [phase [previous [input Eval]]]:=LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation
   choices [::lo_module_0] 0%num rest start sample initial final Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Eval.
 rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root.
 injection Root as Same. subst state. exact(actual view).
Qed.
Print Assumptions actual.
Print Assumptions after_nonempty.
End IMCExceptionExternalIRQ.
