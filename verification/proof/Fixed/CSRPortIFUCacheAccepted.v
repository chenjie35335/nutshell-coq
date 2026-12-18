From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot NonzeroBand CSRPortIFUCacheAcceptTypes.
Module CSRPortIFUCacheAccepted.
Export SharedCircuitAliases.ExportCircuit.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T := CSRPortIFUCacheAcceptTypes.CSRPortIFUCacheAcceptTypes.
Import ActualFlatEdgeView ActualRegisterLane.
Inductive gate := Accept | Request | Fire.
Definition id g : VarOrder.T := match g with Accept=>5669%num|Request=>5672%num|Fire=>5637%num end.
Definition lhs g : VarOrder.T := match g with Accept=>5672%num|_=>187%num end.
Definition rhs g : VarOrder.T := match g with Accept=>5671%num|_=>156%num end.
Definition body g := @Eprim_binop VarOrder.T Band (@Eref VarOrder.T (lhs g)) (@Eref VarOrder.T (rhs g)).
Lemma selected g : List.In (@Snode VarOrder.T (id g) (body g)) T.nodes.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Lemma left_type g : List.In (lhs g,Fuint 1) T.targets.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Lemma right_type g : List.In (rhs g,Fuint 1) T.targets.
Proof. destruct g; vm_compute; repeat (first [left;reflexivity|right]). Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Lemma equation {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) g :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]
 (view_types view) (lane_store view) (id g) (body g).
Proof. exact (view_nodes view _ _ (snode_is_pending _ _ _ (T.member _ (selected g)))). Qed.
Lemma inputs {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) g :
 is_zero (Store.acc (id g) (lane_store view)) = false ->
 is_zero (Store.acc (lhs g) (lane_store view)) = false /\
 is_zero (Store.acc (rhs g) (lane_store view)) = false.
Proof.
 move=> Live. have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 exact (NonzeroBand.NonzeroBand.operands choices phase [::] (view_types view) (lane_store view)
 (id g) (lhs g) (rhs g) 1 1 (T.typed Snap _ _ (left_type g))
 (T.typed Snap _ _ (right_type g)) (equation view g) Live).
Qed.
Theorem handshake {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 5669%num (lane_store view) = [::true] ->
 is_zero (Store.acc 187%num (lane_store view)) = false /\
 is_zero (Store.acc 156%num (lane_store view)) = false /\
 is_zero (Store.acc 5637%num (lane_store view)) = false.
Proof.
 move=> Accepted.
 have Live : is_zero (Store.acc (id Accept) (lane_store view)) = false by rewrite /id Accepted.
 have [Pulse _] := inputs view Accept Live.
 have [Ready Valid] := inputs view Request Pulse.
 have [_ A] := P.node_legacy choices phase [::] (view_types view) (lane_store view)
 (id Fire) (body Fire) (equation view Fire) Logic.eq_refl.
 have [_ B] := P.node_legacy choices phase [::] (view_types view) (lane_store view)
 (id Request) (body Request) (equation view Request) Logic.eq_refl.
 have Same := Logic.eq_trans A (Logic.eq_sym B).
 have Fired := Logic.eq_trans (f_equal is_zero Same) Pulse.
 exact (conj Ready (conj Valid Fired)).
Qed.
Print Assumptions handshake.
End CSRPortIFUCacheAccepted.
