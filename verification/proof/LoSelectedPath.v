From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone LoUIntMuxNode WBUALUWireFacts OriginalX0Assertion.
Inductive selected_edge :=
| RefNode : VarOrder.T -> VarOrder.T -> selected_edge
| RefConnection : VarOrder.T -> VarOrder.T -> selected_edge
| MuxNode : VarOrder.T -> fexpr VarOrder.T -> VarOrder.T -> VarOrder.T -> bool -> selected_edge.
Definition edge_sink e := match e with RefNode sink _ | RefConnection sink _ | MuxNode sink _ _ _ _ => sink end.
Definition edge_source e := match e with
| RefNode _ source | RefConnection _ source => source
| MuxNode _ _ lhs rhs selected => if selected then lhs else rhs end.
Definition edge_statement e : DAC.stmt := match e with
| RefNode sink source => Snode sink (Eref source)
| RefConnection sink source => Sfcnct sink (Eref source)
| MuxNode sink cond lhs rhs _ => Snode sink (Emux cond (Eref lhs) (Eref rhs)) end.
Definition edge_ready choices phase path te store e : Prop := match e with
| RefNode sink source =>
 TE.vtyp source te = Fuint 64 /\ firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (Eref source)
| RefConnection sink source =>
 TE.vtyp sink te = Fuint 64 /\ OX_X.final_connection_equation choices phase path te store sink (Eref source)
| MuxNode sink cond lhs rhs selected =>
 TE.vtyp lhs te = Fuint 64 /\ TE.vtyp rhs te = Fuint 64 /\
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (Emux cond (Eref lhs) (Eref rhs)) /\
 firrtl.LoFormalExpr.LoFormalExpr.formal_value_at choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) [::0%nat] cond store te = Some [::selected]
end.
Lemma selected_edge_value choices phase path te store e :
 edge_ready choices phase path te store e ->
 Store.acc (edge_sink e) store = DAC.fit (Fuint 64) (Store.acc (edge_source e) store).
Proof.
 case: e => [sink source|sink source|sink cond lhs rhs selected].
 - move=> [Typ Equation]. exact (wbu_uint64_node_ref choices phase path te store sink source Equation Typ).
 - move=> [Typ Equation]. exact (wbu_uint64_connection choices phase path te store sink source Equation Typ).
 - move=> [Left [Right [Equation Condition]]].
   have Value := uint64_mux_node_value choices phase path te store sink cond lhs rhs [::selected] Equation Condition Left Right.
   destruct selected; exact Value.
Qed.
Fixpoint path_connected (start finish : VarOrder.T) (edges : seq selected_edge) : Prop :=
 match edges with
 | [::] => start = finish
 | edge :: rest => start = edge_sink edge /\ path_connected (edge_source edge) finish rest
 end.
Lemma selected_path_fitted choices phase path te store edges :
 List.Forall (edge_ready choices phase path te store) edges ->
 forall start finish, path_connected start finish edges ->
 DAC.fit (Fuint 64) (Store.acc start store) = DAC.fit (Fuint 64) (Store.acc finish store).
Proof.
 move=> Ready. induction Ready as [|edge rest Head Tail IH].
 - move=> start finish Equal. change (start = finish) in Equal. by subst start.
 - move=> start finish [Equal Connected]. subst start.
   rewrite (selected_edge_value _ _ _ _ _ _ Head) wbu_fit64_idempotent.
   exact (IH _ _ Connected).
Qed.
Theorem selected_path_value choices phase path te store edge rest finish :
 List.Forall (edge_ready choices phase path te store) (edge :: rest) ->
 path_connected (edge_sink edge) finish (edge :: rest) ->
 Store.acc (edge_sink edge) store = DAC.fit (Fuint 64) (Store.acc finish store).
Proof.
 move=> Ready [_ Connected].
 have Head := List.Forall_inv Ready. have Tail := List.Forall_inv_tail Ready.
 rewrite (selected_edge_value _ _ _ _ _ _ Head).
 exact (selected_path_fitted _ _ _ _ _ _ Tail _ _ Connected).
Qed.
Print Assumptions selected_path_value.
