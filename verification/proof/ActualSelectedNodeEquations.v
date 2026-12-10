From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView.
Module ActualSelectedNodeEquations.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Definition is_node (st:C.stmt) := match st with Snode _ _=>true | _=>false end.
Definition equation choices phase path te store (st:C.stmt) := match st with
 | Snode sink body=>LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body
 | _=>False end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma one {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) st :
 is_node st=true -> List.In st (C.pending lo_module_0_stmts) ->
 equation choices phase [::] (V.view_types view) (C.current_values (V.view_state view)) st.
Proof.
 destruct st as [|wire typ|reg|mem|inst|sink body|sink body|sink|condition yes no|clk en ret];
 cbn [is_node equation]; try discriminate.
 move=> _ Member. exact (V.view_nodes view sink body Member).
Qed.
Theorem selected {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) statements :
 all is_node statements=true ->
 (forall st, List.In st statements -> List.In st (C.pending lo_module_0_stmts)) ->
 List.Forall (equation choices phase [::] (V.view_types view) (C.current_values (V.view_state view))) statements.
Proof.
 move=> Nodes Members. apply List.Forall_forall. move=> st Member.
 apply (one view st); last exact (Members st Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Nodes Member).
Qed.
Print Assumptions selected.
End ActualSelectedNodeEquations.
