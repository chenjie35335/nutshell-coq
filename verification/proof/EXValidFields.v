From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane EXValidBindings
 LoRFRegisterFacts X0ConnectionEquations OriginalX0Assertion ALUWritebackPipelineContracts.
Module EXValidFields.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma control_type {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) EXValidBindings.EXValidBindings.control_frontier -> TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 move=> Member.
 have Initial := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ EXValidBindings.EXValidBindings.control_initial_types Member.
 have Full := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ EXValidBindings.EXValidBindings.control_node_frame Member.
 cbn [fst snd] in Initial,Full. move/eqP: Initial => Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier (Fuint width) Initial Full).
Qed.
Ltac control_member := cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto.
Ltac control_type := apply control_type; cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto.
Lemma control_reference {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) EXValidBindings.EXValidBindings.control_equation_statements ->
 List.In (sink,Fuint width) EXValidBindings.EXValidBindings.control_frontier ->
 Store.acc sink (ActualRegisterLane.ActualRegisterLane.lane_store view) = LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Frontier.
 apply (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width); [exact (EXValidBindings.EXValidBindings.control_equation_pending _ Member)|].
 exact (control_type view _ _ Frontier).
Qed.
End EXValidFields.
