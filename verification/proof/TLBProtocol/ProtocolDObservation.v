From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolDRead ProtocolDRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolDRegs.ProtocolDRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
From NutTLBProtocol Require Import ProtocolDEdge.
Import ProtocolDEdge.ProtocolDEdge.
Module ProtocolDObservation.
Definition safe s :=
 Store.acc (4227%num) s = [::false] \/
 (Store.acc (4225%num) s = [::true] /\ Store.acc (4228%num) s = [::true] /\ Store.acc (4230%num) s = [::true]).
Lemma address_compare x : size x = 32 ->
 LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 64) (Fuint 32) (zext 32 x) x = [::true].
Proof.
 intro W. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite size_zext W. change ([:: (zext 0 (zext 32 x) == zext 32 x)] = [::true]).
 by rewrite zext0 eqxx.
Qed.
Theorem current_safe {choices phase previous inputs states}
 (view : edge_view choices phase previous inputs states) old :
 C.state_at [::] previous = Some old ->
 recorded (C.next_registers old) -> safe (lane_store view).
Proof.
 move=> Root Previous.
 have H4227 := lane_current_carry view (4227%num) 1 (3624%num)
 r4227_decl_prefix r4227_decl_suffix old Root r4227_decl_split r4227_decl_after r4227_pending_frame.
 have H4274 := lane_current_carry view (4274%num) 64 (3624%num)
 r4274_decl_prefix r4274_decl_suffix old Root r4274_decl_split r4274_decl_after r4274_pending_frame.
 have H4276 := lane_current_carry view (4276%num) 64 (3624%num)
 r4276_decl_prefix r4276_decl_suffix old Root r4276_decl_split r4276_decl_after r4276_pending_frame.
 have H4277 := lane_current_carry view (4277%num) 32 (3624%num)
 r4277_decl_prefix r4277_decl_suffix old Root r4277_decl_split r4277_decl_after r4277_pending_frame.
 have H4279 := lane_current_carry view (4279%num) 64 (3624%num)
 r4279_decl_prefix r4279_decl_suffix old Root r4279_decl_split r4279_decl_after r4279_pending_frame.
 have H4281 := lane_current_carry view (4281%num) 1 (3624%num)
 r4281_decl_prefix r4281_decl_suffix old Root r4281_decl_split r4281_decl_after r4281_pending_frame.
 unfold recorded in Previous. rewrite -H4227 -H4274 -H4276 -H4277 -H4279 -H4281 in Previous.
 destruct Previous as [No|[Data [Address [Width Valid]]]]; first by left.
 right.
 have T4274 : TE.vtyp (4274%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4276 : TE.vtyp (4276%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4277 : TE.vtyp (4277%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4279 : TE.vtyp (4279%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4281 : TE.vtyp (4281%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have N4225 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4225%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4276%num)) (@Eref VarOrder.T (4274%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4225] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N4225 Logic.eq_refl.
 rewrite value_binary in V4225. cbn [LoFirrtl.type_of_fexpr] in V4225.
 rewrite T4276 T4274 !value_ref Data unsigned_equality_reflexive in V4225.
 have N4228 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4228%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4279%num)) (@Eref VarOrder.T (4277%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4228] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N4228 Logic.eq_refl.
 rewrite value_binary in V4228. cbn [LoFirrtl.type_of_fexpr] in V4228.
 rewrite T4279 T4277 !value_ref Address (address_compare _ Width) in V4228.
 have N4230 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (4230%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4281%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4230] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N4230 Logic.eq_refl.
 rewrite value_binary in V4230. cbn [LoFirrtl.type_of_fexpr] in V4230.
 rewrite T4281 !value_ref Valid in V4230.
 split; [exact V4225|]. split; [exact V4228|exact V4230].
Qed.
End ProtocolDObservation.
