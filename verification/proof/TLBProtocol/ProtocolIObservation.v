From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane.
From NutTLBProtocol Require Import ProtocolBindings ProtocolTypes ProtocolConnections ProtocolIRead ProtocolIRegs.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane ProtocolIRegs.ProtocolIRegs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
From NutTLBProtocol Require Import ProtocolIEdge.
Import ProtocolIEdge.ProtocolIEdge.
Module ProtocolIObservation.
Definition safe s :=
 Store.acc (5929%num) s = [::false] \/
 (Store.acc (5927%num) s = [::true] /\ Store.acc (5930%num) s = [::true] /\ Store.acc (5932%num) s = [::true]).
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
 have H5929 := lane_current_carry view (5929%num) 1 (5767%num)
 r5929_decl_prefix r5929_decl_suffix old Root r5929_decl_split r5929_decl_after r5929_pending_frame.
 have H5976 := lane_current_carry view (5976%num) 64 (5767%num)
 r5976_decl_prefix r5976_decl_suffix old Root r5976_decl_split r5976_decl_after r5976_pending_frame.
 have H5978 := lane_current_carry view (5978%num) 64 (5767%num)
 r5978_decl_prefix r5978_decl_suffix old Root r5978_decl_split r5978_decl_after r5978_pending_frame.
 have H5979 := lane_current_carry view (5979%num) 32 (5767%num)
 r5979_decl_prefix r5979_decl_suffix old Root r5979_decl_split r5979_decl_after r5979_pending_frame.
 have H5981 := lane_current_carry view (5981%num) 64 (5767%num)
 r5981_decl_prefix r5981_decl_suffix old Root r5981_decl_split r5981_decl_after r5981_pending_frame.
 have H5983 := lane_current_carry view (5983%num) 1 (5767%num)
 r5983_decl_prefix r5983_decl_suffix old Root r5983_decl_split r5983_decl_after r5983_pending_frame.
 unfold recorded in Previous. rewrite -H5929 -H5976 -H5978 -H5979 -H5981 -H5983 in Previous.
 destruct Previous as [No|[Data [Address [Width Valid]]]]; first by left.
 right.
 have T5976 : TE.vtyp (5976%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5978 : TE.vtyp (5978%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5979 : TE.vtyp (5979%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5981 : TE.vtyp (5981%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5983 : TE.vtyp (5983%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.ProtocolTypes.actual_type view); unfold ProtocolTypes.ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have N5927 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5927%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5978%num)) (@Eref VarOrder.T (5976%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5927] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N5927 Logic.eq_refl.
 rewrite value_binary in V5927. cbn [LoFirrtl.type_of_fexpr] in V5927.
 rewrite T5978 T5976 !value_ref Data unsigned_equality_reflexive in V5927.
 have N5930 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5930%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5981%num)) (@Eref VarOrder.T (5979%num))).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5930] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N5930 Logic.eq_refl.
 rewrite value_binary in V5930. cbn [LoFirrtl.type_of_fexpr] in V5930.
 rewrite T5981 T5979 !value_ref Address (address_compare _ Width) in V5930.
 have N5932 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (view_types view) (lane_store view) (5932%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5983%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
 { apply (view_nodes view). apply ProtocolBindings.ProtocolBindings.node_pending.
   unfold ProtocolBindings.ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5932] := node_legacy choices phase [::] (view_types view) (lane_store view) _ _ N5932 Logic.eq_refl.
 rewrite value_binary in V5932. cbn [LoFirrtl.type_of_fexpr] in V5932.
 rewrite T5983 !value_ref Valid in V5932.
 split; [exact V5927|]. split; [exact V5930|exact V5932].
Qed.
End ProtocolIObservation.
