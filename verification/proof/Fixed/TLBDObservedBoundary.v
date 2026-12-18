From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxGeneral.
From NutTLBProtocol Require Import ProtocolDRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolDRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

From NutFixed Require Import TLBDIndividualProof TLBDMinimalCapture TLBRegisterWidths.
Module TLBDObservedBoundary.
Lemma compare_same a b width : size a=width -> size b=width ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint width) (Fuint width) a b)=[::true] -> a=b.
Proof.
 move=> A B. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite A B maxnn subnn !zext0.
 change ([:: a==b]=[::true] -> a=b).
 by move=> [= /eqP E].
Qed.
Lemma compare_address a b : size a = 64 -> size b = 32 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 64) (Fuint 32) a b)=[::true] -> a=zext 32 b.
Proof.
 move=> A B. cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite A B !zext0.
 change ([:: a==zext 32 b]=[::true] -> a=zext 32 b).
 by move=> [= /eqP E].
Qed.
Theorem necessary field {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states):
 IndividualDObservation.safe field (lane_store view) ->
 IndividualDEdge.recorded field (C.next_registers (view_state source)).
Proof.
 move=> Safe. have Root:=view_root source.
 have H4227 := lane_current_carry view (4227%num) 1 (3624%num)
 r4227_decl_prefix r4227_decl_suffix (view_state source) Root r4227_decl_split r4227_decl_after r4227_pending_frame.
 have H4274 := lane_current_carry view (4274%num) 64 (3624%num)
 r4274_decl_prefix r4274_decl_suffix (view_state source) Root r4274_decl_split r4274_decl_after r4274_pending_frame.
 have H4276 := lane_current_carry view (4276%num) 64 (3624%num)
 r4276_decl_prefix r4276_decl_suffix (view_state source) Root r4276_decl_split r4276_decl_after r4276_pending_frame.
 have H4277 := lane_current_carry view (4277%num) 32 (3624%num)
 r4277_decl_prefix r4277_decl_suffix (view_state source) Root r4277_decl_split r4277_decl_after r4277_pending_frame.
 have H4279 := lane_current_carry view (4279%num) 64 (3624%num)
 r4279_decl_prefix r4279_decl_suffix (view_state source) Root r4279_decl_split r4279_decl_after r4279_pending_frame.
 have H4281 := lane_current_carry view (4281%num) 1 (3624%num)
 r4281_decl_prefix r4281_decl_suffix (view_state source) Root r4281_decl_split r4281_decl_after r4281_pending_frame.
 have [W4227 [W4274 [W4276 [W4277 [W4279 W4281]]]]]:=TLBRegisterWidths.TLBRegisterWidths.d_next source.
 rewrite -H4227 in W4227.
 rewrite -H4274 in W4274.
 rewrite -H4276 in W4276.
 rewrite -H4277 in W4277.
 rewrite -H4279 in W4279.
 rewrite -H4281 in W4281.
 unfold IndividualDEdge.recorded. rewrite -H4227 -H4274 -H4276 -H4277 -H4279 -H4281.
 unfold IndividualDObservation.safe in Safe.
 case:Safe=>[Off|Pred];first by left.
 right.
 have T4274 : TE.vtyp (4274%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4276 : TE.vtyp (4276%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4277 : TE.vtyp (4277%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4279 : TE.vtyp (4279%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T4281 : TE.vtyp (4281%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 destruct field.
 - have N4225 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices p1 [::] (view_types view) (lane_store view) (4225%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4276%num)) (@Eref VarOrder.T (4274%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4225] := node_legacy choices p1 [::] (view_types view) (lane_store view) _ _ N4225 Logic.eq_refl.
 rewrite value_binary in V4225. cbn [LoFirrtl.type_of_fexpr] in V4225.
 rewrite T4276 T4274 !value_ref in V4225.
 rewrite V4225 in Pred.
   exact (compare_same _ _ 64 W4276 W4274 Pred).
 - have N4228 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices p1 [::] (view_types view) (lane_store view) (4228%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4279%num)) (@Eref VarOrder.T (4277%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4228] := node_legacy choices p1 [::] (view_types view) (lane_store view) _ _ N4228 Logic.eq_refl.
 rewrite value_binary in V4228. cbn [LoFirrtl.type_of_fexpr] in V4228.
 rewrite T4279 T4277 !value_ref in V4228.
 rewrite V4228 in Pred.
   exact (conj (compare_address _ _ W4279 W4277 Pred) W4277).
 - have N4230 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices p1 [::] (view_types view) (lane_store view) (4230%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4281%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V4230] := node_legacy choices p1 [::] (view_types view) (lane_store view) _ _ N4230 Logic.eq_refl.
 rewrite value_binary in V4230. cbn [LoFirrtl.type_of_fexpr] in V4230.
 rewrite T4281 !value_ref in V4230.
 rewrite V4230 in Pred.
   exact (compare_same _ [::true] 1 W4281 (Logic.eq_refl 1) Pred).
Qed.
Theorem observed_iff field {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states):
 IndividualDObservation.safe field (lane_store view) <->
 IndividualDEdge.response_ok field (lane_store source).
Proof.
 split.
 - move=> Safe. exact (proj1 (TLBDMinimalCapture.TLBDMinimalCapture.capture_iff field source)
     (necessary field source view Safe)).
 - move=> Protocol.
   exact (IndividualDObservation.current_safe field view (view_state source)
     (view_root source) (IndividualDEdge.next_recorded field source Protocol)).
Qed.
End TLBDObservedBoundary.
Print Assumptions TLBDObservedBoundary.necessary.
Print Assumptions TLBDObservedBoundary.observed_iff.
