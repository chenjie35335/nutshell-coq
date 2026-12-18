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
From NutFixed Require Import TLBExecution TLBRegisters TLBBindings TLBCanonical TLBReadMuxIGeneral.
From NutTLBProtocol Require Import ProtocolIRead.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane ProtocolIRegs.
Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.

From NutFixed Require Import TLBIIndividualProof TLBIMinimalCapture TLBRegisterWidths.
Module TLBIObservedBoundary.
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
 IndividualIObservation.safe field (lane_store view) ->
 IndividualIEdge.recorded field (C.next_registers (view_state source)).
Proof.
 move=> Safe. have Root:=view_root source.
 have H5929 := lane_current_carry view (5929%num) 1 (5767%num)
 r5929_decl_prefix r5929_decl_suffix (view_state source) Root r5929_decl_split r5929_decl_after r5929_pending_frame.
 have H5976 := lane_current_carry view (5976%num) 64 (5767%num)
 r5976_decl_prefix r5976_decl_suffix (view_state source) Root r5976_decl_split r5976_decl_after r5976_pending_frame.
 have H5978 := lane_current_carry view (5978%num) 64 (5767%num)
 r5978_decl_prefix r5978_decl_suffix (view_state source) Root r5978_decl_split r5978_decl_after r5978_pending_frame.
 have H5979 := lane_current_carry view (5979%num) 32 (5767%num)
 r5979_decl_prefix r5979_decl_suffix (view_state source) Root r5979_decl_split r5979_decl_after r5979_pending_frame.
 have H5981 := lane_current_carry view (5981%num) 64 (5767%num)
 r5981_decl_prefix r5981_decl_suffix (view_state source) Root r5981_decl_split r5981_decl_after r5981_pending_frame.
 have H5983 := lane_current_carry view (5983%num) 1 (5767%num)
 r5983_decl_prefix r5983_decl_suffix (view_state source) Root r5983_decl_split r5983_decl_after r5983_pending_frame.
 have [W5929 [W5976 [W5978 [W5979 [W5981 W5983]]]]]:=TLBRegisterWidths.TLBRegisterWidths.i_next source.
 rewrite -H5929 in W5929.
 rewrite -H5976 in W5976.
 rewrite -H5978 in W5978.
 rewrite -H5979 in W5979.
 rewrite -H5981 in W5981.
 rewrite -H5983 in W5983.
 unfold IndividualIEdge.recorded. rewrite -H5929 -H5976 -H5978 -H5979 -H5981 -H5983.
 unfold IndividualIObservation.safe in Safe.
 case:Safe=>[Off|Pred];first by left.
 right.
 have T5976 : TE.vtyp (5976%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5978 : TE.vtyp (5978%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5979 : TE.vtyp (5979%num) (view_types view) = Fuint 32.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5981 : TE.vtyp (5981%num) (view_types view) = Fuint 64.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 have T5983 : TE.vtyp (5983%num) (view_types view) = Fuint 1.
 { apply (ProtocolTypes.actual_type view); unfold ProtocolTypes.fields; repeat (first [left; reflexivity|right]). }
 destruct field.
 - have N5927 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices p1 [::] (view_types view) (lane_store view) (5927%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5978%num)) (@Eref VarOrder.T (5976%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5927] := node_legacy choices p1 [::] (view_types view) (lane_store view) _ _ N5927 Logic.eq_refl.
 rewrite value_binary in V5927. cbn [LoFirrtl.type_of_fexpr] in V5927.
 rewrite T5978 T5976 !value_ref in V5927.
 rewrite V5927 in Pred.
   exact (compare_same _ _ 64 W5978 W5976 Pred).
 - have N5930 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices p1 [::] (view_types view) (lane_store view) (5930%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5981%num)) (@Eref VarOrder.T (5979%num))).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5930] := node_legacy choices p1 [::] (view_types view) (lane_store view) _ _ N5930 Logic.eq_refl.
 rewrite value_binary in V5930. cbn [LoFirrtl.type_of_fexpr] in V5930.
 rewrite T5981 T5979 !value_ref in V5930.
 rewrite V5930 in Pred.
   exact (conj (compare_address _ _ W5981 W5979 Pred) W5979).
 - have N5932 : LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices p1 [::] (view_types view) (lane_store view) (5932%num)
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (5983%num)) (@Econst VarOrder.T (Fuint 1) [:: true])).
 { apply (view_nodes view). apply ProtocolBindings.node_pending.
   unfold ProtocolBindings.statements. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. right. left. reflexivity. }
 have [_ V5932] := node_legacy choices p1 [::] (view_types view) (lane_store view) _ _ N5932 Logic.eq_refl.
 rewrite value_binary in V5932. cbn [LoFirrtl.type_of_fexpr] in V5932.
 rewrite T5983 !value_ref in V5932.
 rewrite V5932 in Pred.
   exact (compare_same _ [::true] 1 W5983 (Logic.eq_refl 1) Pred).
Qed.
Theorem observed_iff field {choices p0 p1 previous i0 middle i1 states}
 (source:edge_view choices p0 previous i0 middle)
 (view:edge_view choices p1 middle i1 states):
 IndividualIObservation.safe field (lane_store view) <->
 IndividualIEdge.response_ok field (lane_store source).
Proof.
 split.
 - move=> Safe. exact (proj1 (TLBIMinimalCapture.TLBIMinimalCapture.capture_iff field source)
     (necessary field source view Safe)).
 - move=> Protocol.
   exact (IndividualIObservation.current_safe field view (view_state source)
     (view_root source) (IndividualIEdge.next_recorded field source Protocol)).
Qed.
End TLBIObservedBoundary.
Print Assumptions TLBIObservedBoundary.necessary.
Print Assumptions TLBIObservedBoundary.observed_iff.
