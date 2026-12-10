From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates LoExpressionFacts.
From NutProof Require DUTMemoryArbiterHandshakeBindings UIntComparisonZero DecoderMaskProjection.
Module DUTMemoryArbiterHandshake.
Lemma singleton_lsb b : lsb [::b]=b.
Proof. exact(lsb_joinlsb b [::]). Qed.
Lemma low_one word : low 1 word=[::lsb word].
Proof. destruct word as[|bit rest];first reflexivity. by rewrite low_cons low0. Qed.
Lemma fit_one word : LoCircuit.LoCircuit.fit(Fuint 1)word=[::lsb word].
Proof. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_one. Qed.
Lemma band_one a b : LoCircuit.LoCircuit.fit(Fuint 1)(andB a b)=[::lsb a && lsb b].
Proof. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB !low_one. Qed.
Lemma band_value choices phase te store sink left right :
 TE.vtyp left te=Fuint 1 -> TE.vtyp right te=Fuint 1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]te store sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 TE.vtyp sink te=Fuint 1 /\ Store.acc sink store=[::lsb(Store.acc left store) && lsb(Store.acc right store)].
Proof.
 move=> Left Right Node. have Typ:=proj1 Node. cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite Left Right in Typ.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::]te store _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 rewrite band_one in Value. split;assumption.
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_pending;cbn[DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type_7226:TE.vtyp 7226%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_7226.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_7226. Qed.
Lemma type_213:TE.vtyp 213%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_213.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_213. Qed.
Lemma type_214:TE.vtyp 214%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_214.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_214. Qed.
Lemma type_58:TE.vtyp 58%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_58.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_58. Qed.
Lemma type_57:TE.vtyp 57%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_57.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_57. Qed.
Lemma type_7198:TE.vtyp 7198%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_7198.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_7198. Qed.
Lemma type_7268:TE.vtyp 7268%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct. exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.initial_7268.
 - exact DUTMemoryArbiterHandshakeBindings.DUTMemoryArbiterHandshakeBindings.frame_7268. Qed.
Theorem actual_handshake : Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 7257%num(ActualRegisterLane.ActualRegisterLane.lane_store view) /\ (Store.acc 3517%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] -> Store.acc 7245%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]).
Proof.
 have N7273:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7273%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7226%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))ltac:(member).
 have T7273:=proj1 N7273. change(TE.vtyp 7273%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T7273.
 have [_ A7273]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7273 Logic.eq_refl.
 rewrite value_binary in A7273. cbn[LoFirrtl.type_of_fexpr]in A7273. rewrite type_7226 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7273. rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 in A7273.
 change(Store.acc 7273%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::UIntComparisonZero.UIntComparisonZero.equal_unsigned (Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]])in A7273.
 have N7274:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7274%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 7226%num)(@Econst VarOrder.T(Fuint 2)[::false;false]))ltac:(member).
 have T7274:=proj1 N7274. change(TE.vtyp 7274%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T7274.
 have [_ A7274]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7274 Logic.eq_refl.
 rewrite value_binary in A7274. cbn[LoFirrtl.type_of_fexpr]in A7274. rewrite type_7226 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7274. rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 in A7274.
 change(Store.acc 7274%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::UIntComparisonZero.UIntComparisonZero.equal_unsigned (Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]])in A7274.
 have N7245:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7245%num (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint 2)[::false;false])(@Eref VarOrder.T 7226%num))ltac:(member).
 have T7245:=proj1 N7245. change(TE.vtyp 7245%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T7245.
 have [_ A7245]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N7245 Logic.eq_refl.
 rewrite value_binary in A7245. cbn[LoFirrtl.type_of_fexpr]in A7245. rewrite type_7226 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A7245. rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison ?zext0 in A7245.
 change(Store.acc 7245%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false;false](Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in A7245.
 have Sym:UIntComparisonZero.UIntComparisonZero.equal_unsigned [::false;false](Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false] by rewrite /UIntComparisonZero.UIntComparisonZero.equal_unsigned (maxnC 2 (size(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) eq_sym.
 rewrite Sym in A7245.
 have N7197:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7197%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 214%num)(@Eref VarOrder.T 7273%num))ltac:(member).
 have [T7197 A7197]:=band_value choices phase _ _ 7197%num 214%num 7273%num type_214 T7273 N7197.
 have N7233:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7233%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 7268%num)(@Eref VarOrder.T 7274%num))ltac:(member).
 have [T7233 A7233]:=band_value choices phase _ _ 7233%num 7268%num 7274%num type_7268 T7274 N7233.
 have N7257:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 7257%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 7198%num)(@Eref VarOrder.T 7268%num))ltac:(member).
 have [T7257 A7257]:=band_value choices phase _ _ 7257%num 7198%num 7268%num type_7198 type_7268 N7257.
 have N3517:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3517%num (@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 213%num)(@Eref VarOrder.T 58%num))ltac:(member).
 have [T3517 A3517]:=band_value choices phase _ _ 3517%num 213%num 58%num type_213 type_58 N3517.
 have A214:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 214%num 213%num 1 ltac:(member) type_214.
 have A7198:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7198%num 7197%num 1 ltac:(member) type_7198.
 have A57:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 57%num 7233%num 1 ltac:(member) type_57.
 have A58:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 58%num 57%num 1 ltac:(member) type_58.
 rewrite A7273 A214 fit_one in A7197.
 rewrite A7274 in A7233.
 rewrite A7198 A7197 fit_one in A7257.
 rewrite A58 A57 A7233 !fit_one in A3517.
 rewrite !singleton_lsb in A3517,A7257,A7197.
 split.
 - rewrite A3517 A7257.
   change([::lsb(Store.acc 213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && (lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false])]=[::(lsb(Store.acc 213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]) && lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view))]).
   by destruct(lsb(Store.acc 213%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]).
 - rewrite A3517 A7245.
   change([::lsb(Store.acc 213%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && (lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false])]=[::true] ->[::UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]]=[::true]).
   by destruct(lsb(Store.acc 213%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(lsb(Store.acc 7268%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(UIntComparisonZero.UIntComparisonZero.equal_unsigned(Store.acc 7226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]);intro Equal;try discriminate.
Qed.
End Actual.
Print Assumptions actual_handshake.
End DUTMemoryArbiterHandshake.
