From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings.
Module DUTLoadUnsignedFormats.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)store sink expr.
Proof. move=>Member. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member)). Qed.
Theorem unsigned8:Store.acc 45337%num store=zext 56(low 8(Store.acc 45346%num store)).
Proof.
 have NI:=equation 45348%num (@Eprim_unop VarOrder.T(Uextr 7 0)(@Eref VarOrder.T 45346%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 45348%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8)in IT.
 change(Store.acc 45348%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0(Store.acc 45346%num store)))in IV.
 have Extract word:extract 7 0 word=low 8 word.
 { symmetry. exact(@low_as_extract 8 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have N:=equation 45337%num (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 56)(zeros 56))(@Eref VarOrder.T 45348%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite IT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref size_zeros subnn zext0 in Value.
 change(Store.acc 45337%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 56(Store.acc 45348%num store)))in Value.
 rewrite Value IV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
Theorem unsigned16:Store.acc 45335%num store=zext 48(low 16(Store.acc 45346%num store)).
Proof.
 have NI:=equation 45347%num (@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 45346%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 45347%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16)in IT.
 change(Store.acc 45347%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 16)(extract 15 0(Store.acc 45346%num store)))in IV.
 have Extract word:extract 15 0 word=low 16 word.
 { symmetry. exact(@low_as_extract 16 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have N:=equation 45335%num (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 48)(zeros 48))(@Eref VarOrder.T 45347%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite IT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref size_zeros subnn zext0 in Value.
 change(Store.acc 45335%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 48(Store.acc 45347%num store)))in Value.
 rewrite Value IV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
Theorem unsigned32:Store.acc 45333%num store=zext 32(low 32(Store.acc 45346%num store)).
Proof.
 have NI:=equation 45345%num (@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 45346%num))ltac:(member).
 have[IT IV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 45345%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32)in IT.
 change(Store.acc 45345%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(extract 31 0(Store.acc 45346%num store)))in IV.
 have Extract word:extract 31 0 word=low 32 word.
 { symmetry. exact(@low_as_extract 32 word erefl). }
 rewrite Extract NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_low in IV;last reflexivity.
 have N:=equation 45333%num (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 32)(zeros 32))(@Eref VarOrder.T 45345%num))ltac:(member).
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite IT NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref size_zeros subnn zext0 in Value.
 change(Store.acc 45333%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(zext 32(Store.acc 45345%num store)))in Value.
 rewrite Value IV. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_zext size_low.
Qed.
End Actual.
Print Assumptions unsigned8.
Print Assumptions unsigned16.
Print Assumptions unsigned32.
End DUTLoadUnsignedFormats.
