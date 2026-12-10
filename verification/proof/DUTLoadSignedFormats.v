From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts LoTypedNodeWidth ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings LoadSignExtensionDirectCone Word32SignExtensionDirectCone Word32SignExtensionFacts.
Module DUTLoadSignedFormats.
Module B:=DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.
Module G:=LoadSignExtensionDirectCone.LoadSignExtensionDirectCone.
Module W:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=unfold B.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Lemma equation sink expr:List.In(@Snode VarOrder.T sink expr)B.statements ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)store sink expr.
Proof. move=>Member. exact(V.view_nodes view _ _ (B.member_pending _ Member)). Qed.
Theorem signed8:Store.acc 45343%num store=sext 56(low 8(Store.acc 45346%num store)).
Proof.
 have NI:=equation 45357%num (@Eprim_unop VarOrder.T(Uextr 7 0)(@Eref VarOrder.T 45346%num))ltac:(member).
 have[IT IV]:=P.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 45357%num(V.view_types view)=Fuint 8)in IT.
 have Width:=typed_node_value_width choices phase[::](V.view_types view)store 45357%num _ 8 NI IT.
 have N1:=equation 45360%num (@Eprim_unop VarOrder.T(Uextr 7 7)(@Eref VarOrder.T 45357%num))ltac:(member).
 have N2:=equation 45359%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 45360%num))ltac:(member).
 have N3:=equation 45358%num (@Emux VarOrder.T(@Eref VarOrder.T 45359%num)(@Econst VarOrder.T(Fuint 56)(ones 56))(@Econst VarOrder.T(Fuint 56)(zeros 56)))ltac:(member).
 have N4:=equation 45343%num (@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 45358%num)(@Eref VarOrder.T 45357%num))ltac:(member).
 have[_ Value]:=G.value choices phase[::](V.view_types view)store 45357%num 45360%num 45359%num 45358%num 45343%num 7 56 IT Width N1 N2 N3 N4.
 change(Store.acc 45357%num store=C.fit(Fuint 8)(extract 7 0(Store.acc 45346%num store)))in IV.
 have Extract word:extract 7 0 word=low 8 word.
 { symmetry. exact(@low_as_extract 8 word erefl). }
 rewrite Extract P.fit_uint_low low_low in IV;last reflexivity.
 by rewrite Value IV.
Qed.
Theorem signed16:Store.acc 45341%num store=sext 48(low 16(Store.acc 45346%num store)).
Proof.
 have NI:=equation 45353%num (@Eprim_unop VarOrder.T(Uextr 15 0)(@Eref VarOrder.T 45346%num))ltac:(member).
 have[IT IV]:=P.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 45353%num(V.view_types view)=Fuint 16)in IT.
 have Width:=typed_node_value_width choices phase[::](V.view_types view)store 45353%num _ 16 NI IT.
 have N1:=equation 45356%num (@Eprim_unop VarOrder.T(Uextr 15 15)(@Eref VarOrder.T 45353%num))ltac:(member).
 have N2:=equation 45355%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 45356%num))ltac:(member).
 have N3:=equation 45354%num (@Emux VarOrder.T(@Eref VarOrder.T 45355%num)(@Econst VarOrder.T(Fuint 48)(ones 48))(@Econst VarOrder.T(Fuint 48)(zeros 48)))ltac:(member).
 have N4:=equation 45341%num (@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 45354%num)(@Eref VarOrder.T 45353%num))ltac:(member).
 have[_ Value]:=G.value choices phase[::](V.view_types view)store 45353%num 45356%num 45355%num 45354%num 45341%num 15 48 IT Width N1 N2 N3 N4.
 change(Store.acc 45353%num store=C.fit(Fuint 16)(extract 15 0(Store.acc 45346%num store)))in IV.
 have Extract word:extract 15 0 word=low 16 word.
 { symmetry. exact(@low_as_extract 16 word erefl). }
 rewrite Extract P.fit_uint_low low_low in IV;last reflexivity.
 by rewrite Value IV.
Qed.
Theorem signed32:Store.acc 45339%num store=sext 32(low 32(Store.acc 45346%num store)).
Proof.
 have NI:=equation 45349%num (@Eprim_unop VarOrder.T(Uextr 31 0)(@Eref VarOrder.T 45346%num))ltac:(member).
 have[IT IV]:=P.node_legacy choices phase[::]_ _ _ _ NI Logic.eq_refl.
 change(TE.vtyp 45349%num(V.view_types view)=Fuint 32)in IT.
 have Width:=typed_node_value_width choices phase[::](V.view_types view)store 45349%num _ 32 NI IT.
 have N1:=equation 45352%num (@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T 45349%num))ltac:(member).
 have N2:=equation 45351%num (@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T 45352%num))ltac:(member).
 have N3:=equation 45350%num (@Emux VarOrder.T(@Eref VarOrder.T 45351%num)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32)))ltac:(member).
 have N4:=equation 45339%num (@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 45350%num)(@Eref VarOrder.T 45349%num))ltac:(member).
 have[_ Value]:=W.value choices phase[::](V.view_types view)store 45349%num 45352%num 45351%num 45350%num 45339%num IT Width N1 N2 N3 N4.
 unfold Word32SignExtensionFacts.Word32SignExtensionFacts.calculate in Value.
 have LowInput:low 32(Store.acc 45349%num store)=Store.acc 45349%num store.
 { rewrite -Width. exact(low_size _). }
 rewrite LowInput in Value.
 change(Store.acc 45349%num store=C.fit(Fuint 32)(extract 31 0(Store.acc 45346%num store)))in IV.
 have Extract word:extract 31 0 word=low 32 word.
 { symmetry. exact(@low_as_extract 32 word erefl). }
 rewrite Extract P.fit_uint_low low_low in IV;last reflexivity.
 by rewrite Value IV.
Qed.
End Actual.
Print Assumptions signed8.
Print Assumptions signed16.
Print Assumptions signed32.
End DUTLoadSignedFormats.
