From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require DUTAdd64Cone LoExpressionFacts ParameterizedRFTransitionCone.
From NutProof Require Word32SignExtensionFacts.
Module Word32SignExtensionDirectCone.


Lemma fit_extract w hi lo word: w=hi-lo+1 -> firrtl.LoCircuit.LoCircuit.fit(Fuint w)(extract hi lo word)=extract hi lo word.
Proof. move=>Width. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract Width. Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.fit TE.vtyp.
Theorem value choices phase path te store input signid bitid maskid sink:
 TE.vtyp input te=Fuint 32 ->size(Store.acc input store)=32 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store signid(@Eprim_unop VarOrder.T(Uextr 31 31)(@Eref VarOrder.T input)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store bitid(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T signid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store maskid(@Emux VarOrder.T(@Eref VarOrder.T bitid)(@Econst VarOrder.T(Fuint 32)(ones 32))(@Econst VarOrder.T(Fuint 32)(zeros 32))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T maskid)(@Eref VarOrder.T input)) ->
 TE.vtyp sink te=Fuint 64 /\Store.acc sink store=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc input store).
Proof.
 move=>IT Width E1 E2 E3 E4.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1(Logic.eq_refl true).
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2(Logic.eq_refl true).
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3(Logic.eq_refl true).
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4(Logic.eq_refl true).
 cbn[LoFirrtl.type_of_fexpr]in T1,T2,T3.
 change(Store.acc signid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 31 31(Store.acc input store)))in V1.
 rewrite(fit_extract 1 31 31 _ Logic.eq_refl)in V1.
 change(Store.acc bitid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc signid store)))in V2.
 rewrite(fit_extract 1 0 0 _ Logic.eq_refl)in V2.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V3.
 have IfNeg:forall(b:bool)(x y:bits),(if ~~b then x else y)=(if b then y else x) by move=>[]x y;reflexivity.
 rewrite maxnn IfNeg in V3.
 change(Store.acc maskid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(if is_zero(Store.acc bitid store)then zeros 32 else ones 32))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4.
 rewrite IT T3 in T4,V4. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(cat(Store.acc input store)(Store.acc maskid store)))in V4.
 have MaskFit:forall b,firrtl.LoCircuit.LoCircuit.fit(Fuint 32)(if b then zeros 32 else ones 32)=if b then zeros 32 else ones 32.
 { move=>b. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct b;[apply size_zeros|apply size_ones]. }
 rewrite MaskFit in V3.
 split;first exact T4.
 rewrite V4 V3 V2 V1.
 have Low:low 32(Store.acc input store)=Store.acc input store by rewrite -Width low_size.
 have Concrete:=Word32SignExtensionFacts.Word32SignExtensionFacts.concrete(Store.acc input store).
 rewrite Low in Concrete. rewrite Concrete. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 exact(Word32SignExtensionFacts.Word32SignExtensionFacts.width _).
Qed.
Print Assumptions value.
End Word32SignExtensionDirectCone.
