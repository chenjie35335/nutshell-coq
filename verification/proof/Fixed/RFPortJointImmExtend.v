From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require LoExpressionFacts ParameterizedRFTransitionCone.

Module RFImmediateExtension.

Definition calculate word:=sext 52(low 12 word).
Lemma width word:size(calculate word)=64.
Proof. by rewrite /calculate size_sext size_low. Qed.
Lemma low64 word:low 64(calculate word)=calculate word.
Proof. rewrite -(width word). exact(low_size _). Qed.
Lemma concrete word:
 cat(low 12 word)(if is_zero(extract 0 0(extract 11 11(low 12 word)))then zeros 52 else ones 52)=calculate word.
Proof.
 have Sign:extract 11 11(low 12 word)=[::msb(low 12 word)].
 { have S:=extract_msb(low 12 word). rewrite size_low in S. exact S. }
 rewrite Sign /calculate /sext .
 case E:(msb(low 12 word));cbn[extract low high is_zero zeros ones copy];reflexivity.
Qed.
Print Assumptions concrete.
Lemma fit_extract w hi lo word: w=hi-lo+1 -> firrtl.LoCircuit.LoCircuit.fit(Fuint w)(extract hi lo word)=extract hi lo word.
Proof. move=>Width. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract Width. Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.fit TE.vtyp.
Theorem value choices phase path te store input signid bitid maskid sink:
 TE.vtyp input te=Fuint 12 ->size(Store.acc input store)=12 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store signid(@Eprim_unop VarOrder.T(Uextr 11 11)(@Eref VarOrder.T input)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store bitid(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T signid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store maskid(@Emux VarOrder.T(@Eref VarOrder.T bitid)(@Econst VarOrder.T(Fuint 52)(ones 52))(@Econst VarOrder.T(Fuint 52)(zeros 52))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T maskid)(@Eref VarOrder.T input)) ->
 TE.vtyp sink te=Fuint 64 /\Store.acc sink store=calculate(Store.acc input store).
Proof.
 move=>IT Width E1 E2 E3 E4.
 have[T1 V1]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E1(Logic.eq_refl true).
 have[T2 V2]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E2(Logic.eq_refl true).
 have[T3 V3]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E3(Logic.eq_refl true).
 have[T4 V4]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store _ _ E4(Logic.eq_refl true).
 cbn[LoFirrtl.type_of_fexpr]in T1,T2,T3.
 change(Store.acc signid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 11 11(Store.acc input store)))in V1.
 rewrite(fit_extract 1 11 11 _ Logic.eq_refl)in V1.
 change(Store.acc bitid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(Store.acc signid store)))in V2.
 rewrite(fit_extract 1 0 0 _ Logic.eq_refl)in V2.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !zext0 in V3.
 have IfNeg:forall(b:bool)(x y:bits),(if ~~b then x else y)=(if b then y else x) by move=>[]x y;reflexivity.
 rewrite maxnn IfNeg in V3.
 change(Store.acc maskid store=firrtl.LoCircuit.LoCircuit.fit(Fuint 52)(if is_zero(Store.acc bitid store)then zeros 52 else ones 52))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4.
 rewrite IT T3 in T4,V4. rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V4.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(cat(Store.acc input store)(Store.acc maskid store)))in V4.
 have MaskFit:forall b,firrtl.LoCircuit.LoCircuit.fit(Fuint 52)(if b then zeros 52 else ones 52)=if b then zeros 52 else ones 52.
 { move=>b. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. destruct b;[apply size_zeros|apply size_ones]. }
 rewrite MaskFit in V3.
 split;first exact T4.
 rewrite V4 V3 V2 V1.
 have Low:low 12(Store.acc input store)=Store.acc input store by rewrite -Width low_size.
 have Concrete:=concrete(Store.acc input store).
 rewrite Low in Concrete. rewrite Concrete. apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 exact(width _).
Qed.
Print Assumptions value.
End RFImmediateExtension.
