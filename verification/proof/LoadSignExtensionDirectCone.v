From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ParameterizedRFTransitionCone Word32SignExtensionDirectCone.
Module LoadSignExtensionDirectCone.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Lemma concrete n padding word:size word=n.+1 ->
 cat word(if is_zero(extract 0 0(extract n n word))then zeros padding else ones padding)=sext padding word.
Proof.
 move=>Width.
 have Sign:=extract_msb word. rewrite Width !subn1 in Sign.
 change(extract n n word=[::msb word])in Sign.
 rewrite Sign /sext.
 case:(msb word);cbn[extract low high is_zero zeros ones copy];reflexivity.
Qed.
Local Opaque C.fit TE.vtyp.
Theorem value choices phase path te store input signid bitid maskid sink n padding:
 TE.vtyp input te=Fuint n.+1 ->size(Store.acc input store)=n.+1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store signid(@Eprim_unop VarOrder.T(Uextr n n)(@Eref VarOrder.T input)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store bitid(@Eprim_unop VarOrder.T(Uextr 0 0)(@Eref VarOrder.T signid)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store maskid(@Emux VarOrder.T(@Eref VarOrder.T bitid)(@Econst VarOrder.T(Fuint padding)(ones padding))(@Econst VarOrder.T(Fuint padding)(zeros padding))) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T maskid)(@Eref VarOrder.T input)) ->
 TE.vtyp sink te=Fuint(padding+n.+1) /\Store.acc sink store=sext padding(Store.acc input store).
Proof.
 move=>IT Width E1 E2 E3 E4.
 have[T1 V1]:=P.node_legacy choices phase path te store _ _ E1(Logic.eq_refl true).
 have[T2 V2]:=P.node_legacy choices phase path te store _ _ E2(Logic.eq_refl true).
 have[T3 V3]:=P.node_legacy choices phase path te store _ _ E3(Logic.eq_refl true).
 have[T4 V4]:=P.node_legacy choices phase path te store _ _ E4(Logic.eq_refl true).
 cbn[LoFirrtl.type_of_fexpr]in T1,T2,T3.
 rewrite maxnn in T3.
 change(Store.acc signid store=C.fit(Fuint(n-n+1))(extract n n(Store.acc input store)))in V1.
 rewrite subnn in V1.
 rewrite(Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.fit_extract 1 n n _ ltac:(by rewrite subnn))in V1.
 change(Store.acc bitid store=C.fit(Fuint 1)(extract 0 0(Store.acc signid store)))in V2.
 rewrite(Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.fit_extract 1 0 0 _ Logic.eq_refl)in V2.
 rewrite P.value_mux in V3. cbn[LoFirrtl.type_of_fexpr]in V3.
 rewrite P.value_ref !P.value_literal size_ones size_zeros in V3.
 have IfNeg:forall(b:bool)(x y:bits),(if ~~b then x else y)=(if b then y else x) by move=>[]x y;reflexivity.
 rewrite !maxnn !subnn !zext0 IfNeg in V3.
 rewrite Nat.max_id !subnn !zext0 in V3.
 change(Store.acc maskid store=C.fit(Fuint padding)(if is_zero(Store.acc bitid store)then zeros padding else ones padding))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4.
 rewrite IT T3 in T4,V4. rewrite !P.value_ref in V4.
 change(Store.acc sink store=C.fit(Fuint(padding+n.+1))(cat(Store.acc input store)(Store.acc maskid store)))in V4.
 have MaskFit:forall b,C.fit(Fuint padding)(if b then zeros padding else ones padding)=if b then zeros padding else ones padding.
 { move=>b. apply P.fit_at_width. destruct b;[apply size_zeros|apply size_ones]. }
 rewrite MaskFit in V3.
 split;first exact T4.
 rewrite V4 V3 V2 V1(concrete n padding _ Width).
 apply P.fit_at_width. by rewrite size_sext Width addnC.
Qed.
Print Assumptions value.
End LoadSignExtensionDirectCone.
