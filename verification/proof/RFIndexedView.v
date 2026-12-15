From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RFOperandIndexedReadBridge.
Module RFIndexedView.
Inductive view:=Full64|Low32|Low5|Low6|Mask(bits_mask:bits).
Definition project kind word:=match kind with
 |Full64=>low 64 word|Low32=>low 32 word|Low5=>low 5 word|Low6=>low 6 word
 |Mask mask=>andB(low 64 word)(low 64 mask)end.





Definition relation kind index state:Prop:=0<index ->index<32 ->
 project kind(Store.acc(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane index))(LoCircuit.LoCircuit.current_values state))=
 project kind(Store.acc(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(NutProof.ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(NutProof.RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane index)))(LoCircuit.LoCircuit.next_registers state)).
Lemma project_fit kind word:project kind(LoCircuit.LoCircuit.fit(Fuint 64)word)=project kind word.
Proof.
 destruct kind;cbn[project];rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 - by rewrite(low_low _ (erefl true:64<=64)).
 - by rewrite(low_low _ (erefl true:32<=64)).
 - by rewrite(low_low _ (erefl true:5<=64)).
 - by rewrite(low_low _ (erefl true:6<=64)).
 - by rewrite(low_low _ (erefl true:64<=64)).
Qed.
Lemma full_implies_view kind index state:NutProof.RFOperandIndexedReadBridge.RFOperandIndexedReadBridge.indexed_relation index state ->relation kind index state.
Proof. move=>Related Positive Bound. by rewrite(Related Positive Bound). Qed.
Lemma zero kind state:relation kind 0 state.
Proof. by move=>Positive;discriminate Positive. Qed.
Lemma low32_entails n left right:n<=32 ->low 32 left=low 32 right ->low n left=low n right.
Proof.
 move=>Bound Equal. rewrite -(low_low left Bound) -(low_low right Bound) Equal. reflexivity.
Qed.
Lemma low32_implies_low5 index state:relation Low32 index state ->relation Low5 index state.
Proof.
 move=>Related Positive Bound. exact(low32_entails 5 _ _ (erefl true:5<=32)(Related Positive Bound)).
Qed.
Lemma low32_implies_low6 index state:relation Low32 index state ->relation Low6 index state.
Proof.
 move=>Related Positive Bound. exact(low32_entails 6 _ _ (erefl true:6<=32)(Related Positive Bound)).
Qed.
End RFIndexedView.
