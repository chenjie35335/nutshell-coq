From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import TLBPageAddressShape.
Module TLBAddressSourceCore.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Notation node_equation := LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation.
Local Notation address := TLBPageAddressShape.TLBPageAddressShape.address.
Definition shape word := exists p i, size p = 44 /\ size i = 9 /\ word=address p i.
Definition source_shape te s v := TE.vtyp v te=Fuint 64 /\ shape (Store.acc v s).
Lemma shape_size word : shape word -> size word=64.
Proof. move=> [p [i [P [I ->]]]]. exact (TLBPageAddressShape.TLBPageAddressShape.size_address p i P I). Qed.
Lemma shape_fit word : shape word -> C.fit (Fuint 64) word=word.
Proof. move=> Shape. exact (fit_at_width 64 word (shape_size word Shape)). Qed.
Lemma shape_zero : shape (zeros 64).
Proof.
 exists (zeros 44),(zeros 9). split; first exact (size_zeros 44).
 split; first exact (size_zeros 9).
 by rewrite /address !zeros_cats.
Qed.
Section Runtime.
Context (choices:F.invalid_choices) (phase:F.formal_phase) (path:C.path) (te:TE.env) (s:Store.t).
Lemma slice_width sink source hi lo width : hi-lo+1=width ->
 node_equation choices phase path te s sink
  (@Eprim_unop VarOrder.T (Uextr hi lo) (@Eref VarOrder.T source)) ->
 TE.vtyp sink te=Fuint width /\ size (Store.acc sink s)=width.
Proof.
 move=> Width Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite Width in Ty,Value.
 split; first exact Ty. by rewrite Value fit_uint_low size_low.
Qed.
Lemma alias_width sink source width : TE.vtyp source te=Fuint width ->
 node_equation choices phase path te s sink (@Eref VarOrder.T source) ->
 TE.vtyp sink te=Fuint width /\ size (Store.acc sink s)=width.
Proof.
 move=> InputType Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 split; first exact Ty. by rewrite Value fit_uint_low size_low.
Qed.
Lemma builder ppn idx pair wide sink :
 TE.vtyp ppn te=Fuint 44 -> TE.vtyp idx te=Fuint 9 ->
 size (Store.acc ppn s)=44 -> size (Store.acc idx s)=9 ->
 node_equation choices phase path te s pair
  (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T ppn) (@Eref VarOrder.T idx)) ->
 node_equation choices phase path te s wide
  (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 8) (zeros 8)) (@Eref VarOrder.T pair)) ->
 node_equation choices phase path te s sink
  (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T wide) (@Econst VarOrder.T (Fuint 3) (zeros 3))) -> source_shape te s sink.
Proof.
 move=> Tp Ti P I A B D.
 have [Ta Va] := node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 have [Tb Vb] := node_legacy _ _ _ _ _ _ _ B Logic.eq_refl.
 have [Td Vd] := node_legacy _ _ _ _ _ _ _ D Logic.eq_refl.
 rewrite value_binary in Va. rewrite value_binary in Vb. rewrite value_binary in Vd.
 cbn [LoFirrtl.type_of_fexpr] in Ta,Va,Tb,Vb,Td,Vd.
 rewrite Tp Ti in Ta,Va. rewrite Ta in Tb,Vb. rewrite Tb in Td,Vd.
 change (TE.vtyp sink te=Fuint 64) in Td. split; first exact Td.
 rewrite !value_ref in Va.
 change (Store.acc pair s=C.fit (Fuint 53) (Store.acc idx s ++ Store.acc ppn s)) in Va.
 rewrite (fit_at_width 53 (Store.acc idx s ++ Store.acc ppn s) ltac:(by rewrite size_cat I P)) in Va.
 rewrite value_ref Va value_literal in Vb.
 change (Store.acc wide s=C.fit (Fuint 61) ((Store.acc idx s ++ Store.acc ppn s) ++ zeros 8)) in Vb.
 rewrite (fit_at_width 61 ((Store.acc idx s ++ Store.acc ppn s) ++ zeros 8) ltac:(by rewrite !size_cat I P)) in Vb.
 rewrite value_ref Vb value_literal in Vd.
 change (Store.acc sink s=C.fit (Fuint 64) (address (Store.acc ppn s) (Store.acc idx s))) in Vd.
 rewrite (fit_at_width 64 (address (Store.acc ppn s) (Store.acc idx s)) (TLBPageAddressShape.TLBPageAddressShape.size_address (Store.acc ppn s) (Store.acc idx s) P I)) in Vd.
 exists (Store.acc ppn s),(Store.acc idx s). exact (conj P (conj I Vd)).
Qed.
Lemma constant_zero sink : node_equation choices phase path te s sink
 (@Econst VarOrder.T (Fuint 64) (zeros 64)) -> source_shape te s sink.
Proof.
 move=> Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 change (TE.vtyp sink te=Fuint 64) in Ty.
 change (Store.acc sink s=zeros 64) in Value.
 split; first exact Ty. rewrite Value. exact shape_zero.
Qed.
Lemma alias sink source : source_shape te s source ->
 node_equation choices phase path te s sink (@Eref VarOrder.T source) -> source_shape te s sink.
Proof.
 move=> [InputType Shape] Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 rewrite value_ref (shape_fit _ Shape) in Value.
 split; first exact Ty. by rewrite Value.
Qed.
Lemma mux sink condition left right : source_shape te s left -> source_shape te s right ->
 node_equation choices phase path te s sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) -> source_shape te s sink.
Proof.
 move=> [Left LS] [Right RS] Node.
 have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite Left Right in Ty,Value.
 change (TE.vtyp sink te=Fuint 64) in Ty. split; first exact Ty.
 rewrite (value_mux64 (@Eref VarOrder.T condition) (@Eref VarOrder.T left) (@Eref VarOrder.T right) s te Left Right) !value_ref in Value.
 case: (is_zero (Store.acc condition s)) in Value.
 - rewrite (shape_fit _ RS) in Value. by rewrite Value.
 - rewrite (shape_fit _ LS) in Value. by rewrite Value.
Qed.
Lemma mux_zero_right sink condition left : source_shape te s left ->
 node_equation choices phase path te s sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Eref VarOrder.T left) (@Econst VarOrder.T (Fuint 1) [::false])) -> source_shape te s sink.
Proof.
 move=> [InputType Shape] Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 change (TE.vtyp sink te=Fuint 64) in Ty. split; first exact Ty.
 rewrite value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite InputType !value_ref value_literal in Value.
 change (Store.acc sink s=C.fit (Fuint 64)
  (if ~~is_zero (Store.acc condition s) then zext 0 (Store.acc left s) else zext 63 [::false])) in Value.
 case: (is_zero (Store.acc condition s)) in Value; cbn [negb] in Value.
 - change (Store.acc sink s=zeros 64) in Value. rewrite Value. exact shape_zero.
 - rewrite zext0 (shape_fit _ Shape) in Value. by rewrite Value.
Qed.
Lemma mux_zero_left sink condition right : source_shape te s right ->
 node_equation choices phase path te s sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T right)) -> source_shape te s sink.
Proof.
 move=> [InputType Shape] Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 change (TE.vtyp sink te=Fuint 64) in Ty. split; first exact Ty.
 rewrite value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite InputType !value_ref value_literal in Value.
 change (Store.acc sink s=C.fit (Fuint 64)
  (if ~~is_zero (Store.acc condition s) then zext 63 [::false] else zext 0 (Store.acc right s))) in Value.
 case: (is_zero (Store.acc condition s)) in Value; cbn [negb] in Value.
 - rewrite zext0 (shape_fit _ Shape) in Value. by rewrite Value.
 - change (Store.acc sink s=zeros 64) in Value. rewrite Value. exact shape_zero.
Qed.
End Runtime.
End TLBAddressSourceCore.
Print Assumptions TLBAddressSourceCore.builder.
Print Assumptions TLBAddressSourceCore.mux.
Print Assumptions TLBAddressSourceCore.mux_zero_right.
Print Assumptions TLBAddressSourceCore.mux_zero_left.
