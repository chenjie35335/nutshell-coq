From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import TLBPageAddressShape.
From NutFixed Require Import TLBAddressSourceCore.
Module MemoryPayloadSelect.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone TLBAddressSourceCore.TLBAddressSourceCore.
Local Notation node := LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation.
Local Notation addr := TLBPageAddressShape.TLBPageAddressShape.address.
Definition source n:VarOrder.T:=match n with 0=>11607%num|1=>11608%num|_=>21029%num end.
Definition hi (n:nat):=if n==2 then 43 else 53.
Definition lo (n:nat):=if n==2 then 0 else 10.
Definition page s n:=extract (hi n) (lo n) (Store.acc (source n) s).
Definition vpn s n a:=extract (n*9+20) (n*9+12) (Store.acc a s).
Definition word s n (a:option VarOrder.T) :=
 match a with Some k=>addr (page s n) (vpn s n k)|None=>zeros 64 end.
Definition pick (s:Store.t) c (a b:option VarOrder.T) :=if is_zero (Store.acc c s) then b else a.
Definition result te s v n a:=source_shape te s v /\ Store.acc v s=word s n a.
Section Runtime.
Context (choices:F.invalid_choices) (phase:F.formal_phase) (path:C.path) (te:TE.env) (s:Store.t).
Lemma cut sink src h l :
 node choices phase path te s sink
 (@Eprim_unop VarOrder.T (Uextr h l) (@Eref VarOrder.T src)) ->
 TE.vtyp sink te=Fuint (h-l+1) /\ Store.acc sink s=extract h l (Store.acc src s).
Proof.
 move=> Node. have [T V]:=node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 split; first exact T.
 change (Store.acc sink s=C.fit (Fuint (h-l+1)) (extract h l (Store.acc src s))) in V.
 rewrite V. apply fit_at_width. by rewrite size_extract.
Qed.
Lemma wire64 sink src:
 TE.vtyp src te=Fuint 64 ->node choices phase path te s sink (@Eref VarOrder.T src) ->
 TE.vtyp sink te=Fuint 64 /\ Store.acc sink s=low 64 (Store.acc src s).
Proof.
 move=> Input Node. have [T V]:=node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite Input in T V.
 split;first exact T. by rewrite V value_ref fit_uint_low.
Qed.
Lemma ppn sink tmp raw h l root :
 h-l+1=44 -> h+1<=64 -> Store.acc raw s=low 64 (Store.acc root s) ->
 node choices phase path te s tmp (@Eprim_unop VarOrder.T (Uextr h l) (@Eref VarOrder.T raw)) ->
 node choices phase path te s sink (@Eref VarOrder.T tmp) ->
 TE.vtyp sink te=Fuint 44 /\ Store.acc sink s=extract h l (Store.acc root s).
Proof.
 move=> W L Raw Op Copy. have [A B]:=cut _ _ _ _ Op. rewrite W in A.
 have [Ty V]:=node_legacy _ _ _ _ _ _ _ Copy Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,V. rewrite A in Ty V.
 split;first exact Ty. rewrite V value_ref B Raw.
 have E:extract h l (low 64 (Store.acc root s))=extract h l (Store.acc root s)
  by rewrite /NBitsDef.extract (@low_low _ (h+1) 64 L).
 rewrite E. apply fit_at_width. by rewrite size_extract.
Qed.
Lemma leaf n a ppn idx pair wide sink :
 TE.vtyp ppn te=Fuint 44 -> TE.vtyp idx te=Fuint 9 ->
 Store.acc ppn s=page s n -> Store.acc idx s=vpn s n a ->
 size (page s n)=44 -> size (vpn s n a)=9 ->
 node choices phase path te s pair
  (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T ppn) (@Eref VarOrder.T idx)) ->
 node choices phase path te s wide
  (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 8) (zeros 8)) (@Eref VarOrder.T pair)) ->
 node choices phase path te s sink
  (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T wide) (@Econst VarOrder.T (Fuint 3) (zeros 3))) -> result te s sink n (Some a).
Proof.
 move=> Tp Ti R J P0 I0 A B D.
 have P:size (Store.acc ppn s)=44 by rewrite R.
 have I:size (Store.acc idx s)=9 by rewrite J.
 split;first exact (builder choices phase path te s ppn idx pair wide sink Tp Ti P I A B D).
 have [Ta Va] := node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 have [Tb Vb] := node_legacy _ _ _ _ _ _ _ B Logic.eq_refl.
 have [Td Vd] := node_legacy _ _ _ _ _ _ _ D Logic.eq_refl.
 rewrite value_binary in Va. rewrite value_binary in Vb. rewrite value_binary in Vd.
 cbn [LoFirrtl.type_of_fexpr] in Ta,Va,Tb,Vb,Td,Vd.
 rewrite Tp Ti in Ta,Va. rewrite Ta in Tb,Vb. rewrite Tb in Td,Vd.
 change (TE.vtyp sink te=Fuint 64) in Td. 
 rewrite !value_ref in Va.
 change (Store.acc pair s=C.fit (Fuint 53) (Store.acc idx s ++ Store.acc ppn s)) in Va.
 rewrite (fit_at_width 53 (Store.acc idx s ++ Store.acc ppn s) ltac:(by rewrite size_cat I P)) in Va.
 rewrite value_ref Va value_literal in Vb.
 change (Store.acc wide s=C.fit (Fuint 61) ((Store.acc idx s ++ Store.acc ppn s) ++ zeros 8)) in Vb.
 rewrite (fit_at_width 61 ((Store.acc idx s ++ Store.acc ppn s) ++ zeros 8) ltac:(by rewrite !size_cat I P)) in Vb.
 rewrite value_ref Vb value_literal in Vd.
 change (Store.acc sink s=C.fit (Fuint 64) (addr (Store.acc ppn s) (Store.acc idx s))) in Vd.
 rewrite (fit_at_width 64 (addr (Store.acc ppn s) (Store.acc idx s)) (TLBPageAddressShape.TLBPageAddressShape.size_address (Store.acc ppn s) (Store.acc idx s) P I)) in Vd.
 by rewrite Vd R J.
Qed.
Lemma zero n sink : node choices phase path te s sink
 (@Econst VarOrder.T (Fuint 64) (zeros 64)) -> result te s sink n None.
Proof.
 move=>  Node0.
 split;first exact (constant_zero choices phase path te s sink   Node0).

 move: Node0=> Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 change (TE.vtyp sink te=Fuint 64) in Ty.
 change (Store.acc sink s=zeros 64) in Value.
  exact Value.
Qed.
Lemma copy n a sink src : result te s src n a ->
 node choices phase path te s sink (@Eref VarOrder.T src) -> result te s sink n a.
Proof.
 move=> [Aa Ba] Node0.
 split;first exact (alias choices phase path te s sink src Aa Node0).

 move: Aa Node0=> [InputType Shape] Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 rewrite value_ref (shape_fit _ Shape) in Value.
  by rewrite Value Ba.
Qed.
Lemma both n a b sink condition left right : result te s left n a -> result te s right n b ->
 node choices phase path te s sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) -> result te s sink n (pick s condition a b).
Proof.
 move=> [Aa Ba] [Ab Bb] Node0.
 split;first exact (mux choices phase path te s sink condition left right Aa Ab Node0).

 move: Aa Ab Node0=> [Left LS] [Right RS] Node.
 have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite Left Right in Ty,Value.
 change (TE.vtyp sink te=Fuint 64) in Ty. 
 rewrite (value_mux64 (@Eref VarOrder.T condition) (@Eref VarOrder.T left) (@Eref VarOrder.T right) s te Left Right) !value_ref in Value.
 unfold pick. case: (is_zero (Store.acc condition s)) in Value |- *.
 - rewrite (shape_fit _ RS) in Value. by rewrite Value Bb.
 - rewrite (shape_fit _ LS) in Value. by rewrite Value Ba.
Qed.
Lemma left_only n a sink condition left : result te s left n a ->
 node choices phase path te s sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Eref VarOrder.T left) (@Econst VarOrder.T (Fuint 1) [::false])) -> result te s sink n (pick s condition a None).
Proof.
 move=> [Aa Ba] Node0.
 split;first exact (mux_zero_right choices phase path te s sink condition left Aa Node0).

 move: Aa Node0=> [InputType Shape] Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 change (TE.vtyp sink te=Fuint 64) in Ty. 
 rewrite value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite InputType !value_ref value_literal in Value.
 change (Store.acc sink s=C.fit (Fuint 64)
  (if ~~is_zero (Store.acc condition s) then zext 0 (Store.acc left s) else zext 63 [::false])) in Value.
 unfold pick. case: (is_zero (Store.acc condition s)) in Value |- *; cbn [negb] in Value.
 - change (Store.acc sink s=zeros 64) in Value. exact Value.
 - rewrite zext0 (shape_fit _ Shape) in Value. by rewrite Value Ba.
Qed.
Lemma right_only n a sink condition right : result te s right n a ->
 node choices phase path te s sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T right)) -> result te s sink n (pick s condition None a).
Proof.
 move=> [Aa Ba] Node0.
 split;first exact (mux_zero_left choices phase path te s sink condition right Aa Node0).

 move: Aa Node0=> [InputType Shape] Node. have [Ty Value] := node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Ty,Value. rewrite InputType in Ty,Value.
 change (TE.vtyp sink te=Fuint 64) in Ty. 
 rewrite value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite InputType !value_ref value_literal in Value.
 change (Store.acc sink s=C.fit (Fuint 64)
  (if ~~is_zero (Store.acc condition s) then zext 63 [::false] else zext 0 (Store.acc right s))) in Value.
 unfold pick. case: (is_zero (Store.acc condition s)) in Value |- *; cbn [negb] in Value.
 - rewrite zext0 (shape_fit _ Shape) in Value. by rewrite Value Ba.
 - change (Store.acc sink s=zeros 64) in Value. exact Value.
Qed.
End Runtime.
Definition audit:=(@wire64,@cut,@ppn,@leaf,@zero,@copy,@both,@left_only,@right_only).
Print Assumptions audit.
End MemoryPayloadSelect.
