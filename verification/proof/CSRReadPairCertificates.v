From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
Module CSRReadPairCertificates.




Definition relation_fact te store (pair:VarOrder.T*VarOrder.T) :=
 TE.vtyp pair.1 te=TE.vtyp pair.2 te /\ Store.acc pair.1 store=Store.acc pair.2 store.
Definition agrees te store pairs := List.Forall (relation_fact te store) pairs.
Definition known_ref (pairs:seq (VarOrder.T*VarOrder.T)) (left right:VarOrder.T) := (left==right) || has (fun pair=> (pair.1==left)&&(pair.2==right)) pairs.
Lemma known_ref_sound te store pairs left right : agrees te store pairs ->
 known_ref pairs left right=true -> relation_fact te store (left,right).
Proof.
 move=> Agree. unfold known_ref. move/orP=>[/eqP Same|Hit]; first by subst right; split.
 induction pairs as [|[a b] rest IH]; first discriminate Hit.
 have Head:relation_fact te store (a,b):=List.Forall_inv Agree.
 have Tail:agrees te store rest:=List.Forall_inv_tail Agree.
 cbn [has] in Hit. move/orP:Hit=>[/andP [/eqP A /eqP B]|Hit].
 - cbn in A, B. subst left right. exact Head.
 - exact (IH Tail Hit).
Qed.
Fixpoint expression_match pairs (left right:fexpr VarOrder.T) : bool :=
 match left,right with
 | Econst a x,Econst b y => (a==b)&&(x==y)
 | Eref a,Eref b => known_ref pairs a b
 | Eprim_unop op a,Eprim_unop op' b => (op==op') && expression_match pairs a b
 | Eprim_binop op a b,Eprim_binop op' a' b' =>
   (op==op') && (expression_match pairs a a' && expression_match pairs b b')
 | Emux c a b,Emux c' a' b' => expression_match pairs c c' &&
   (expression_match pairs a a' && expression_match pairs b b')
 | _,_=>false end.
Fixpoint eval_plain (expression:fexpr VarOrder.T) store te : bits :=
 match expression with
 | Econst typ word=>match typ with Fuint w=>zext (w-size word) word | Fsint w=>sext (w-size word) word | _=>word end
 | Eref id=>Store.acc id store
 | Eprim_unop op a=>firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op op (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te) (eval_plain a store te)
 | Eprim_binop op a b=>firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op op (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te) (eval_plain a store te) (eval_plain b store te)
 | Emux test a b=>match firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr a te,firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr b te with
   | Fuint w,Fuint v=>if ~~is_zero (eval_plain test store te) then zext (Nat.max w v-w) (eval_plain a store te) else zext (Nat.max w v-v) (eval_plain b store te)
   | Fsint w,Fsint v=>if ~~is_zero (eval_plain test store te) then sext (Nat.max w v-w) (eval_plain a store te) else sext (Nat.max w v-v) (eval_plain b store te)
   | _,_=>[::] end
 | Evalidif test a=>if ~~is_zero (eval_plain test store te) then eval_plain a store te else [::]
 | Ecast cast a=>match cast with AsUInt|AsSInt=>eval_plain a store te | AsClock|AsAsync=>[::lsb (eval_plain a store te)] end
 end.
Lemma eval_no_mem (e:fexpr VarOrder.T) rs store te :
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr e rs store te [::] [::] (TE.empty _) (TE.empty _) (TE.empty _)=
 (rs,eval_plain e store te).
Proof.
 induction e as [typ word|cast e IH|op e IH|op a A b B|c C a A b B|c C a A|identifier]; simpl.
 - reflexivity.
 - destruct cast; rewrite IH; reflexivity.
 - rewrite IH. reflexivity.
 - rewrite A B. reflexivity.
 - rewrite C A B. reflexivity.
 - rewrite C A. reflexivity.
 - reflexivity.
Qed.
Lemma value_no_mem e store te : firrtl.LoCircuit.LoCircuit.value e store te=eval_plain e store te.
Proof. unfold firrtl.LoCircuit.LoCircuit.value. rewrite eval_no_mem. reflexivity. Qed.
Theorem expression_match_sound te store pairs left right : agrees te store pairs ->
 expression_match pairs left right=true ->
 firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr left te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr right te /\
 eval_plain left store te=eval_plain right store te.
Proof.
 move=> Agree. revert right.
 induction left as [typ word|cast a IH|op a IH|op a A b B|c C a A b B|c C a A|identifier];
 destruct right as [typ' word'|cast' a'|op' a'|op' a' b'|c' a' b'|c' a'|identifier'];
 cbn [expression_match]; try discriminate.
 - move/andP=>[/eqP SameType /eqP SameWord]. subst typ' word'. split; reflexivity.
 - move/andP=>[/eqP Same OpMatch]. subst op'. have [T V]:=IH a' OpMatch.
   split; cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr eval_plain]; by rewrite T ?V.
 - move/andP=>[/eqP Same /andP [Left Right]]. subst op'.
   have [TA VA]:=A a' Left. have [TB VB]:=B b' Right.
   split; cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr eval_plain]; by rewrite TA TB ?VA ?VB.
 - move/andP=>[Cond /andP [Left Right]].
   have [TC VC]:=C c' Cond. have [TA VA]:=A a' Left. have [TB VB]:=B b' Right.
   split; cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr eval_plain]; by rewrite TA TB ?VC ?VA ?VB.
 - move=> Known. exact (known_ref_sound te store pairs identifier identifier' Agree Known).
Qed.
Definition statement_equation choices phase path te store (st:firrtl.LoCircuit.LoCircuit.stmt) :=
 match st with Snode sink body=>firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body | _=>False end.
Definition pair_equation choices phase path te store (pair:firrtl.LoCircuit.LoCircuit.stmt*firrtl.LoCircuit.LoCircuit.stmt) :=
 statement_equation choices phase path te store pair.1 /\ statement_equation choices phase path te store pair.2.
Lemma node_value choices phase path te store sink body :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink body -> firrtl.LoFormalExpr.LoFormalExpr.invalid_free body=true ->
 TE.vtyp sink te=firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te /\ Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr body te) (firrtl.LoCircuit.LoCircuit.value body store te).
Proof.
 move=> [Typ [word [Value Saved]]] Free. split; first exact Typ.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value body choices phase path (firrtl.LoFormalExpr.LoFormalExpr.NodeBody sink) store te Free) in Value.
 inversion Value; subst word. exact Saved.
Qed.
Fixpoint run_pairs (program:seq (firrtl.LoCircuit.LoCircuit.stmt*firrtl.LoCircuit.LoCircuit.stmt)) pairs : option (seq (VarOrder.T*VarOrder.T)) :=
 match program with
 | [::]=>Some pairs
 | (Snode left_id a,Snode right_id b)::rest =>
   if firrtl.LoFormalExpr.LoFormalExpr.invalid_free a && (firrtl.LoFormalExpr.LoFormalExpr.invalid_free b && expression_match pairs a b)
   then run_pairs rest ((left_id,right_id)::pairs) else None
 | _=>None end.
Theorem run_pairs_sound program choices phase path te store :
 List.Forall (pair_equation choices phase path te store) program ->
 forall pairs final, agrees te store pairs -> run_pairs program pairs=Some final -> agrees te store final.
Proof.
 induction program as [|[left right] rest IH].
 - move=> _ pairs final Agree Run. inversion Run; subst final. exact Agree.
 - move=> Equations pairs final Agree Run.
   inversion Equations as [|first tail Head Tail]; subst.
   destruct left as [|wl tl|rl|ml|il|sink_l body_l|sl bl|vl|cl yl nl|kl el retl];
   destruct right as [|wr tr|rr|mr|ir|sink_r body_r|sr br|vr|cr yr nr|kr er retr];
   cbn [run_pairs] in Run; try discriminate.
   case Check:(firrtl.LoFormalExpr.LoFormalExpr.invalid_free body_l && (firrtl.LoFormalExpr.LoFormalExpr.invalid_free body_r && expression_match pairs body_l body_r)) in Run; last discriminate.
   move/andP:Check=>[FreeLeft /andP [FreeRight Match]].
   have [Left Right]:=Head.
   have [LT LV]:=node_value choices phase path te store _ _ Left FreeLeft.
   have [RT RV]:=node_value choices phase path te store _ _ Right FreeRight.
   have [Types Values]:=expression_match_sound te store pairs body_l body_r Agree Match.
   have New:relation_fact te store (sink_l,sink_r).
   { split; first by rewrite LT RT Types.
     by rewrite LV RV !value_no_mem Types Values. }
   exact (IH Tail _ _ (List.Forall_cons _ New Agree) Run).
Qed.
Definition check_pair_target left right result :=
 match result with Some pairs=>known_ref pairs left right | None=>false end.
Theorem checked_pair_target_sound program choices phase path te store left right :
 List.Forall (pair_equation choices phase path te store) program ->
 check_pair_target left right (run_pairs program [::])=true -> relation_fact te store (left,right).
Proof.
 move=> Equations Check.
 case Run:(run_pairs program [::])=>[pairs|] in Check; last discriminate.
 have Agree:=run_pairs_sound program choices phase path te store Equations [::] pairs (List.Forall_nil _) Run.
 exact (known_ref_sound te store pairs left right Agree Check).
Qed.
Print Assumptions checked_pair_target_sound.
End CSRReadPairCertificates.
