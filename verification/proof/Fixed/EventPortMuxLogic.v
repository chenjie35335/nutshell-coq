From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module EventPortMuxLogic.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Export SharedCircuitAliases.ExportNodes.
Module L:=LoFirrtl.
(* The certificate reserves identifiers zero and one for the two literals.
   A zero test identifier writes a direct reference or literal. *)
Definition id:=VarOrder.T.
Definition gate:=((id*id)*(id*id))%type.
Definition term (i:id) :=
 if i==0%num then @Econst VarOrder.T (Fuint 1) [::false] else
 if i==1%num then @Econst VarOrder.T (Fuint 1) [::true] else @Eref VarOrder.T i.
Definition read s (i:id):=
 if i==0%num then false else if i==1%num then true else ~~is_zero (Store.acc i s).
Definition test s (c:id):=if c==0%num then true else ~~is_zero (Store.acc c s).
Definition expr (g:gate):=if g.1.2==0%num then term g.2.1 else
 @Emux VarOrder.T (@Eref VarOrder.T g.1.2) (term g.2.1) (term g.2.2).
Definition statement (g:gate):=@Snode VarOrder.T g.1.1 (expr g).
Definition holds s (g:gate):=
 read s g.1.1=if test s g.1.2 then read s g.2.1 else read s g.2.2.
Definition word te s (i:id):=L.type_of_fexpr (term i) te=Fuint 1 /\ C.value (term i) s te=[::read s i].
Definition saturated te s (ids:seq id):=forall i,List.In i ids -> word te s i.
Definition known (ids:seq id) (g:gate) :=
 (g.1.1 != 0%num) && ((g.1.1 != 1%num) && ((g.2.1 \in ids) && (g.2.2 \in ids))).
Fixpoint ready (ids:seq id) (gs:seq gate) :=
 match gs with [::]=>true | g::tl=>known ids g && ready (g.1.1::ids) tl end.
Lemma in_seq (T:eqType) (x:T) xs : x \in xs -> List.In x xs.
Proof. elim:xs=>[|a tl IH] //=. rewrite in_cons. move/orP=>[/eqP ->|H]; [by left|right;by apply IH]. Qed.
Lemma initial te s : saturated te s [::0%num;1%num].
Proof. move=> i [<-|[<-|[]]];by split. Qed.
Lemma clean i : F.invalid_free (term i)=true.
Proof. unfold term. by case:(i==0%num);case:(i==1%num). Qed.
Lemma step te s (g:gate) choices phase :
 g.1.1 != 0%num -> g.1.1 != 1%num ->
 word te s g.2.1 -> word te s g.2.2 ->
 N.final_node_equation choices phase [::] te s g.1.1 (expr g) ->
 word te s g.1.1 /\ holds s g.
Proof.
 move=> NZ NO [TA VA] [TB VB] E.
 have Free:F.invalid_free (expr g)=true.
 { unfold expr. case:(g.1.2==0%num);first exact (clean _). cbn [F.invalid_free]. by rewrite !clean. }
 have [T V]:=node_legacy _ _ _ _ _ _ _ E Free.
 have Pair:TE.vtyp g.1.1 te=Fuint 1 /\ Store.acc g.1.1 s=[::if test s g.1.2 then read s g.2.1 else read s g.2.2].
 { unfold expr in T,V. unfold test. case Q:(g.1.2==0%num) in T V *.
   - rewrite TA in T,V. rewrite VA in V. split;first exact T. by rewrite V;case:(read _ _).
   - rewrite value_mux value_ref VA VB in V. cbn [L.type_of_fexpr] in T,V.
     rewrite TA TB in T,V. split;first exact T. by rewrite V;case:(is_zero _);case:(read s g.2.1);case:(read s g.2.2). }
 have [Ty Val]:=Pair.
 have Eq:holds s g.
 { unfold holds. rewrite /read (negbTE NZ) (negbTE NO) Val is_zero_singleton negbK. reflexivity. }
 split;last exact Eq. split;first by rewrite /term (negbTE NZ) (negbTE NO).
 rewrite /term (negbTE NZ) (negbTE NO) value_ref Val. unfold holds in Eq. by rewrite Eq.
Qed.
Lemma sound choices phase te s gs : ready [::0%num;1%num] gs ->
 (forall g,List.In g gs -> N.final_node_equation choices phase [::] te s g.1.1 (expr g)) ->
 forall g,List.In g gs -> holds s g.
Proof.
 suffices H:forall ids,saturated te s ids -> ready ids gs ->
  (forall g,List.In g gs -> N.final_node_equation choices phase [::] te s g.1.1 (expr g)) ->
  forall g,List.In g gs -> holds s g by exact (H _ (initial te s)).
 elim:gs=>[|g tl IH] ids Sat;first by move=> _ _ x [].
 move/andP=>[/andP[NZ /andP[NO /andP[A B]]] Rest] All.
 have [W H]:=step te s g choices phase NZ NO (Sat _ (in_seq _ _ _ A)) (Sat _ (in_seq _ _ _ B))
    (All g (or_introl Logic.eq_refl)).
 move=> x [<-|M];first exact H.
 refine (IH _ _ Rest _ x M); [move=> i [<-|Y];[exact W|exact (Sat _ Y)]|move=> i Y;exact (All _ (or_intror Y))].
Qed.
End EventPortMuxLogic.
