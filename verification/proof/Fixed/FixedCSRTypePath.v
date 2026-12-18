From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
Module FixedCSRTypePath.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportNodes.
Module L := LoFirrtl.

(* Selecting a mux does not affect the result type. Bit extraction fixes
   its own result width, independently of the operand's type. *)
Fixpoint needs (e:fexpr VarOrder.T) : seq VarOrder.T :=
 match e with
 | Eref v => [::v]
 | Econst _ _ | Eprim_unop (Uextr _ _) _ => [::]
 | Ecast _ a | Eprim_unop _ a | Evalidif _ a => needs a
 | Emux _ a b | Eprim_binop _ a b => needs a ++ needs b
 end.
Definition agrees vs (a b:TE.env) :=
 N.agree_on vs (fun v => TE.vtyp v a) (fun v => TE.vtyp v b).

Lemma locality e a b : agrees (needs e) a b ->
 L.type_of_fexpr e a = L.type_of_fexpr e b.
Proof.
 induction e as [t word|op e IH|op e IH|op l IL r IR|c IC l IL r IR|c IC e IH|v];
  move=> H; cbn [needs] in H; cbn [L.type_of_fexpr].
 - reflexivity.
 - by destruct op; cbn [L.type_of_fexpr]; rewrite ?(IH H).
 - destruct op; cbn [needs] in H; try reflexivity; by rewrite (IH H).
 - have [A B] := N.agree_on_app _ _ _ _ _ H.
   by destruct op; cbn [L.type_of_fexpr]; rewrite ?(IL A) ?(IR B).
 - have [A B] := N.agree_on_app _ _ _ _ _ H. by rewrite (IL A) (IR B).
 - exact (IH H).
 - apply H. by left.
Qed.

Fixpoint ready (vs:seq VarOrder.T) (ss:seq C.stmt) :=
 match ss with
 | [::] => true
 | Snode v e :: tl => all (fun i => i \in vs) (needs e) && ready (v::vs) tl
 | _ => false
 end.
Fixpoint infer (te:TE.env) (ss:seq C.stmt) :=
 match ss with
 | Snode v e :: tl => infer (TE.add v (L.type_of_fexpr e te) te) tl
 | _ => te
 end.
Fixpoint outputs (vs:seq VarOrder.T) (ss:seq C.stmt) :=
 match ss with
 | Snode v e :: tl => outputs (v::vs) tl
 | _ => vs
 end.
Lemma available (v:VarOrder.T) vs : v \in vs -> List.In v vs.
Proof. elim: vs => [|x xs IH] //=. rewrite inE. move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. Qed.

Theorem infer_sound actual ss : forall vs start,
 (forall v e, List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v actual = L.type_of_fexpr e actual) ->
 ready vs ss -> agrees vs actual start -> agrees (outputs vs ss) actual (infer start ss).
Proof.
 elim: ss => [|st tl IH] vs start Nodes Good A; first exact A.
 destruct st as [|wid wt|reg|mem|inst|v e|sink body|sink|cond yes no|clk en ret]; try discriminate Good.
 move/andP: Good => [Seen Later].
 have Eq : L.type_of_fexpr e actual = L.type_of_fexpr e start.
 { apply locality. move=> i Member. apply A. apply available.
   exact (N.all_list_member _ _ _ _ Seen Member). }
 apply (IH (v::vs) (TE.add v (L.type_of_fexpr e start) start)); [move=> x body InTail; apply Nodes; by right | exact Later | ].
 move=> i Member. case Same: (i == v).
 - move/eqP: Same => ->. rewrite TE.vtyp_add_eq // -Eq. apply Nodes. by left.
 - have Diff : i != v by rewrite Same.
   rewrite (TE.vtyp_add_neq Diff). apply A.
   destruct Member as [Equal|InTail]; [subst i; by rewrite eqxx in Same|exact InTail].
Qed.
End FixedCSRTypePath.
