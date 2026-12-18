From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel LoRootInstances LoExpressionFacts.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutUpdated Require Import CheckerRows.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
From NutUpdated Require Import TLBAddressReference.
Import PageSource.
From NutUpdated Require Import TLBAddressPlan.
Import AddressPlan.
Module ResolveSource.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.base S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).

Definition valid_word (v:id) (w:source) :=
 TE.vtyp v te = Fuint 64 /\
 forall p i, w = Some (p,i) -> size p = 44 /\ size i = 9 /\ routed te s p i v.
Definition coherent (vs:seq id) (env:id -> source) :=
 forall v, v \in vs -> valid_word v (env v).

Lemma arm vs env x :
 coherent vs env -> covered vs x ->
 L.type_of_fexpr (branch x) te = Fuint (if x is Some _ then 64 else 1) /\
 sibling te (branch x) /\
 forall p i, select_word env x = Some (p,i) ->
 exists k, branch x = ref k /\ size p = 44 /\ size i = 9 /\ routed te s p i k.
Proof.
 move=> Known. case: x => [v|] Ok.
 - have [T Path] := Known v Ok.
   split; first exact T. split; first exact (conj (erefl true) (or_introl T)).
   move=> p i Found. exists v. exact (conj (erefl _) (Path p i Found)).
 - split; first reflexivity. split; first by split; [reflexivity|right].
   move=> p i. discriminate.
Qed.

Lemma step vs env v o :
 coherent vs env -> ready vs o ->
 (forall st, List.In st (code v o) -> List.In st lo_module_0_stmts) ->
 valid_word v (read s env o).
Proof.
 move=> Known. case: o =>
   [p i a b t src va hi lo top bot|x|gate x y|] Ok Listed.
 - move/andP: Ok=> [/eqP W /eqP I].
   have [Tt _] := S.nodes snap t (@Eprim_unop VarOrder.T (Uextr hi lo) (ref src))
     (Listed _ ltac:(by left)).
   change (TE.vtyp t te = Fuint (hi - lo + 1)) in Tt. rewrite W in Tt.
   have [Tp Vp] := node_legacy _ _ _ _ _ _ _
     (S.nodes snap p (ref t) (Listed _ ltac:(right; by left))) Logic.eq_refl.
   change (TE.vtyp p te = TE.vtyp t te) in Tp. rewrite Tt in Tp.
   have [Ti Vi] := node_legacy _ _ _ _ _ _ _
     (S.nodes snap i (@Eprim_unop VarOrder.T (Uextr top bot) (ref va))
       (Listed _ ltac:(do 2 right; by left))) Logic.eq_refl.
   change (TE.vtyp i te = Fuint (top - bot + 1)) in Ti. rewrite I in Ti.
   have Pwidth : size (Store.acc p s) = 44.
   { rewrite Vp. change (size (C.fit (TE.vtyp t te) (C.value (ref t) s te)) = 44).
     by rewrite Tt fit_uint_low size_low. }
   have Iwidth : size (Store.acc i s) = 9.
   { rewrite Vi. cbn [LoFirrtl.type_of_fexpr]. by rewrite I fit_uint_low size_low. }
   have Path := PageSource.build te s (Store.acc p s) (Store.acc i s) p i a b v
     Tp Ti (erefl _) (erefl _) (Listed _ ltac:(do 3 right; by left))
     (Listed _ ltac:(do 4 right; by left)) (Listed _ ltac:(do 5 right; by left)).
   split; first exact (proj1 (PageSource.sound snap _ _ _ Pwidth Iwidth Path)).
   move=> p' i' [= <- <-]. exact (conj Pwidth (conj Iwidth Path)).
 - have [T Path] := Known x Ok.
   have M : List.In (mark v (ref x)) lo_module_0_stmts by apply Listed; left.
   split; first exact (eq_trans (proj1 (S.nodes snap v (ref x) M)) T).
   move=> p i H. have [P [I Route]] := Path p i H.
   exact (conj P (conj I (PageSource.alias te s p i x v Route M))).
 - move/andP: Ok => [/andP [X Y] Nonempty].
   have [Tx [Sx Px]] := arm vs env x Known X.
   have [Ty [Sy Py]] := arm vs env y Known Y.
   have M : List.In (mark v (@Emux VarOrder.T (ref gate) (branch x) (branch y))) lo_module_0_stmts
     by apply Listed; left.
   split.
   + have T := proj1 (S.nodes snap v _ M).
     cbn [LoFirrtl.type_of_fexpr] in T. rewrite Tx Ty in T.
     destruct x,y; try discriminate Nonempty; exact T.
   + move=> p i. cbn [read]. case Gate: (is_zero (Store.acc gate s)) => Found.
     * have [k [Eq [P [I Route]]]] := Py p i Found.
       rewrite Eq in M. exact (conj P (conj I (choose_right te s p i k v gate _ Route Sx Gate M))).
     * have [k [Eq [P [I Route]]]] := Px p i Found.
       rewrite Eq in M. exact (conj P (conj I (choose_left te s p i k v gate _ Route Sy Gate M))).
 - split; first exact (proj1 (S.nodes snap v (lit 64) (Listed _ ltac:(by left)))).
   move=> p i. discriminate.
Qed.

Theorem certified xs : valid xs -> listed xs -> coherent (map fst xs) (resolve s xs).
Proof.
 elim: xs => [|[v o] rest IH].
 - move=> _ _ x. by rewrite in_nil.
 - cbn [valid]. move/andP => [Ready Rest] All.
   have Tail : listed rest.
   { move=> st In. apply All. cbn [statements]. apply List.in_or_app. by right. }
   have Block : forall st, List.In st (code v o) -> List.In st lo_module_0_stmts.
   { move=> st In. apply All. cbn [statements]. apply List.in_or_app. by left. }
   have Old := IH Rest Tail.
   move=> x. change (x \in v :: map fst rest -> valid_word x
     (if x == v then read s (resolve s rest) o else resolve s rest x)).
   rewrite in_cons. case E: (x == v).
   + move/eqP: E => -> _. exact (step _ _ _ _ Old Ready Block).
   + exact (Old x).
Qed.
End Runtime.
End ResolveSource.
