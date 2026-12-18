From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From Coq Require Import Lia.
Module FixedCSRBank.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module E := LoFirrtl.
Definition id := VarOrder.T.
Definition expr := fexpr VarOrder.T.
Definition ref := @Eref VarOrder.T.
Definition num (w:nat) := @Econst VarOrder.T (Fuint w).
Definition gate := @Emux VarOrder.T.
Definition bin := @Eprim_binop VarOrder.T.
Definition hit x (e:expr) := List.In (@Snode VarOrder.T x e) lo_module_0_stmts.
Definition blank := num 1 [::false].
Definition zeros64 := zeros 64.
Definition target (b:bits) := zext (12-size b) b.
Definition comp adr b := bin (Bcomp Beq) (num (size b) b) (ref adr).
Definition branch adr b c := (size b <= 12) /\ hit c (comp adr b).
Definition valid64 te (e:expr) := E.type_of_fexpr e te = Fuint 64.
Definition shape te x := TE.vtyp x te = Fuint 64.
Definition view s e := C.value e s (TE.empty _).
Inductive field := Wire (x:id) | Lit (w:nat) (b:bits).
Definition body f := match f with Wire x=>ref x|Lit w b=>num w b end.
Definition field_val s f := match f with Wire x=>Store.acc x s|Lit w b=>zext (w-size b) b end.
Lemma value_field s te f : C.value (body f) s te = field_val s f.
Proof. by case: f. Qed.
Definition enabled s c := ~~is_zero (Store.acc c s).
Definition predicate s adr b := Store.acc adr s == target b.
Definition mux_rhs o := if o is Some x then ref x else blank.
Definition arm_val s o := if o is Some x then Store.acc x s else zeros64.
Definition trailing te (o:option id) := if o is Some x then shape te x else True.
Record row := R { tag:bits; decision:id; driver:id; data:field }.
Definition start (xs:seq row) := if xs is r::_ then Some (driver r) else None.
Fixpoint lookup (a:bits) xs :=
 if xs is r::rs then if a == target (tag r) then Some (data r) else lookup a rs else None.
Definition pick s y := if y is Some f then low 64 (field_val s f) else zeros64.
Lemma low_pick s y : low 64 (pick s y)=pick s y.
Proof. case:y=> [f|]; last reflexivity. by rewrite /pick -!T.fit_uint_low T.fit_idempotent. Qed.
Fixpoint circuit adr (xs:seq row) : seq C.stmt :=
 if xs is r::tail then @Snode VarOrder.T (decision r) (comp adr (tag r)) ::
 @Snode VarOrder.T (driver r) (gate (ref (decision r)) (body (data r)) (mux_rhs (start tail))) ::
 circuit adr tail else [::].
Definition small r := size (tag r) <= 12.
Local Opaque lo_module_0_stmts TE.vtyp.
Section Runtime.
Context {choices phase te} {s:Store.t} (nodes:forall v e,List.In (@Snode VarOrder.T v e) lo_module_0_stmts ->
 N.final_node_equation choices phase [::] te s v e).
Lemma read x e : hit x e -> T.F.invalid_free e = true ->
 TE.vtyp x te = E.type_of_fexpr e te /\
 Store.acc x s = C.fit (E.type_of_fexpr e te) (C.value e s te).
Proof. move=> H. exact (T.node_legacy _ _ _ _ _ _ _ (nodes _ _ H)). Qed.
Lemma cmp adr b c : branch adr b c ->
 TE.vtyp adr te = Fuint 12 -> size (Store.acc adr s) = 12 ->
 enabled s c = predicate s adr b.
Proof.
 move=> [Bound Hit] Ty Sz.
 have [_ V] := read _ _ Hit Logic.eq_refl.
 rewrite /enabled V /comp /bin /num /ref LoExpressionFacts.value_binary T.value_ref T.value_literal.
 cbn [E.type_of_fexpr]. rewrite Ty subnn zext0.
 cbn [E.ebinop_op E.binop_bcmp]. rewrite Sz (maxn_idPr Bound) subnn zext0.
 rewrite /predicate /target eq_sym. by case: (_ == _).
Qed.
Lemma mux x c f o :
 hit x (gate (ref c) (body f) (mux_rhs o)) ->
 valid64 te (body f) -> trailing te o ->
 shape te x /\ Store.acc x s = low 64 (if enabled s c then field_val s f else arm_val s o).
Proof.
 move=> H W B.
 have Free:T.F.invalid_free (gate (ref c) (body f) (mux_rhs o)) = true by case:f H W; case:o B.
 have [Ty V] := read _ _ H Free.
 rewrite -Ty /gate T.value_mux value_field T.value_ref in V.
 unfold valid64 in W. unfold shape, enabled. unfold gate in Ty.
 change (TE.vtyp x te = match E.type_of_fexpr (body f) te, E.type_of_fexpr (mux_rhs o) te with
 | Fuint a,Fuint b=>Fuint(maxn a b)|Fsint a,Fsint b=>Fsint(maxn a b)|_,_=>TE.deftyp end) in Ty.
 rewrite W in Ty V.
 destruct o as [n|].
 - change (E.type_of_fexpr (mux_rhs (Some n)) te=Fuint 64) in B.
   rewrite B in Ty V. rewrite Ty T.fit_uint_low in V.
   split; first exact Ty. rewrite Nat.max_id subnn !zext0 in V. exact V.
 - cbn [mux_rhs blank num E.type_of_fexpr] in V. rewrite Ty T.fit_uint_low in V. split; first exact Ty. rewrite (Nat.max_l 64 1 ltac:(lia)) subnn zext0 in V. exact V.
Qed.
Theorem decode adr xs :
 TE.vtyp adr te=Fuint 12 -> size (Store.acc adr s) = 12 ->
 all small xs -> (forall st,List.In st (circuit adr xs) -> List.In st lo_module_0_stmts) -> List.Forall (fun r=>valid64 te (body (data r))) xs ->
 trailing te (start xs) /\ arm_val s (start xs)=pick s (lookup (Store.acc adr s) xs).
Proof.
 move=> A B. induction xs as [|r rs IH]; first by split.
 move/andP=> [Key Tail] Mem Types.
 have Eq:branch adr (tag r) (decision r) by split; [exact Key | apply Mem; by left].
 have Gate:hit (driver r) (gate (ref (decision r)) (body (data r)) (mux_rhs (start rs))).
 { apply Mem. right. by left. }
 have [W Data]:=IH Tail ltac:(move=>st M;apply Mem;do 2 right;exact M) (List.Forall_inv_tail Types).
 have [Width V]:=mux _ _ _ _ Gate (List.Forall_inv Types) W.
 have E:=cmp _ _ _ Eq A B.
 split; first exact Width.
 cbn [start arm_val lookup]. rewrite V E Data /predicate.
 case: (_ == _); first reflexivity. apply low_pick.
Qed.
End Runtime.
Print Assumptions decode.
End FixedCSRBank.
