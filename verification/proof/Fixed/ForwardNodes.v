From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
(* The index maps a variable to its full statement. Every successful
   probe is justified by membership in the generated statement list. *)
Module ForwardNodes.
Definition insert (m:S.M.t C.stmt) (x:C.stmt) :=
 match x with Snode v _ => S.M.add (KeyTrie.index v) x m | _ => m end.
Definition dictionary := List.fold_left insert lo_module_0_stmts (S.M.empty C.stmt).
Definition check_node (m:S.M.t C.stmt) (x:C.stmt) :=
 match x with
 | Snode v e => match S.M.find (KeyTrie.index v) m with
   | Some (Snode w f) => (v == w) && (e == f)
   | _ => false end
 | _ => false end.
Lemma original_hit key ss m x :
 S.M.find key (List.fold_left insert ss m) = Some x ->
 List.In x ss \/ S.M.find key m = Some x.
Proof.
 elim: ss m => [|st tail IH] m; first by right.
 move=> H. have [Found|Hit] := IH _ H; first by left; right.
 destruct st as [|v t|reg|mem|inst|v e|v e|v|c l r|clk en ret]; try by right; exact Hit.
 cbn [insert] in Hit.
 destruct (Pos.eq_dec (KeyTrie.index v) key) as [Eq|Diff].
 - rewrite Eq S.M.gss in Hit. left. left. exact (Some_inj Hit).
 - right. rewrite S.M.gso in Hit; [exact Hit|congruence].
Qed.
Lemma present_in ss st : check_node (List.fold_left insert ss (S.M.empty C.stmt)) st -> List.In st ss.
Proof.
 destruct st as [|v t|reg|mem|inst|v e|v e|v|c l r|clk en ret]; try discriminate.
 unfold check_node. case E: (S.M.find (KeyTrie.index v) (List.fold_left insert ss (S.M.empty C.stmt))) => [node|]; last discriminate.
 destruct node as [|w t|reg|mem|inst|w f|w f|w|c l r|clk en ret]; try discriminate.
 move/andP => [/eqP -> /eqP ->].
 have [In|Bad] := original_hit (KeyTrie.index v) ss (S.M.empty C.stmt) (@Snode VarOrder.T w f) E; first exact In.
 rewrite S.M.gempty in Bad. discriminate.
Qed.
Definition find_member st : check_node dictionary st -> List.In st lo_module_0_stmts := present_in lo_module_0_stmts st.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).

Lemma equations xs : all (check_node dictionary) xs ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::] te s) xs.
Proof.
 move=> Ok. apply List.Forall_forall. move=> st Member.
 have H := N.all_list_member _ _ _ _ Ok Member.
 have Actual := find_member st H.
 destruct st; try discriminate H. exact (S.nodes snap _ _ Actual).
Qed.
End Runtime.
End ForwardNodes.
Import ForwardNodes.
Module CSRRead.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module E := LoFirrtl.
Definition id := VarOrder.T.
Definition expr := fexpr VarOrder.T.
Definition ref := @Eref VarOrder.T.
Definition num (w:nat) := @Econst VarOrder.T (Fuint w).
Definition gate := @Emux VarOrder.T.
Definition bin := @Eprim_binop VarOrder.T.
Definition hit x (e:expr) := check_node dictionary (@Snode VarOrder.T x e).
Definition blank := num 1 [::false].
Definition zeros64 := zeros 64.
Definition target (b:bits) := zext (12-size b) b.
Definition comp adr b := bin (Bcomp Beq) (num (size b) b) (ref adr).
Definition branch adr b c := (size b <= 12) && hit c (comp adr b).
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
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table.
Section Step.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma read x e : hit x e -> T.F.invalid_free e = true ->
 TE.vtyp x te = E.type_of_fexpr e te /\
 Store.acc x s = C.fit (E.type_of_fexpr e te) (C.value e s te).
Proof. move=> H. exact (T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ H))). Qed.
Lemma cmp adr b c : branch adr b c ->
 TE.vtyp adr te = Fuint 12 -> size (Store.acc adr s) = 12 ->
 enabled s c = predicate s adr b.
Proof.
 move/andP=> [Bound Hit] Ty Sz.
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
Lemma binary64 op x a b :
 (op=Band \/ op=Bor) -> hit x (bin op (ref a) (ref b)) ->
 shape te a -> shape te b ->
 shape te x /\ Store.acc x s = low 64 (E.ebinop_op op (Fuint 64) (Fuint 64) (Store.acc a s) (Store.acc b s)).
Proof.
 move=> Cases H A B. have [Ty V] := read _ _ H Logic.eq_refl.
 unfold shape in *. rewrite -Ty /bin LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [ref E.type_of_fexpr] in V. rewrite A B in V.
 have Width:TE.vtyp x te = Fuint 64 by destruct Cases as [EA|EA]; subst op; cbn [bin ref E.type_of_fexpr] in Ty; rewrite A B in Ty; exact Ty.
 split; first exact Width. rewrite Width T.fit_uint_low in V. exact V.
Qed.
End Step.
End CSRRead.
Module ForwardAliases.
Import CSRRead.
Lemma trim b : low 64 (low 64 b) = low 64 b.
Proof. by rewrite -!T.fit_uint_low T.fit_idempotent. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma alias x y : hit x (ref y) -> shape te y ->
 shape te x /\ Store.acc x s=low 64 (Store.acc y s).
Proof.
 move=> H W. have [Ty V]:=read snap _ _ H Logic.eq_refl.
 unfold shape in *. cbn [ref E.type_of_fexpr] in Ty,V.
 by rewrite W in Ty V; rewrite T.fit_uint_low T.value_ref in V.
Qed.
End Runtime.
End ForwardAliases.
Module ForwardRegister.
Definition bank i := N.of_nat (81181 - 3*i).
End ForwardRegister.
