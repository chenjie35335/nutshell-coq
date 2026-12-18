From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
Module RFArithmetic.
(* ReferenceRFBitwiseBindings and ReferenceRFBitwiseData generalized to
   capture the tail of add/sub and both unsigned product slices. *)
Inductive operation := XorOp | OrOp | AndOp | AddOp | SubOp | MulLo | MulHi.
Definition primitive o := match o with
 | XorOp => Bxor | OrOp => Bor | AndOp => Band | AddOp => Badd | SubOp => Bsub | _ => Bmul end.
Definition width_of o := match o with
 | XorOp | OrOp | AndOp => 64 | AddOp | SubOp => 65 | _ => 128 end.
Definition slice o := match o with
 | AddOp | SubOp => Some (Utail 1)
 | MulLo => Some (Uextr 63 0) | MulHi => Some (Uextr 127 64) | _ => None end.
Record descriptor := Family { op:operation; out:VarOrder.T; leaf:VarOrder.T; product:VarOrder.T;
 left_alias:VarOrder.T; right_alias:VarOrder.T; left:VarOrder.T; right:VarOrder.T }.
Definition families := [::Family MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num;
 Family MulLo 52053%num 52052%num 52054%num 52056%num 52055%num 30773%num 50550%num;
 Family SubOp 54093%num 54092%num 54094%num 54096%num 54095%num 54098%num 54097%num;
 Family XorOp 54279%num 54278%num 54278%num 54281%num 54280%num 54283%num 54282%num;
 Family OrOp 54464%num 54463%num 54463%num 54466%num 54465%num 54468%num 54467%num;
 Family AndOp 54647%num 54646%num 54646%num 54649%num 54648%num 54651%num 54650%num;
 Family AddOp 54827%num 54826%num 54828%num 54830%num 54829%num 52566%num 50550%num;
 Family AndOp 55059%num 55058%num 55058%num 55060%num 52564%num 55061%num 74839%num;
 Family AddOp 55634%num 55633%num 55635%num 19282%num 55636%num 11596%num 55636%num;
 Family AddOp 55672%num 55672%num 55674%num 19282%num 55675%num 11596%num 55675%num;
 Family AddOp 55807%num 55806%num 55808%num 55810%num 55809%num 52566%num 55809%num;
 Family AndOp 60018%num 60017%num 60017%num 60020%num 60019%num 30773%num 50550%num;
 Family OrOp 60135%num 60134%num 60134%num 60137%num 60136%num 30773%num 50550%num;
 Family XorOp 60490%num 60489%num 60489%num 60492%num 60491%num 30773%num 50550%num;
 Family SubOp 60963%num 60962%num 60964%num 60966%num 60965%num 30773%num 50550%num;
 Family AddOp 61080%num 61079%num 61081%num 61083%num 61082%num 30773%num 50550%num;
 Family AndOp 61535%num 61534%num 61534%num 61536%num 52564%num 30773%num 74839%num;
 Family OrOp 61647%num 61646%num 61646%num 61648%num 52564%num 30773%num 74839%num;
 Family XorOp 61759%num 61758%num 61758%num 61760%num 52564%num 30773%num 74839%num;
 Family AddOp 62099%num 62098%num 62100%num 62101%num 52564%num 30773%num 74839%num;
 Family AddOp 65441%num 65440%num 65442%num 52564%num 19147%num 74839%num 11602%num].
Definition alias (a b:VarOrder.T) :=
 if a == b then [::] else [::@Snode VarOrder.T a (@Eref VarOrder.T b)].
Definition binary f := @Eprim_binop VarOrder.T (primitive (op f))
 (@Eref VarOrder.T (left_alias f)) (@Eref VarOrder.T (right_alias f)).
Definition last_layer f := if slice (op f) is Some o then
 [::@Snode VarOrder.T (leaf f) (@Eprim_unop VarOrder.T o (@Eref VarOrder.T (product f)))] else [::].
Definition statements f :=
 [::@Snode VarOrder.T (product f) (binary f)] ++ last_layer f ++
 alias (out f) (leaf f) ++ alias (left_alias f) (left f) ++ alias (right_alias f) (right f).
Definition targets f := [::left f;right f].
Definition targets64 := flatten (map targets families).
Lemma types64 : check_type_targets targets64 (Fuint 64) inferred.
Proof. vm_compute. reflexivity. Qed.
Lemma well_formed : all (fun f =>
 all (check_node dictionary) (statements f) &&
 (if slice (op f) is Some _ then true else leaf f == product f) &&
 (out f \in map row_data writes)) families.
Proof. vm_compute. reflexivity. Qed.
Definition operand a b s :=
 if a == b then Store.acc b s else C.fit (Fuint 64) (Store.acc b s).
Definition calculate o x y :=
 C.fit (Fuint (width_of o)) (L.ebinop_op (primitive o) (Fuint 64) (Fuint 64) x y).
Definition evaluate o x y :=
 let whole := calculate o x y in
 if slice o is Some u then C.fit (Fuint 64) (L.eunop_op u (Fuint (width_of o)) whole)
 else whole.
Definition expression f s := evaluate (op f)
 (operand (left_alias f) (left f) s) (operand (right_alias f) (right f) s).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp lanes dictionary writes families.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation eqns := (List.Forall (P.node_equation choices phase [::] te s)).
Lemma reference_value a b : eqns (alias a b) -> TE.vtyp b te = Fuint 64 ->
 TE.vtyp a te = Fuint 64 /\ Store.acc a s = operand a b s.
Proof.
 rewrite /alias /operand. case: (a == b) /eqP => [->|_]; first by intros;split.
 move=> H T. have [Ty V] := P.node_legacy choices phase [::] te s _ _ (List.Forall_inv H) Logic.eq_refl.
 cbn [L.type_of_fexpr] in Ty,V. rewrite T in Ty,V. rewrite P.value_ref in V. exact (conj Ty V).
Qed.
Lemma binary_value f : eqns [::@Snode VarOrder.T (product f) (binary f)] ->
 TE.vtyp (left_alias f) te = Fuint 64 -> TE.vtyp (right_alias f) te = Fuint 64 ->
 TE.vtyp (product f) te = Fuint (width_of (op f)) /\
 Store.acc (product f) s = calculate (op f) (Store.acc (left_alias f) s) (Store.acc (right_alias f) s).
Proof.
 move=> H Left Right.
 have [T V] := P.node_legacy choices phase [::] te s (product f) (binary f) (List.Forall_inv H) Logic.eq_refl.
 rewrite /binary in T,V. rewrite LoExpressionFacts.value_binary in V.
 cbn [L.type_of_fexpr] in T,V. rewrite Left Right in T,V. rewrite !P.value_ref in V.
 destruct (op f); exact (conj T V).
Qed.
Lemma slice_value o a b x :
 (if slice o is Some _ then true else a == b) ->
 eqns (if slice o is Some u then [::@Snode VarOrder.T a (@Eprim_unop VarOrder.T u (@Eref VarOrder.T b))] else [::]) ->
 TE.vtyp b te = Fuint (width_of o) -> Store.acc b s = x ->
 TE.vtyp a te = Fuint 64 /\ Store.acc a s =
 (if slice o is Some u then C.fit (Fuint 64) (L.eunop_op u (Fuint (width_of o)) x) else x).
Proof.
 destruct o; cbn [slice width_of].
 all: try (move/eqP=> -> _ T V; exact (conj T V)).
 all: move=> _ H Tb <-;
 have [Ta Va] := P.node_legacy choices phase [::] te s _ _ (List.Forall_inv H) Logic.eq_refl;
 cbn [L.type_of_fexpr] in Ta,Va; rewrite ?Tb in Ta,Va; exact (conj Ta Va).
Qed.
Theorem actual_data f : List.In f families ->
 low 64 (Store.acc (out f) s) = low 64 (expression f s).
Proof.
 move=> In.
 have /andP [/andP [Ok Shape] _] := N.all_list_member _ _ _ _ well_formed In.
 have All := equations snap (statements f) Ok.
 unfold statements in All.
 apply List.Forall_app in All as [B All].
 apply List.Forall_app in All as [U All].
 apply List.Forall_app in All as [O All].
 apply List.Forall_app in All as [Lhs Rhs].
 have Typed id : List.In id (targets f) -> TE.vtyp id te = Fuint 64.
 { move=> M. apply (inherited_types snap _ _ types64 id). unfold targets64.
   apply List.in_concat. exists (targets f). split; last exact M. exact (List.in_map targets families f In). }
 have [TL VL] := reference_value _ _ Lhs (Typed _ (or_introl Logic.eq_refl)).
 have [TR VR] := reference_value _ _ Rhs (Typed _ (or_intror (or_introl Logic.eq_refl))).
 have [Tb Vb] := binary_value f B TL TR.
 rewrite VL VR in Vb.
 have [Tu Vu] := slice_value (op f) (leaf f) (product f) _ Shape U Tb Vb.
 have [_ Vo] := reference_value _ _ O Tu.
 rewrite Vo /operand Vu /expression /evaluate.
 case: (out f == leaf f); first reflexivity.
 by rewrite -!P.fit_uint_low P.fit_idempotent.
Qed.
End Runtime.
End RFArithmetic.
Print Assumptions RFArithmetic.actual_data.
