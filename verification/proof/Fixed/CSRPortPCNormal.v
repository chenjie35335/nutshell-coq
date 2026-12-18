From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutProof Require ValueFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate.
Module CSRPortPCNormal.
Import CSRRead RFCSRFormat RFCSRImmediate.
Definition seed_kind p k := [::((pick p 85433%num 84048%num),(Fuint 4,from_nat 4 k))].
Lemma k1c85662 p : F.check_value_target (pick p 85680%num 84295%num) [::false] (F.run_value_flow (seed_kind p 1) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k1c85660 p : F.check_value_target (pick p 85678%num 84293%num) [::false] (F.run_value_flow (seed_kind p 1) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k1c85658 p : F.check_value_target (pick p 85676%num 84291%num) [::false] (F.run_value_flow (seed_kind p 1) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k1c85656 p : F.check_value_target (pick p 85674%num 84289%num) [::true] (F.run_value_flow (seed_kind p 1) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k1c85654 p : F.check_value_target (pick p 85672%num 84287%num) [::false] (F.run_value_flow (seed_kind p 1) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k1c85652 p : F.check_value_target (pick p 85670%num 84285%num) [::false] (F.run_value_flow (seed_kind p 1) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k7c85662 p : F.check_value_target (pick p 85680%num 84295%num) [::false] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k7c85660 p : F.check_value_target (pick p 85678%num 84293%num) [::false] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k7c85658 p : F.check_value_target (pick p 85676%num 84291%num) [::false] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k7c85656 p : F.check_value_target (pick p 85674%num 84289%num) [::false] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k7c85654 p : F.check_value_target (pick p 85672%num 84287%num) [::false] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma k7c85652 p : F.check_value_target (pick p 85670%num 84285%num) [::true] (F.run_value_flow (seed_kind p 7) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma fire p k x b :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 k ->
 F.check_value_target x [::b] (F.run_value_flow (seed_kind p k) (control p)) ->
 Store.acc x s=[::b].
Proof.
 move=> Kind Cert.
 have Facts:F.frontier_facts te s (seed_kind p k).
 { constructor; first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 exact (F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ (valid p)) Cert).
Qed.
Lemma other x a b : hit x (bin Bor (ref a) (ref b)) ->
 shape te a -> shape te b -> Store.acc a s=zeros64 -> size (Store.acc b s) = 64 ->
 shape te x /\ Store.acc x s=Store.acc b s.
Proof.
 move=> H A B Z Sz. have [W V]:=binary64 snap Bor _ _ _ (or_intror Logic.eq_refl) H A B.
 split; first exact W. rewrite V Z. cbn [E.ebinop_op]. rewrite maxnn subnn !zext0.
 have Eq:orB zeros64 (Store.acc b s)=Store.acc b s by rewrite /zeros64 -Sz or0B.
 by rewrite Eq -T.fit_uint_low (T.fit_at_width _ _ Sz).
Qed.
Lemma normal1 p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 1 ->
 shape te (pick p 85477%num 84092%num) /\
 Store.acc (pick p 85477%num 84092%num) s=low 64 (Store.acc (pick p 85673%num 84288%num) s).
Proof.
 move=> Kind. have [Ty Val]:=payload snap p.
 have [W85650 V85650]:=mux snap _ _ (Wire (pick p 85679%num 84294%num)) None (n85650 p) Ty Logic.I.
 rewrite /enabled (fire p 1 _ _ Kind (k1c85662 p)) in V85650.
 change (Store.acc (pick p 85668%num 84283%num) s=zeros64) in V85650.
 have [W85649 V85649]:=mux snap _ _ (Wire (pick p 85677%num 84292%num)) None (n85649 p) (types snap _ _ (t85659 p)) Logic.I.
 rewrite /enabled (fire p 1 _ _ Kind (k1c85660 p)) in V85649.
 change (Store.acc (pick p 85667%num 84282%num) s=zeros64) in V85649.
 have [W85647 V85647]:=mux snap _ _ (Wire (pick p 85675%num 84290%num)) None (n85647 p) (types snap _ _ (t85657 p)) Logic.I.
 rewrite /enabled (fire p 1 _ _ Kind (k1c85658 p)) in V85647.
 change (Store.acc (pick p 85665%num 84280%num) s=zeros64) in V85647.
 have [W85645 V85645]:=mux snap _ _ (Wire (pick p 85673%num 84288%num)) None (n85645 p) (types snap _ _ (t85655 p)) Logic.I.
 rewrite /enabled (fire p 1 _ _ Kind (k1c85656 p)) in V85645.
 change (Store.acc (pick p 85663%num 84278%num) s=low 64 (Store.acc (pick p 85673%num 84288%num) s)) in V85645.
 have [W85643 V85643]:=mux snap _ _ (Wire (pick p 85671%num 84286%num)) None (n85643 p) (types snap _ _ (t85653 p)) Logic.I.
 rewrite /enabled (fire p 1 _ _ Kind (k1c85654 p)) in V85643.
 change (Store.acc (pick p 85661%num 84276%num) s=zeros64) in V85643.
 have [W85641 V85641]:=mux snap _ _ (Wire (pick p 85669%num 84284%num)) None (n85641 p) (types snap _ _ (t85651 p)) Logic.I.
 rewrite /enabled (fire p 1 _ _ Kind (k1c85652 p)) in V85641.
 change (Store.acc (pick p 85659%num 84274%num) s=zeros64) in V85641.
 have [W85648 V85648]:=joined snap _ _ _ (n85648 p) W85650 W85649 V85649 ltac:(by rewrite V85650 ?size_low).
 have [W85646 V85646]:=joined snap _ _ _ (n85646 p) W85648 W85647 V85647 ltac:(by rewrite V85648 V85650 ?size_low).
 have [W85644 V85644]:=other _ _ _ (n85644 p) W85646 W85645 ltac:(by rewrite V85646 V85648 V85650) ltac:(by rewrite V85645 size_low).
 have [W85642 V85642]:=joined snap _ _ _ (n85642 p) W85644 W85643 V85643 ltac:(by rewrite V85644 V85645 ?size_low).
 have [W85462 V85462]:=joined snap _ _ _ (n85462 p) W85642 W85641 V85641 ltac:(by rewrite V85642 V85644 V85645 ?size_low).
 have [T0 V0]:=read snap _ _ (n85459 p) Logic.eq_refl.
 change (TE.vtyp (pick p 85477%num 84092%num) te=TE.vtyp (pick p 85480%num 84095%num) te) in T0.
 have W: E.type_of_fexpr (ref (pick p 85480%num 84095%num)) te=Fuint 64:=W85462.
 split; first exact (Logic.eq_trans T0 W85462).
 rewrite W T.value_ref in V0.
 by rewrite V0 V85462 V85642 V85644 V85645 T.fit_uint_low (low_low _ (leqnn 64)).
Qed.
Lemma immediate1 p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 1 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 85368%num 83982%num) s=low 64 (Store.acc (pick p 85673%num 84288%num) s).
Proof.
 move=> Kind Bits.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (n86101 p))).
 have [_ V2]:=read snap _ _ (n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 change (Store.acc (pick p 85479%num 84094%num) s=[::false]) in V2.
 have [W V]:=normal1 p Kind.
 have [_ R]:=mux snap _ _ (Wire (pick p 85478%num 84093%num)) (Some (pick p 85477%num 84092%num)) (n85350 p)
  (types snap _ _ (t85460 p)) W.
 rewrite /enabled V2 in R.
 change (Store.acc (pick p 85368%num 83982%num) s=low 64 (Store.acc (pick p 85477%num 84092%num) s)) in R.
 by rewrite R V (low_low _ (leqnn 64)).
Qed.
Lemma normal7 p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 7 ->
 shape te (pick p 85477%num 84092%num) /\
 Store.acc (pick p 85477%num 84092%num) s=low 64 (Store.acc (pick p 85669%num 84284%num) s).
Proof.
 move=> Kind. have [Ty Val]:=payload snap p.
 have [W85650 V85650]:=mux snap _ _ (Wire (pick p 85679%num 84294%num)) None (n85650 p) Ty Logic.I.
 rewrite /enabled (fire p 7 _ _ Kind (k7c85662 p)) in V85650.
 change (Store.acc (pick p 85668%num 84283%num) s=zeros64) in V85650.
 have [W85649 V85649]:=mux snap _ _ (Wire (pick p 85677%num 84292%num)) None (n85649 p) (types snap _ _ (t85659 p)) Logic.I.
 rewrite /enabled (fire p 7 _ _ Kind (k7c85660 p)) in V85649.
 change (Store.acc (pick p 85667%num 84282%num) s=zeros64) in V85649.
 have [W85647 V85647]:=mux snap _ _ (Wire (pick p 85675%num 84290%num)) None (n85647 p) (types snap _ _ (t85657 p)) Logic.I.
 rewrite /enabled (fire p 7 _ _ Kind (k7c85658 p)) in V85647.
 change (Store.acc (pick p 85665%num 84280%num) s=zeros64) in V85647.
 have [W85645 V85645]:=mux snap _ _ (Wire (pick p 85673%num 84288%num)) None (n85645 p) (types snap _ _ (t85655 p)) Logic.I.
 rewrite /enabled (fire p 7 _ _ Kind (k7c85656 p)) in V85645.
 change (Store.acc (pick p 85663%num 84278%num) s=zeros64) in V85645.
 have [W85643 V85643]:=mux snap _ _ (Wire (pick p 85671%num 84286%num)) None (n85643 p) (types snap _ _ (t85653 p)) Logic.I.
 rewrite /enabled (fire p 7 _ _ Kind (k7c85654 p)) in V85643.
 change (Store.acc (pick p 85661%num 84276%num) s=zeros64) in V85643.
 have [W85641 V85641]:=mux snap _ _ (Wire (pick p 85669%num 84284%num)) None (n85641 p) (types snap _ _ (t85651 p)) Logic.I.
 rewrite /enabled (fire p 7 _ _ Kind (k7c85652 p)) in V85641.
 change (Store.acc (pick p 85659%num 84274%num) s=low 64 (Store.acc (pick p 85669%num 84284%num) s)) in V85641.
 have [W85648 V85648]:=joined snap _ _ _ (n85648 p) W85650 W85649 V85649 ltac:(by rewrite V85650 ?size_low).
 have [W85646 V85646]:=joined snap _ _ _ (n85646 p) W85648 W85647 V85647 ltac:(by rewrite V85648 V85650 ?size_low).
 have [W85644 V85644]:=joined snap _ _ _ (n85644 p) W85646 W85645 V85645 ltac:(by rewrite V85646 V85648 V85650 ?size_low).
 have [W85642 V85642]:=joined snap _ _ _ (n85642 p) W85644 W85643 V85643 ltac:(by rewrite V85644 V85646 V85648 V85650 ?size_low).
 have [W85462 V85462]:=other _ _ _ (n85462 p) W85642 W85641 ltac:(by rewrite V85642 V85644 V85646 V85648 V85650) ltac:(by rewrite V85641 size_low).
 have [T0 V0]:=read snap _ _ (n85459 p) Logic.eq_refl.
 change (TE.vtyp (pick p 85477%num 84092%num) te=TE.vtyp (pick p 85480%num 84095%num) te) in T0.
 have W: E.type_of_fexpr (ref (pick p 85480%num 84095%num)) te=Fuint 64:=W85462.
 split; first exact (Logic.eq_trans T0 W85462).
 rewrite W T.value_ref in V0.
 by rewrite V0 V85462 V85641 T.fit_uint_low (low_low _ (leqnn 64)).
Qed.
Lemma immediate7 p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 7 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 85368%num 83982%num) s=low 64 (Store.acc (pick p 85669%num 84284%num) s).
Proof.
 move=> Kind Bits.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (n86101 p))).
 have [_ V2]:=read snap _ _ (n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 change (Store.acc (pick p 85479%num 84094%num) s=[::false]) in V2.
 have [W V]:=normal7 p Kind.
 have [_ R]:=mux snap _ _ (Wire (pick p 85478%num 84093%num)) (Some (pick p 85477%num 84092%num)) (n85350 p)
  (types snap _ _ (t85460 p)) W.
 rewrite /enabled V2 in R.
 change (Store.acc (pick p 85368%num 83982%num) s=low 64 (Store.acc (pick p 85477%num 84092%num) s)) in R.
 by rewrite R V (low_low _ (leqnn 64)).
Qed.
End Runtime.
Print Assumptions immediate1.
Print Assumptions immediate7.
End CSRPortPCNormal.
