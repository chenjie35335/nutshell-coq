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

From NutFixed Require Import RFPortCSRFormat.
Module RFCSRImmediate.
Import CSRRead RFCSRFormat.
Lemma n85702 p : hit (pick p 85720%num 84335%num) (@Eprim_unop VarOrder.T (Uextr 31 20) (ref (pick p 83858%num 83813%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85705 p : hit (pick p 85723%num 84338%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (ref (pick p 85720%num 84335%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85704 p : hit (pick p 85722%num 84337%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (ref (pick p 85723%num 84338%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n86101 p : hit (pick p 86119%num 84734%num) (@Eprim_unop VarOrder.T (Uextr 1 0) (ref (pick p 83858%num 83813%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85703 p : hit (pick p 85721%num 84336%num) (gate (ref (pick p 85722%num 84337%num)) (num 52 (nseq 52 true)) (num 52 (nseq 52 false))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85661 p : hit (pick p 85679%num 84294%num) (bin Bcat (ref (pick p 85721%num 84336%num)) (ref (pick p 85720%num 84335%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85461 p : hit (pick p 85479%num 84094%num) (bin (Bcomp Bneq) (ref (pick p 86119%num 84734%num)) (num 2 [::true;true])).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85650 p : hit (pick p 85668%num 84283%num) (gate (ref (pick p 85680%num 84295%num)) (ref (pick p 85679%num 84294%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85649 p : hit (pick p 85667%num 84282%num) (gate (ref (pick p 85678%num 84293%num)) (ref (pick p 85677%num 84292%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85647 p : hit (pick p 85665%num 84280%num) (gate (ref (pick p 85676%num 84291%num)) (ref (pick p 85675%num 84290%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85645 p : hit (pick p 85663%num 84278%num) (gate (ref (pick p 85674%num 84289%num)) (ref (pick p 85673%num 84288%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85643 p : hit (pick p 85661%num 84276%num) (gate (ref (pick p 85672%num 84287%num)) (ref (pick p 85671%num 84286%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85641 p : hit (pick p 85659%num 84274%num) (gate (ref (pick p 85670%num 84285%num)) (ref (pick p 85669%num 84284%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85356 p : hit (pick p 85374%num 83988%num) (gate (ref (pick p 85726%num 84341%num)) (ref (pick p 85725%num 84340%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85648 p : hit (pick p 85666%num 84281%num) (bin Bor (ref (pick p 85668%num 84283%num)) (ref (pick p 85667%num 84282%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85646 p : hit (pick p 85664%num 84279%num) (bin Bor (ref (pick p 85666%num 84281%num)) (ref (pick p 85665%num 84280%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85644 p : hit (pick p 85662%num 84277%num) (bin Bor (ref (pick p 85664%num 84279%num)) (ref (pick p 85663%num 84278%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85642 p : hit (pick p 85660%num 84275%num) (bin Bor (ref (pick p 85662%num 84277%num)) (ref (pick p 85661%num 84276%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85462 p : hit (pick p 85480%num 84095%num) (bin Bor (ref (pick p 85660%num 84275%num)) (ref (pick p 85659%num 84274%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85459 p : hit (pick p 85477%num 84092%num) (ref (pick p 85480%num 84095%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85350 p : hit (pick p 85368%num 83982%num) (gate (ref (pick p 85479%num 84094%num)) (ref (pick p 85478%num 84093%num)) (ref (pick p 85477%num 84092%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
(* Sign-bit normalization from ImmediateExtensionSemantics.primitive_extension_is_sext. *)
Lemma expand (word:bits) : size word = 12 ->
 cat word (if ~~is_zero (extract 0 0 (extract 11 11 word)) then nseq 52 true else nseq 52 false)
 = sext 52 word.
Proof.
 move=> Width. have Top:=extract_msb word. rewrite Width in Top.
 change (extract 11 11 word=[::msb word]) in Top.
 rewrite Top /sext. destruct (msb word); reflexivity.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma payload p : shape te (pick p 85679%num 84294%num) /\
 Store.acc (pick p 85679%num 84294%num) s=sext 52 (extract 31 20 (Store.acc (pick p 83858%num 83813%num) s)).
Proof.
 have E85702:=S.nodes snap _ _ (find_member _ (n85702 p)).
 have E85705:=S.nodes snap _ _ (find_member _ (n85705 p)).
 have E85704:=S.nodes snap _ _ (find_member _ (n85704 p)).
 have E85703:=S.nodes snap _ _ (find_member _ (n85703 p)).
 have E85661:=S.nodes snap _ _ (find_member _ (n85661 p)).
 have [T85702 V85702]:=P.extract_node _ _ _ _ _ _ _ _ _ E85702.
 have [T85705 V85705]:=P.extract_node _ _ _ _ _ _ _ _ _ E85705.
 have [T85704 V85704]:=P.extract_node _ _ _ _ _ _ _ _ _ E85704.
 have [TH VH]:=P.literal_mux_node _ _ _ _ _ _ _ 52 _ _ (size_nseq _ _) (size_nseq _ _) E85703.
 have Hi:size (Store.acc (pick p 85721%num 84336%num) s) = 52 by rewrite VH;case:(~~ is_zero _); apply size_nseq.
 have Lo:size (Store.acc (pick p 85720%num 84335%num) s) = 12 by rewrite V85702 size_extract.
 have [Type0 Value]:=P.cat_node choices phase [::] te s (pick p 85679%num 84294%num)
   (ref (pick p 85721%num 84336%num)) (ref (pick p 85720%num 84335%num)) 52 12 _ _ Logic.eq_refl Logic.eq_refl
   TH T85702 (T.value_ref _ _ _) (T.value_ref _ _ _) Hi Lo E85661.
 split; first exact Type0. rewrite Value VH V85704 V85705 (expand _ Lo). by rewrite V85702.
Qed.
Lemma fields p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 4 ->
 Store.acc (pick p 85378%num 83992%num) s=[::true] /\ Store.acc (pick p 85374%num 83988%num) s=zeros 5.
Proof.
 move=> Kind. split; first exact (use snap p _ _ Kind (c85360 p)).
 have [_ V]:=read snap _ _ (n85356 p) Logic.eq_refl.
 rewrite /gate T.value_mux T.value_ref (use snap p _ _ Kind (c85708 p)) in V.
 cbn [ref E.type_of_fexpr blank num] in V. rewrite (types snap _ _ (t85707 p)) in V. exact V.
Qed.
Lemma joined x a b : hit x (bin Bor (ref a) (ref b)) ->
 shape te a -> shape te b -> Store.acc b s=zeros64 -> size (Store.acc a s) = 64 ->
 shape te x /\ Store.acc x s=Store.acc a s.
Proof.
 move=> H A B Z Sz. have [W V]:=binary64 snap Bor _ _ _ (or_intror Logic.eq_refl) H A B.
 split; first exact W. rewrite V Z. cbn [E.ebinop_op]. rewrite maxnn subnn !zext0.
 have Eq:orB (Store.acc a s) zeros64=Store.acc a s by rewrite /zeros64 -Sz orB0.
 by rewrite Eq -T.fit_uint_low (T.fit_at_width _ _ Sz).
Qed.
Lemma normal p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 4 ->
 shape te (pick p 85477%num 84092%num) /\
 Store.acc (pick p 85477%num 84092%num) s=sext 52 (extract 31 20 (Store.acc (pick p 83858%num 83813%num) s)).
Proof.
 move=> Kind. have [Ty Val]:=payload p.
 have [W85650 V85650]:=mux snap _ _ (Wire (pick p 85679%num 84294%num)) None (n85650 p) Ty Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85662 p)) in V85650.
 have [W85649 V85649]:=mux snap _ _ (Wire (pick p 85677%num 84292%num)) None (n85649 p) (types snap _ _ (t85659 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85660 p)) in V85649.
 change (Store.acc (pick p 85667%num 84282%num) s=zeros64) in V85649.
 have [W85647 V85647]:=mux snap _ _ (Wire (pick p 85675%num 84290%num)) None (n85647 p) (types snap _ _ (t85657 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85658 p)) in V85647.
 change (Store.acc (pick p 85665%num 84280%num) s=zeros64) in V85647.
 have [W85645 V85645]:=mux snap _ _ (Wire (pick p 85673%num 84288%num)) None (n85645 p) (types snap _ _ (t85655 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85656 p)) in V85645.
 change (Store.acc (pick p 85663%num 84278%num) s=zeros64) in V85645.
 have [W85643 V85643]:=mux snap _ _ (Wire (pick p 85671%num 84286%num)) None (n85643 p) (types snap _ _ (t85653 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85654 p)) in V85643.
 change (Store.acc (pick p 85661%num 84276%num) s=zeros64) in V85643.
 have [W85641 V85641]:=mux snap _ _ (Wire (pick p 85669%num 84284%num)) None (n85641 p) (types snap _ _ (t85651 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85652 p)) in V85641.
 change (Store.acc (pick p 85659%num 84274%num) s=zeros64) in V85641.
 have Sz:size (Store.acc (pick p 85668%num 84283%num) s) = 64 by rewrite V85650 size_low.
 have [W85648 V85648]:=joined _ _ _ (n85648 p) W85650 W85649 V85649 Sz.
 have [W85646 V85646]:=joined _ _ _ (n85646 p) W85648 W85647 V85647 ltac:(by rewrite V85648).
 have [W85644 V85644]:=joined _ _ _ (n85644 p) W85646 W85645 V85645 ltac:(by rewrite V85646 V85648).
 have [W85642 V85642]:=joined _ _ _ (n85642 p) W85644 W85643 V85643 ltac:(by rewrite V85644 V85646 V85648).
 have [W85462 V85462]:=joined _ _ _ (n85462 p) W85642 W85641 V85641 ltac:(by rewrite V85642 V85644 V85646 V85648).
 have [T0 V0]:=read snap _ _ (n85459 p) Logic.eq_refl.
 change (TE.vtyp (pick p 85477%num 84092%num) te=TE.vtyp (pick p 85480%num 84095%num) te) in T0.
 have W: E.type_of_fexpr (ref (pick p 85480%num 84095%num)) te=Fuint 64:=W85462.
 split; first exact (Logic.eq_trans T0 W85462).
 rewrite W T.value_ref in V0.
 change (Store.acc (pick p 85668%num 84283%num) s=low 64 (Store.acc (pick p 85679%num 84294%num) s)) in V85650.
 rewrite V0 V85462 V85642 V85644 V85646 V85648 V85650 Val -T.fit_uint_low T.fit_idempotent.
 apply T.fit_at_width. by rewrite size_sext size_extract.
Qed.
Lemma immediate p : Store.acc (pick p 85433%num 84048%num) s=from_nat 4 4 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 85368%num 83982%num) s=sext 52 (extract 31 20 (Store.acc (pick p 83858%num 83813%num) s)).
Proof.
 move=> Kind Bits.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (n86101 p))).
 have [_ V2]:=read snap _ _ (n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 change (Store.acc (pick p 85479%num 84094%num) s=[::false]) in V2.
 have [W V]:=normal p Kind.
 have [_ R]:=mux snap _ _ (Wire (pick p 85478%num 84093%num)) (Some (pick p 85477%num 84092%num)) (n85350 p)
  (types snap _ _ (t85460 p)) W.
 rewrite /enabled V2 in R.
 change (Store.acc (pick p 85368%num 83982%num) s=low 64 (Store.acc (pick p 85477%num 84092%num) s)) in R.
 rewrite R V -T.fit_uint_low. apply T.fit_at_width. by rewrite size_sext size_extract.
Qed.
End Runtime.
Print Assumptions fields.
Print Assumptions immediate.
End RFCSRImmediate.
