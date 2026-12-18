From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRFormat.
Module RFCSRImmediate.
Import CSRRead RFCSRFormat.
Lemma n85702 p : hit (pick p 85702%num 84317%num) (@Eprim_unop VarOrder.T (Uextr 31 20) (ref (pick p 83840%num 83795%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85705 p : hit (pick p 85705%num 84320%num) (@Eprim_unop VarOrder.T (Uextr 11 11) (ref (pick p 85702%num 84317%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85704 p : hit (pick p 85704%num 84319%num) (@Eprim_unop VarOrder.T (Uextr 0 0) (ref (pick p 85705%num 84320%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n86101 p : hit (pick p 86101%num 84716%num) (@Eprim_unop VarOrder.T (Uextr 1 0) (ref (pick p 83840%num 83795%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85703 p : hit (pick p 85703%num 84318%num) (gate (ref (pick p 85704%num 84319%num)) (num 52 (nseq 52 true)) (num 52 (nseq 52 false))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85661 p : hit (pick p 85661%num 84276%num) (bin Bcat (ref (pick p 85703%num 84318%num)) (ref (pick p 85702%num 84317%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85461 p : hit (pick p 85461%num 84076%num) (bin (Bcomp Bneq) (ref (pick p 86101%num 84716%num)) (num 2 [::true;true])).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85650 p : hit (pick p 85650%num 84265%num) (gate (ref (pick p 85662%num 84277%num)) (ref (pick p 85661%num 84276%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85649 p : hit (pick p 85649%num 84264%num) (gate (ref (pick p 85660%num 84275%num)) (ref (pick p 85659%num 84274%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85647 p : hit (pick p 85647%num 84262%num) (gate (ref (pick p 85658%num 84273%num)) (ref (pick p 85657%num 84272%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85645 p : hit (pick p 85645%num 84260%num) (gate (ref (pick p 85656%num 84271%num)) (ref (pick p 85655%num 84270%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85643 p : hit (pick p 85643%num 84258%num) (gate (ref (pick p 85654%num 84269%num)) (ref (pick p 85653%num 84268%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85641 p : hit (pick p 85641%num 84256%num) (gate (ref (pick p 85652%num 84267%num)) (ref (pick p 85651%num 84266%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85356 p : hit (pick p 85356%num 83970%num) (gate (ref (pick p 85708%num 84323%num)) (ref (pick p 85707%num 84322%num)) blank).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85648 p : hit (pick p 85648%num 84263%num) (bin Bor (ref (pick p 85650%num 84265%num)) (ref (pick p 85649%num 84264%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85646 p : hit (pick p 85646%num 84261%num) (bin Bor (ref (pick p 85648%num 84263%num)) (ref (pick p 85647%num 84262%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85644 p : hit (pick p 85644%num 84259%num) (bin Bor (ref (pick p 85646%num 84261%num)) (ref (pick p 85645%num 84260%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85642 p : hit (pick p 85642%num 84257%num) (bin Bor (ref (pick p 85644%num 84259%num)) (ref (pick p 85643%num 84258%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85462 p : hit (pick p 85462%num 84077%num) (bin Bor (ref (pick p 85642%num 84257%num)) (ref (pick p 85641%num 84256%num))).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85459 p : hit (pick p 85459%num 84074%num) (ref (pick p 85462%num 84077%num)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma n85350 p : hit (pick p 85350%num 83964%num) (gate (ref (pick p 85461%num 84076%num)) (ref (pick p 85460%num 84075%num)) (ref (pick p 85459%num 84074%num))).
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
Lemma payload p : shape te (pick p 85661%num 84276%num) /\
 Store.acc (pick p 85661%num 84276%num) s=sext 52 (extract 31 20 (Store.acc (pick p 83840%num 83795%num) s)).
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
 have Hi:size (Store.acc (pick p 85703%num 84318%num) s) = 52 by rewrite VH;case:(~~ is_zero _); apply size_nseq.
 have Lo:size (Store.acc (pick p 85702%num 84317%num) s) = 12 by rewrite V85702 size_extract.
 have [Type0 Value]:=P.cat_node choices phase [::] te s (pick p 85661%num 84276%num)
   (ref (pick p 85703%num 84318%num)) (ref (pick p 85702%num 84317%num)) 52 12 _ _ Logic.eq_refl Logic.eq_refl
   TH T85702 (T.value_ref _ _ _) (T.value_ref _ _ _) Hi Lo E85661.
 split; first exact Type0. rewrite Value VH V85704 V85705 (expand _ Lo). by rewrite V85702.
Qed.
Lemma fields p : Store.acc (pick p 85415%num 84030%num) s=from_nat 4 4 ->
 Store.acc (pick p 85360%num 83974%num) s=[::true] /\ Store.acc (pick p 85356%num 83970%num) s=zeros 5.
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
Lemma normal p : Store.acc (pick p 85415%num 84030%num) s=from_nat 4 4 ->
 shape te (pick p 85459%num 84074%num) /\
 Store.acc (pick p 85459%num 84074%num) s=sext 52 (extract 31 20 (Store.acc (pick p 83840%num 83795%num) s)).
Proof.
 move=> Kind. have [Ty Val]:=payload p.
 have [W85650 V85650]:=mux snap _ _ (Wire (pick p 85661%num 84276%num)) None (n85650 p) Ty Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85662 p)) in V85650.
 have [W85649 V85649]:=mux snap _ _ (Wire (pick p 85659%num 84274%num)) None (n85649 p) (types snap _ _ (t85659 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85660 p)) in V85649.
 change (Store.acc (pick p 85649%num 84264%num) s=zeros64) in V85649.
 have [W85647 V85647]:=mux snap _ _ (Wire (pick p 85657%num 84272%num)) None (n85647 p) (types snap _ _ (t85657 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85658 p)) in V85647.
 change (Store.acc (pick p 85647%num 84262%num) s=zeros64) in V85647.
 have [W85645 V85645]:=mux snap _ _ (Wire (pick p 85655%num 84270%num)) None (n85645 p) (types snap _ _ (t85655 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85656 p)) in V85645.
 change (Store.acc (pick p 85645%num 84260%num) s=zeros64) in V85645.
 have [W85643 V85643]:=mux snap _ _ (Wire (pick p 85653%num 84268%num)) None (n85643 p) (types snap _ _ (t85653 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85654 p)) in V85643.
 change (Store.acc (pick p 85643%num 84258%num) s=zeros64) in V85643.
 have [W85641 V85641]:=mux snap _ _ (Wire (pick p 85651%num 84266%num)) None (n85641 p) (types snap _ _ (t85651 p)) Logic.I.
 rewrite /enabled (use snap p _ _ Kind (c85652 p)) in V85641.
 change (Store.acc (pick p 85641%num 84256%num) s=zeros64) in V85641.
 have Sz:size (Store.acc (pick p 85650%num 84265%num) s) = 64 by rewrite V85650 size_low.
 have [W85648 V85648]:=joined _ _ _ (n85648 p) W85650 W85649 V85649 Sz.
 have [W85646 V85646]:=joined _ _ _ (n85646 p) W85648 W85647 V85647 ltac:(by rewrite V85648).
 have [W85644 V85644]:=joined _ _ _ (n85644 p) W85646 W85645 V85645 ltac:(by rewrite V85646 V85648).
 have [W85642 V85642]:=joined _ _ _ (n85642 p) W85644 W85643 V85643 ltac:(by rewrite V85644 V85646 V85648).
 have [W85462 V85462]:=joined _ _ _ (n85462 p) W85642 W85641 V85641 ltac:(by rewrite V85642 V85644 V85646 V85648).
 have [T0 V0]:=read snap _ _ (n85459 p) Logic.eq_refl.
 change (TE.vtyp (pick p 85459%num 84074%num) te=TE.vtyp (pick p 85462%num 84077%num) te) in T0.
 have W: E.type_of_fexpr (ref (pick p 85462%num 84077%num)) te=Fuint 64:=W85462.
 split; first exact (Logic.eq_trans T0 W85462).
 rewrite W T.value_ref in V0.
 change (Store.acc (pick p 85650%num 84265%num) s=low 64 (Store.acc (pick p 85661%num 84276%num) s)) in V85650.
 rewrite V0 V85462 V85642 V85644 V85646 V85648 V85650 Val -T.fit_uint_low T.fit_idempotent.
 apply T.fit_at_width. by rewrite size_sext size_extract.
Qed.
Lemma immediate p : Store.acc (pick p 85415%num 84030%num) s=from_nat 4 4 ->
 extract 1 0 (Store.acc (pick p 83840%num 83795%num) s)=[::true;true] ->
 Store.acc (pick p 85350%num 83964%num) s=sext 52 (extract 31 20 (Store.acc (pick p 83840%num 83795%num) s)).
Proof.
 move=> Kind Bits.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ (n86101 p))).
 have [_ V2]:=read snap _ _ (n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 change (Store.acc (pick p 85461%num 84076%num) s=[::false]) in V2.
 have [W V]:=normal p Kind.
 have [_ R]:=mux snap _ _ (Wire (pick p 85460%num 84075%num)) (Some (pick p 85459%num 84074%num)) (n85350 p)
  (types snap _ _ (t85460 p)) W.
 rewrite /enabled V2 in R.
 change (Store.acc (pick p 85350%num 83964%num) s=low 64 (Store.acc (pick p 85459%num 84074%num) s)) in R.
 rewrite R V -T.fit_uint_low. apply T.fit_at_width. by rewrite size_sext size_extract.
Qed.
End Runtime.
Print Assumptions fields.
Print Assumptions immediate.
End RFCSRImmediate.
