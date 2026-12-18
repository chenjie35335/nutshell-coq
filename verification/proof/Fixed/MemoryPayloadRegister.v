From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutProof Require Import ValueFlowTypedTargets TypeFlowCertificates ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortCSRFormat RFPortCSRImmediate RFPortForwardDecode.
Module MemoryPayloadRegister.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFCSRFormat RFForwardDecode.
Definition initial p := [::((pick p 85433%num 84048%num),(Fuint 4,from_nat 4 2))].
Lemma regctrl p :
 VT.check_typed_value_target (pick p 85455%num 84070%num) (Fuint 1) [::false] (V.run_value_flow (initial p) (controls p)) &&
 V.check_value_target (pick p 85728%num 84343%num) [::false] (V.run_value_flow (initial p) (controls p)).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma kind2 p : V.check_value_target (pick p 85378%num 83992%num) [::false] (V.run_value_flow (initial p) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma select2 p : V.check_value_target (pick p 85726%num 84341%num) [::true] (V.run_value_flow (initial p) (control p)).
Proof. case:p;vm_compute;reflexivity. Qed.
Lemma mid p:check_type_targets [::pick p 85734%num 84349%num] (Fuint 5) result.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma normal p:hit (pick p 85733%num 84348%num) (@Eprim_unop VarOrder.T (Uextr 24 20) (ref (pick p 83858%num 83813%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma mux2 p:hit (pick p 85725%num 84340%num) (gate (ref (pick p 85479%num 84094%num)) (ref (pick p 85734%num 84349%num)) (ref (pick p 85733%num 84348%num))).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls control path5.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem left p :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 2 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 3349%num 2921%num) s=[::false] /\
 Store.acc (pick p 3345%num 2913%num) s=extract 19 15 (Store.acc (pick p 83858%num 83813%num) s).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (actual p).
 have /andP [X Y]:=regctrl p.
 have [TK K]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] te s Facts Eq X.
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Y.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 change (Store.acc (pick p 85479%num 84094%num) s=[::false]) in V2.

 have [_ S1]:=read snap _ _ (n85361 p) Logic.eq_refl.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 p))).
 have [TT T0]:=read snap _ _ (n85453 p) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 rewrite /gate T.value_mux !T.value_ref in T0.
 cbn [ref gate num E.type_of_fexpr] in S1,TT,T0,A1.
 rewrite TK K in S1.
 rewrite (alternative snap p) TR in TT T0.
 rewrite TT in A1. rewrite Z in A1.
 split.
 - rewrite (path_value snap _ _ _ _ (kind p)) S1.
   by case:(is_zero (Store.acc (pick p 85456%num 84071%num) s)).
 - rewrite (path_value snap _ _ _ _ (index p)) A1 T0 V2 R1.
   cbn -[C.fit extract]. rewrite ?zext0 !T.fit_idempotent.
   apply T.fit_at_width. by rewrite size_extract.
Qed.

Theorem right p :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 2 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::true;true] ->
 Store.acc (pick p 85378%num 83992%num) s=[::false] /\ Store.acc (pick p 85374%num 83988%num) s=extract 24 20 (Store.acc (pick p 83858%num 83813%num) s).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (RFCSRFormat.valid p).
 split;first exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq (kind2 p)).
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq (select2 p).
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 change (Store.acc (pick p 85479%num 84094%num) s=[::false]) in V2.

 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (normal p))).
 have [_ M]:=read snap _ _ (mux2 p) Logic.eq_refl.
 have [_ X]:=read snap _ _ (RFCSRImmediate.n85356 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref in M.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in X.
 cbn [ref gate num E.type_of_fexpr] in M,X.
 rewrite (types snap _ _ (mid p)) TR V2 R1 in M.
 rewrite (types snap _ _ (t85707 p)) Z M in X.
 rewrite X. cbn -[C.fit extract]. rewrite ?zext0 ?T.fit_idempotent.
 apply T.fit_at_width. by rewrite size_extract.
Qed.
Theorem compact_left p (sp:bool) :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 2 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::false;sp] ->
 Store.acc (pick p 3349%num 2921%num) s=[::false] /\
 Store.acc (pick p 3345%num 2913%num) s=C.fit (Fuint 5) (Store.acc (pick p 85737%num 84352%num) s).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (actual p).
 have /andP [X Y]:=regctrl p.
 have [TK K]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] te s Facts Eq X.
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Y.
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 have Lit:Store.acc (pick p 85479%num 84094%num) s=[::true] by destruct sp;exact V2.

 have [_ S1]:=read snap _ _ (n85361 p) Logic.eq_refl.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 p))).
 have [TT T0]:=read snap _ _ (n85453 p) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 rewrite /gate T.value_mux !T.value_ref in T0.
 cbn [ref gate num E.type_of_fexpr] in S1,TT,T0,A1.
 rewrite TK K in S1.
 rewrite (alternative snap p) TR in TT T0.
 rewrite TT in A1. rewrite Z in A1.
 split.
 - rewrite (path_value snap _ _ _ _ (kind p)) S1.
   by case:(is_zero (Store.acc (pick p 85456%num 84071%num) s)).
 - rewrite (path_value snap _ _ _ _ (index p)) A1 T0 Lit.
   cbn -[C.fit extract]. by rewrite ?zext0 !T.fit_idempotent.
Qed.
Theorem compact_right p (sp:bool) :
 Store.acc (pick p 85433%num 84048%num) s=from_nat 4 2 ->
 extract 1 0 (Store.acc (pick p 83858%num 83813%num) s)=[::false;sp] ->
 Store.acc (pick p 85378%num 83992%num) s=[::false] /\ Store.acc (pick p 85374%num 83988%num) s=C.fit (Fuint 5) (Store.acc (pick p 85734%num 84349%num) s).
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial p).
 { constructor;first exact (conj (types snap _ _ (t85415 p)) Kind). constructor. }
 have Eq:=equations snap _ (RFCSRFormat.valid p).
 split;first exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq (kind2 p)).
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq (select2 p).
 have [T1 V1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (RFCSRImmediate.n86101 p))).
 have [_ V2]:=read snap _ _ (RFCSRImmediate.n85461 p) Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref in V2.
 cbn [ref E.type_of_fexpr num] in V2. rewrite T1 V1 Bits in V2.
 have V3:Store.acc (pick p 85479%num 84094%num) s=[::true] by destruct sp;exact V2.
 clear V2. rename V3 into V2.

 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (normal p))).
 have [_ M]:=read snap _ _ (mux2 p) Logic.eq_refl.
 have [_ X]:=read snap _ _ (RFCSRImmediate.n85356 p) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref in M.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in X.
 cbn [ref gate num E.type_of_fexpr] in M,X.
 rewrite (types snap _ _ (mid p)) TR V2 R1 in M.
 rewrite (types snap _ _ (t85707 p)) Z M in X.
 rewrite X. cbn -[C.fit extract]. rewrite ?zext0 ?T.fit_idempotent.
 by [].
Qed.
End Runtime.
Definition roots:=(@left,@right,@compact_left,@compact_right).
Print Assumptions roots.
End MemoryPayloadRegister.
