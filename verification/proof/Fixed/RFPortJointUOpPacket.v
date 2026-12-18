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
From NutFixed Require Import RFPortJointBits RFPortJointPacket RFPortJointSelect RFPortJointFormat RFPortJointUOpKind.
From NutFixed Require Import RFPortJointUOpFields RFPortCSRInputs.
Module RFJointUOpPacket.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFCSRFormat RFForwardDecode RFJointUOpFields.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls control path5.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma adjust out: extract 6 0 (Store.acc 83858%num s)=RFJointUOpKind.opcode out ->
 Store.acc 85456%num s=[:: ~~RFJointUOpKind.pc out].
Proof.
 move=> Enc. have [A [X _]]:=RFJointBits.raw snap 85457%num 83858%num 6 0 m85457.
 have [_ V1]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85456)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in V1.
 cbn [E.type_of_fexpr] in V1. rewrite A X Enc in V1.
 rewrite V1 /RFJointUOpKind.opcode. by case:(RFJointUOpKind.pc out).
Qed.
Theorem packet out:Store.acc 85433%num s=from_nat 4 6 ->
 extract 6 0 (Store.acc 83858%num s)=RFJointUOpKind.opcode out ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::RFJointUOpKind.pc out] /\
 C.fit (Fuint 5) (Store.acc 3345%num s)=zeros 5 /\
 C.fit (Fuint 1) (Store.acc 3348%num s)=[::true] /\
 C.fit (Fuint 5) (Store.acc 3344%num s)=zeros 5 /\ RFJointPacket.path true RFJointFormat.Upper s.
Proof.
 move=> Kind Bits.
 have Facts:V.frontier_facts te s (initial true).
 { constructor;first exact (conj (types snap _ _ (t85415 true)) Kind). constructor. }
 have Eq:=equations snap _ (RFForwardDecode.actual true).
 have /andP [X Y]:=regctrl true.
 have [TK K]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] te s Facts Eq X.
 have Z:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Y.
 have [_ S1]:=read snap _ _ (n85361 true) Logic.eq_refl.
 have [TR R1]:=P.extract_node _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (ForwardNodes.find_member _ (n85718 true))).
 have [TT T0]:=read snap _ _ (n85453 true) Logic.eq_refl.
 have [_ A1]:=read snap _ _ (n85357 true) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in A1.
 rewrite /gate T.value_mux !T.value_ref in T0.
 cbn [ref gate num E.type_of_fexpr] in S1,TT,T0,A1.
 rewrite TK K in S1.
 rewrite (alternative snap true) TR in TT T0.
 rewrite TT in A1. rewrite Z in A1.
 have Ctl:=adjust out Bits.
 change (Store.acc (pick true 85456%num 84071%num) s=[:: ~~RFJointUOpKind.pc out]) in Ctl.
 rewrite Ctl in S1.
 have L:=useU snap _ _ Kind (kind2 true).
 have [_ J]:=read snap _ _ (RFCSRImmediate.n85356 true) Logic.eq_refl.
 rewrite /gate T.value_mux T.value_ref (useU snap _ _ Kind (select2 true)) in J.
 cbn [ref E.type_of_fexpr blank num] in J. rewrite (types snap _ _ (t85707 true)) in J.
 have R:=path_value snap _ _ _ _ (RFCSRInputs.rkind true).
 have A:=path_value snap _ _ _ _ (RFCSRInputs.rsource true).
 change (Store.acc 3348%num s=C.fit (Fuint 1) (Store.acc 85378%num s)) in R.
 change (Store.acc 3344%num s=C.fit (Fuint 5) (Store.acc 85374%num s)) in A.
 change (Store.acc 85378%num s=[::true]) in L.
 have D:Store.acc 85374%num s=zeros 5:=J.
 have G:Store.acc 3349%num s=C.fit (Fuint 1) (Store.acc (pick true 85379%num 83993%num) s):=path_value snap _ _ _ _ (kind true).
 have I:Store.acc 3345%num s=C.fit (Fuint 5) (Store.acc (pick true 85375%num 83989%num) s):=path_value snap _ _ _ _ (index true).
 rewrite G I S1 A1 R A L D. split;first by case:(RFJointUOpKind.pc out).
 split;first reflexivity. split;first reflexivity. split;first reflexivity.
 exact (RFJointUOpFields.path snap out Kind Bits).
Qed.
End Runtime.
Print Assumptions packet.
End RFJointUOpPacket.
