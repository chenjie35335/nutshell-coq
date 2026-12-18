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
From NutFixed Require Import CSRPortPCPattern CSRPortPCPatternKind CSRPortPCFullKind
 CSRPortPCShortKind RFPortJointField.
Module CSRPortPCBaseKind.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes CSRRead RFCSRFormat RFForwardDecode RFJointUOpFields.
Definition seed:= [::(85433%num,(Fuint 4,from_nat 4 7))].
Lemma jump:VT.check_typed_value_target 85455%num (Fuint 1) [::true] (V.run_value_flow seed (controls true)).
Proof. vm_compute;reflexivity. Qed.
Lemma code i x:
 CSRPortPCPatternKind.CSRPortPCPatternKind.branch i=false ->
 CSRPortPCPattern.CSRPortPCPattern.matches i x ->
 extract 6 0 x<>from_nat 7 55.
Proof.
 move=> Class Mask.
 destruct i;try discriminate Class.
 - have H:CSRPortPCFullKind.CSRPortPCFullKind.matches CSRPortPCFullKind.CSRPortPCFullKind.JAL x:=Mask.
   have E:=DecoderMaskExtract.fitted_masked_match_field 6 0 64 x
    (CSRPortPCFullKind.CSRPortPCFullKind.selector CSRPortPCFullKind.CSRPortPCFullKind.JAL)
    (CSRPortPCFullKind.CSRPortPCFullKind.expected_code CSRPortPCFullKind.CSRPortPCFullKind.JAL)
    Logic.eq_refl Logic.eq_refl H.
   rewrite E. discriminate.
 have H:CSRPortPCShortKind.CSRPortPCShortKind.matches CSRPortPCShortKind.CSRPortPCShortKind.J x:=Mask.
 have E:=CSRPortPCShortKind.CSRPortPCShortKind.length _ _ H.
 move=> L. have Small:=f_equal (low 2) L.
 rewrite -(@low_as_extract 7 _ Logic.eq_refl) (low_low _ (Logic.eq_refl true:2<=7)) in Small.
 rewrite (@low_as_extract 2 _ Logic.eq_refl) E in Small. discriminate.
Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs controls control path5.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma adjust:extract 6 0 (Store.acc 83858%num s)<>from_nat 7 55 ->Store.acc 85456%num s=[::false].
Proof.
 move=> Enc. have [A [X _]]:=RFJointBits.raw snap 85457%num 83858%num 6 0 m85457.
 have [_ V1]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85456)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary T.value_ref T.value_literal in V1.
 cbn [E.type_of_fexpr] in V1. rewrite A X in V1.
 have W:size (extract 6 0 (Store.acc 83858%num s))=7 by rewrite size_extract.
 move:Enc V1 W. generalize (extract 6 0 (Store.acc 83858%num s))=>b Enc V1 W.
 do 7 (destruct b as [|? b];first discriminate W).
 destruct b;last discriminate W.
 rewrite V1. repeat match goal with a:bool|-_=>destruct a end;try reflexivity;exfalso;apply Enc;reflexivity.
Qed.
Theorem packet i:
 Store.acc 85433%num s=from_nat 4 7 ->
 CSRPortPCPatternKind.CSRPortPCPatternKind.branch i=false ->
 CSRPortPCPattern.CSRPortPCPattern.matches i (Store.acc 83858%num s) ->
 C.fit (Fuint 1) (Store.acc 3349%num s)=[::true].
Proof.
 move=> Kind Branch Mask.
 have Facts:V.frontier_facts te s seed.
 { constructor; first exact (conj (types snap _ _ (t85415 true)) Kind). constructor. }
 have Eq:=equations snap _ (RFForwardDecode.actual true).
 have [TK K]:=VT.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] te s Facts Eq jump.
 have [_ S1]:=read snap _ _ (n85361 true) Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref /blank T.value_literal in S1.
 cbn [ref gate num E.type_of_fexpr] in S1.
 change (TE.vtyp (pick true 85455%num 84070%num) te=Fuint 1) in TK.
 change (Store.acc (pick true 85455%num 84070%num) s=[::true]) in K.
 rewrite TK K in S1.
 have Ctl:=adjust (code i _ Branch Mask).
 change (Store.acc (pick true 85456%num 84071%num) s=[::false]) in Ctl.
 rewrite Ctl in S1.
 have G:Store.acc 3349%num s=C.fit (Fuint 1) (Store.acc (pick true 85379%num 83993%num) s):=path_value snap _ _ _ _ (kind true).
 by rewrite G S1.
Qed.
End Runtime.
Print Assumptions packet.
End CSRPortPCBaseKind.
