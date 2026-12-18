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
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointEntry RFPortJointClockEX RFPortJointTokenQuietTypes.
From NutFixed Require Import RFPortJointTokenIdle RFPortJointWalkBranch.
Module RFJointWalkLaunch.
Import RFJointTokenIdle.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma m5439:check_node dictionary lo_module_0_stmt_97398.
Proof. vm_compute;reflexivity. Qed.
Lemma m5440:check_node dictionary lo_module_0_stmt_97396.
Proof. vm_compute;reflexivity. Qed.
Lemma m5204:check_node dictionary lo_module_0_stmt_97707.
Proof. vm_compute;reflexivity. Qed.
Lemma m5209:check_node dictionary lo_module_0_stmt_97706.
Proof. vm_compute;reflexivity. Qed.
Lemma m4950:check_node dictionary lo_module_0_stmt_97400.
Proof. vm_compute;reflexivity. Qed.
Lemma m5438:check_node dictionary lo_module_0_stmt_97399.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem launched token:
 Store.acc 3566%num s=[::token] ->
 is_zero (Store.acc 5204%num s)=false ->
 token=true /\ Store.acc 4936%num s=[::false].
Proof.
 move=> Token.
 have t3622:=wire snap _ _ RFJointTokenIdle.t3622.
 have W:Store.acc 3622%num s=[::token].
 { rewrite (path_value snap _ _ _ _ p3622) Token. by destruct token. }
 have t5440:=RFJointTokenQuietTypes.typed snap 5440%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have t5439:TE.vtyp 5439%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ m5439))).
 have t5209:TE.vtyp 5209%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ m5209))).
 have t5438:TE.vtyp 5438%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ m5438))).
 have [t0 Y]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5439)) Logic.eq_refl.
 have [_ B]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5440)) Logic.eq_refl.
 have Match:Store.acc 5440%num s=Store.acc 5439%num s by rewrite B Y.
 have [h H]:=RFJointClockPins.bit (Store.acc 5439%num s) ltac:(by rewrite Y -t0 t5439 T.fit_uint_low size_low).
 have [T4950 E4950]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4950)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4950. cbn [LoFirrtl.type_of_fexpr] in E4950.
 have t4950:TE.vtyp 4950%num te=Fuint 1 by rewrite T4950 /= t3622 t5438.
 rewrite t3622 t5438 in E4950.
 have [T5204 E5204]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5204)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5204. cbn [LoFirrtl.type_of_fexpr] in E5204.
 rewrite t4950 t5209 in E5204.
 have [T5438 E5438]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5438)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5438. cbn [LoFirrtl.type_of_fexpr] in E5438.
 rewrite t5439 in E5438.
 have [T4936 E4936]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4936)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4936. cbn [LoFirrtl.type_of_fexpr] in E4936.
 rewrite t3622 t5440 in E4936.
 rewrite E5204 E4950 E5438 E4936 Match H W.
 destruct token,h;try solve [move=> _;split;reflexivity];
  by rewrite RFJointClockEX.off;discriminate.
Qed.
End Run.
Print Assumptions launched.
End RFJointWalkLaunch.
