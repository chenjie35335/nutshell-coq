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
From NutFixed Require Import RFPortJointBits RFPortJointNoAGates.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointReadWord.
Module RFJointWBNonzero.
Import RFJointSignature RFJointSignatureMask.
Definition part k:=
 (~~ pattern k (zeros 32) || (gate k==55526%num)) &&
 (~~ pattern k (from_nat 32 19) || (sink k==62099%num)).
Lemma restricted:all part columns.
Proof. vm_compute;reflexivity. Qed.
Definition chain0:=[::lo_module_0_stmt_32683;lo_module_0_stmt_32684;lo_module_0_stmt_32685;
 lo_module_0_stmt_32686;lo_module_0_stmt_32687].
Lemma stages0:all (check_node dictionary) chain0.
Proof. vm_compute;reflexivity. Qed.
Definition zero:=[::(19145%num,(Fuint 32,zeros 32))].
Lemma disabled:V.check_value_target 55526%num [::false] (V.run_value_flow zero chain0).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary columns chain0.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem live k :List.In k columns -> is_zero (Store.acc (gate k) s)=false ->
 Store.acc 19145%num s<>zeros 32 /\
 (Store.acc 19145%num s=from_nat 32 19 -> sink k=62099%num).
Proof.
 move=> K On. have /andP [Z Nop]:=N.all_list_member _ _ _ _ restricted K.
 have Match:=RFJointSignatureMask.from_gate snap k K On.
 split.
 - move=> Eq. rewrite Eq in Match. move/orP:Z=>[Bad|Z];first exact (False_ind _ ((elimT negP Bad) Match)).
   have Facts:V.frontier_facts te s zero.
   { constructor;first exact (conj (RFJointReadWord.typed snap) Eq). constructor. }
   have D:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ stages0) disabled.
   rewrite (eqP Z) D in On. discriminate.
 - move=> Eq. rewrite Eq in Match. move/orP:Nop=>[Bad|Nop];first exact (False_ind _ ((elimT negP Bad) Match)). exact (eqP Nop).
Qed.
End Run.
Print Assumptions live.
End RFJointWBNonzero.
