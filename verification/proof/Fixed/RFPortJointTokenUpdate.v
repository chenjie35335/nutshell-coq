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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenDrive RFPortJointTokenTypes.
From NutFixed Require Import RFPortJointTokenPrior.
Module RFJointTokenUpdate.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Lemma t3731:check_wire S.table S.base 3731%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma t3566:check_wire S.table S.base 3566%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m3565:check_node dictionary lo_module_0_stmt_99185.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem drive (f a g:bool):
 Store.acc 3731%num s=[::f] -> Store.acc 3566%num s=[::a] ->
 Store.acc 3729%num s=[::g] ->
 Store.acc 3565%num s=[::is_zero (Store.acc 76%num s) && (g || (a && ~~f))].
Proof.
 move=> F A G.
 have H:V.frontier_facts te s (RFJointTokenDrive.seed f a g).
 { constructor;first exact (conj (wire snap _ _ t3731) F).
   constructor;first exact (conj (wire snap _ _ t3566) A).
   constructor;first exact (conj (RFJointTokenTypes.typed snap _ _ (or_intror (or_introl Logic.eq_refl))) G).
   constructor. }
 have D:=RFJointTokenDrive.values snap _ _ _ H.
 have X:=RFJointTokenTypes.typed snap 3565%num (Fuint 1) (or_intror (or_intror (or_introl Logic.eq_refl))).
 have [P Q]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3565)) Logic.eq_refl.
 rewrite -P X T.value_mux T.value_ref T.value_ref T.value_literal D in Q.
 have Dty:=RFJointTokenPrior.typed snap 3727%num (Fuint 1) (or_introl Logic.eq_refl).
 cbn [LoFirrtl.type_of_fexpr] in Q. rewrite Dty in Q.
 by case:(is_zero _) in Q |- *; rewrite Q ?single.
Qed.
End Run.
Print Assumptions drive.
End RFJointTokenUpdate.
