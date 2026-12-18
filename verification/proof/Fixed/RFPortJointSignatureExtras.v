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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits.
From NutProof Require Import ValueFlowCertificates.
Module RFJointSignatureExtras.
Import CSRRead.
Module V:= ValueFlowCertificates.ValueFlowCertificates.
Definition inputs (x:VarOrder.T) (b:bool):=(x,(Fuint 1,[::b])).
Definition jal b:=[::inputs 75341%num b].
Definition add b:=[::inputs 74007%num b; (74008%num,(Fuint 5,zeros 5))].
Definition lui b c:=[::inputs 73984%num b; inputs 73985%num c; (73990%num,(Fuint 5,from_nat 5 2))].
Definition js:=[::lo_module_0_stmt_26851].
Definition ads:=[::lo_module_0_stmt_28430;lo_module_0_stmt_28431].
Definition ls:=[::lo_module_0_stmt_28470;lo_module_0_stmt_28475;lo_module_0_stmt_28476].
Lemma jc:all (check_node dictionary) js. Proof. vm_compute;reflexivity. Qed.
Lemma ac:all (check_node dictionary) ads. Proof. vm_compute;reflexivity. Qed.
Lemma lc:all (check_node dictionary) ls. Proof. vm_compute;reflexivity. Qed.
Lemma j b:V.check_value_target 56254%num [::false] (V.run_value_flow (jal b) js).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma a b:V.check_value_target 54719%num [::false] (V.run_value_flow (add b) ads).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma l b c:V.check_value_target 55862%num [::false] (V.run_value_flow (lui b c) ls).
Proof. destruct b,c;vm_compute;reflexivity. Qed.
Lemma m26850:check_node dictionary lo_module_0_stmt_26850. Proof. vm_compute;reflexivity. Qed.
Lemma m28428:check_node dictionary lo_module_0_stmt_28428. Proof. vm_compute;reflexivity. Qed.
Lemma m28468:check_node dictionary lo_module_0_stmt_28468. Proof. vm_compute;reflexivity. Qed.
Lemma m28474:check_node dictionary lo_module_0_stmt_28474. Proof. vm_compute;reflexivity. Qed.
Lemma m28429:check_node dictionary lo_module_0_stmt_28429. Proof. vm_compute;reflexivity. Qed.
Lemma m28469:check_node dictionary lo_module_0_stmt_28469. Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma one (w:bits):size w = 1 ->exists b:bool,w=[::b].
Proof. case:w=>[|b [|c bs]] //;by exists b. Qed.
Lemma disabled:Store.acc 56254%num s=[::false].
Proof.
 have Nodeb:=S.nodes snap _ _ (find_member lo_module_0_stmt_26850 m26850).
 have A:TE.vtyp 75341%num te=Fuint 1:=proj1 Nodeb.
 have [wb [_ Valb]]:=proj2 Nodeb. rewrite -(proj1 Nodeb) A in Valb.
 have Szb:size (Store.acc 75341%num s) = 1 by rewrite Valb T.fit_uint_low size_low.
 have [b Eq]:=one _ Szb.
 have Facts:V.frontier_facts te s (jal b).
 { constructor;first exact (conj A Eq). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ jc) (j b)).
Qed.
Lemma no_add:extract 6 2 (Store.acc 19145%num s)=zeros 5 -> Store.acc 54719%num s=[::false].
Proof.
 move=> F. have Nodeb:=S.nodes snap _ _ (find_member lo_module_0_stmt_28428 m28428).
 have A:TE.vtyp 74007%num te=Fuint 1:=proj1 Nodeb.
 have [wb [_ Valb]]:=proj2 Nodeb. rewrite -(proj1 Nodeb) A in Valb.
 have Szb:size (Store.acc 74007%num s) = 1 by rewrite Valb T.fit_uint_low size_low.
 have [b Eq]:=one _ Szb.
 have [Y [Z _]]:=RFJointBits.raw snap 74008%num 19145%num 6 2 m28429.
 rewrite F in Z.
 have Facts:V.frontier_facts te s (add b).
 { constructor;first exact (conj A Eq). constructor;first exact (conj Y Z). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ ac) (a b)).
Qed.
Lemma no_lui:extract 11 7 (Store.acc 19145%num s)=from_nat 5 2 -> Store.acc 55862%num s=[::false].
Proof.
 move=> F. have Nodeb:=S.nodes snap _ _ (find_member lo_module_0_stmt_28468 m28468).
 have A:TE.vtyp 73984%num te=Fuint 1:=proj1 Nodeb.
 have [wb [_ Valb]]:=proj2 Nodeb. rewrite -(proj1 Nodeb) A in Valb.
 have Szb:size (Store.acc 73984%num s) = 1 by rewrite Valb T.fit_uint_low size_low.
 have [b Eq]:=one _ Szb.
 have Nodec:=S.nodes snap _ _ (find_member lo_module_0_stmt_28474 m28474).
 have B:TE.vtyp 73985%num te=Fuint 1:=proj1 Nodec.
 have [wc [_ Valc]]:=proj2 Nodec. rewrite -(proj1 Nodec) B in Valc.
 have Szc:size (Store.acc 73985%num s) = 1 by rewrite Valc T.fit_uint_low size_low.
 have [c Eq2]:=one _ Szc.
 have [Y [Z _]]:=RFJointBits.raw snap 73990%num 19145%num 11 7 m28469.
 rewrite F in Z.
 have Facts:V.frontier_facts te s (lui b c).
 { constructor;first exact (conj A Eq). constructor;first exact (conj B Eq2).
   constructor;first exact (conj Y Z). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ lc) (l b c)).
Qed.
End Run.
Print Assumptions disabled.
Print Assumptions no_add.
Print Assumptions no_lui.
End RFJointSignatureExtras.
