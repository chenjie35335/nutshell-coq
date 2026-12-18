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
From NutFixed Require Import RFPortJointBits.
Module RFJointWBPins.
Import CSRRead.
Definition cone:=[::lo_module_0_stmt_11208;lo_module_0_stmt_11209;lo_module_0_stmt_11210;lo_module_0_stmt_11211;lo_module_0_stmt_11212;lo_module_0_stmt_11222;lo_module_0_stmt_11223;lo_module_0_stmt_11224;lo_module_0_stmt_11225;lo_module_0_stmt_11226;lo_module_0_stmt_11227;lo_module_0_stmt_11228;lo_module_0_stmt_11229;lo_module_0_stmt_11230;lo_module_0_stmt_11231;lo_module_0_stmt_11232;lo_module_0_stmt_11233;lo_module_0_stmt_11234;lo_module_0_stmt_11235;lo_module_0_stmt_11236;lo_module_0_stmt_11246;lo_module_0_stmt_11247;lo_module_0_stmt_11248;lo_module_0_stmt_11249;lo_module_0_stmt_11250;lo_module_0_stmt_11251;lo_module_0_stmt_11252;lo_module_0_stmt_11253;lo_module_0_stmt_11254;lo_module_0_stmt_11255;lo_module_0_stmt_11256;lo_module_0_stmt_11257;lo_module_0_stmt_11258;lo_module_0_stmt_11259;lo_module_0_stmt_11260;lo_module_0_stmt_11280;lo_module_0_stmt_11282;lo_module_0_stmt_11334;lo_module_0_stmt_11335;lo_module_0_stmt_11336;lo_module_0_stmt_11337;lo_module_0_stmt_11338;lo_module_0_stmt_11339;lo_module_0_stmt_11340;lo_module_0_stmt_11341;lo_module_0_stmt_11342;lo_module_0_stmt_11343;lo_module_0_stmt_11344;lo_module_0_stmt_11345;lo_module_0_stmt_11346;lo_module_0_stmt_11347;lo_module_0_stmt_11348;lo_module_0_stmt_11349;lo_module_0_stmt_11350;lo_module_0_stmt_11351;lo_module_0_stmt_11352;lo_module_0_stmt_11357;lo_module_0_stmt_11358].
Lemma valid:all (check_node dictionary) cone.
Proof. vm_compute;reflexivity. Qed.
Definition outputs:=[::85731%num;85730%num;85467%num].
Lemma typed:check_type_targets outputs (Fuint 5) (propagate_node_types cone (frontier_type_table [::])).
Proof. vm_compute;reflexivity. Qed.
Lemma tag:chain S.table S.base regs 1 3343%num 85373%num [::15755;13369;11760].
Proof. vm_compute;reflexivity. Qed.
Lemma target:chain S.table S.base regs 5 3342%num 85372%num [::15756;13370;11761].
Proof. vm_compute;reflexivity. Qed.
Lemma en:hit 85373%num (RFJointBits.ext 2 2 85433%num).
Proof. vm_compute;reflexivity. Qed.
Lemma condition:hit 85724%num (RFJointBits.ext 2 2 85433%num).
Proof. vm_compute;reflexivity. Qed.
Lemma base:hit 85730%num (RFJointBits.ext 11 7 83858%num).
Proof. vm_compute;reflexivity. Qed.
Lemma select:hit 85467%num (gate (ref 85479%num) (ref 85731%num) (ref 85730%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma choose:hit 85372%num (gate (ref 85724%num) (ref 85467%num) blank).
Proof. vm_compute;reflexivity. Qed.
Definition writes s:=extract 2 2 (Store.acc 85433%num s).
Definition rd s:=if enabled s 85479%num then C.fit (Fuint 5) (Store.acc 85731%num s)
                  else extract 11 7 (Store.acc 83858%num s).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary regs cone.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma widths:forall x,List.In x outputs -> TE.vtyp x te=Fuint 5.
Proof.
 apply (checked_type_targets_sound [::] cone outputs (Fuint 5) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s cone).
   exact (equations snap _ valid).
 - exact typed.
Qed.
Lemma intent:Store.acc 3343%num s=writes s.
Proof.
 have [_ [E Sz]]:=RFJointBits.raw snap _ _ _ _ en.
 rewrite (path_value snap _ _ _ _ tag) E. exact (T.fit_at_width _ _ Sz).
Qed.
Lemma destination: Store.acc 85467%num s=rd s.
Proof.
 have [_ V]:=read snap _ _ select Logic.eq_refl.
 have [_ [B Sz]]:=RFJointBits.raw snap _ _ _ _ base.
 rewrite /gate T.value_mux !T.value_ref in V.
 cbn [ref E.type_of_fexpr] in V.
 rewrite (widths 85731%num (or_introl Logic.eq_refl))
  (widths 85730%num (or_intror (or_introl Logic.eq_refl))) B in V.
 rewrite V /rd /enabled. case:(~~is_zero _);rewrite zext0;first reflexivity.
 exact (T.fit_at_width _ _ Sz).
Qed.
Theorem written:~~is_zero (writes s) -> Store.acc 3342%num s=rd s.
Proof.
 move=> On. have [_ V]:=read snap _ _ choose Logic.eq_refl.
 have [_ [B _]]:=RFJointBits.raw snap _ _ _ _ condition.
 rewrite /gate T.value_mux !T.value_ref in V.
 cbn [ref E.type_of_fexpr blank num] in V.
 rewrite (widths 85467%num (or_intror (or_intror (or_introl Logic.eq_refl)))) B in V. unfold writes in On.
 rewrite On in V. rewrite (path_value snap _ _ _ _ target) V zext0 T.fit_idempotent.
 rewrite destination /rd. case:(enabled _ _);first exact (T.fit_idempotent _ _).
 exact (T.fit_at_width _ _ (size_extract 11 7 _)).
Qed.
End Run.
Print Assumptions written.
Print Assumptions intent.
End RFJointWBPins.
