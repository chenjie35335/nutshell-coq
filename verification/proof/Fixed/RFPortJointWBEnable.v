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
Module RFJointWBEnable.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t8363:check_wire S.table S.base 8363%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8363:chain S.table S.base regs 1 8363%num 7588%num [::94095].
Proof. vm_compute;reflexivity. Qed.
Lemma t76496:check_wire S.table S.base 76496%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76496:chain S.table S.base regs 1 76496%num 80188%num [::18538].
Proof. vm_compute;reflexivity. Qed.
Lemma t76024:check_wire S.table S.base 76024%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76024:chain S.table S.base regs 1 76024%num 80187%num [::18539].
Proof. vm_compute;reflexivity. Qed.
Lemma t76021:check_wire S.table S.base 76021%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76021:chain S.table S.base regs 1 76021%num 80186%num [::18540].
Proof. vm_compute;reflexivity. Qed.
Lemma t76485:check_wire S.table S.base 76485%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76485:chain S.table S.base regs 1 76485%num 76936%num [::22572].
Proof. vm_compute;reflexivity. Qed.
Lemma t8872:check_wire S.table S.base 8872%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8872:chain S.table S.base regs 1 8872%num 76396%num [::23175].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_23005;lo_module_0_stmt_23006;lo_module_0_stmt_23007;lo_module_0_stmt_23008;lo_module_0_stmt_23013;lo_module_0_stmt_23014;lo_module_0_stmt_23015;lo_module_0_stmt_23016;lo_module_0_stmt_23032;lo_module_0_stmt_23033;lo_module_0_stmt_23034;lo_module_0_stmt_23035;lo_module_0_stmt_23036;lo_module_0_stmt_23037;lo_module_0_stmt_23038;lo_module_0_stmt_23039;lo_module_0_stmt_23040;lo_module_0_stmt_23041;lo_module_0_stmt_23042;lo_module_0_stmt_23043;lo_module_0_stmt_23044;lo_module_0_stmt_23045].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (fu v f wen pf ld st csr:bits):=[::(8367%num,(Fuint 3,fu));(8409%num,(Fuint 1,v));(8351%num,(Fuint 1,f));(8363%num,(Fuint 1,wen));(76496%num,(Fuint 1,pf));(76024%num,(Fuint 1,ld));(76021%num,(Fuint 1,st));(76485%num,(Fuint 1,csr))].
Definition qualifies (fu v f pf ld st csr:bits):=
 let live:= ~~is_zero v && is_zero f in
 let lsu:=live && (fu==from_nat 3 1) in
 let control:=live && (fu==from_nat 3 3) in
 ((~~lsu) || (is_zero pf && is_zero ld && is_zero st)) &&
 ((~~control) || is_zero csr).
Definition final fu v f wen pf ld st csr:= ~~is_zero wen && qualifies fu v f pf ld st csr.
Definition evaluate fu v f wen pf ld st csr:=V.check_value_target 76396%num [::final fu v f wen pf ld st csr]
  (V.run_value_flow (seed fu v f wen pf ld st csr) nodes).
Lemma calculated:all (fun fu=>all (fun v=>all (fun f=>all (fun wen=>all (fun pf=>all (fun ld=>all (fun st=>all (fun csr=>evaluate fu v f wen pf ld st csr) (words 1)) (words 1)) (words 1)) (words 1)) (words 1)) (words 1)) (words 1)) (words 3).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Definition allowed (s:Store.t):=qualifies (Store.acc 8367%num s) (Store.acc 8409%num s)
 (Store.acc 8351%num s) (Store.acc 76496%num s) (Store.acc 76024%num s)
 (Store.acc 76021%num s) (Store.acc 76485%num s).
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem enabled:Store.acc 8872%num s=[:: ~~is_zero (Store.acc 8363%num s) && allowed s].
Proof.
 have Facts:V.frontier_facts te s (seed (Store.acc 8367%num s) (Store.acc 8409%num s) (Store.acc 8351%num s) (Store.acc 8363%num s) (Store.acc 76496%num s) (Store.acc 76024%num s) (Store.acc 76021%num s) (Store.acc 76485%num s)).
 { constructor;first exact (conj (wire snap _ _ t8367) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8409) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8351) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t8363) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t76496) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t76024) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t76021) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t76485) Logic.eq_refl).
   constructor. }
 have H0:=allP calculated _ (listed _ _ (w8367 snap)).
 have H1:=allP H0 _ (listed _ _ (w8409 snap)).
 have H2:=allP H1 _ (listed _ _ (w8351 snap)).
 have W8363:size (Store.acc 8363%num s) = 1 by rewrite (path_value snap _ _ _ _ p8363) T.fit_uint_low size_low.
 have H3:=allP H2 _ (listed _ _ W8363).
 have W76496:size (Store.acc 76496%num s) = 1 by rewrite (path_value snap _ _ _ _ p76496) T.fit_uint_low size_low.
 have H4:=allP H3 _ (listed _ _ W76496).
 have W76024:size (Store.acc 76024%num s) = 1 by rewrite (path_value snap _ _ _ _ p76024) T.fit_uint_low size_low.
 have H5:=allP H4 _ (listed _ _ W76024).
 have W76021:size (Store.acc 76021%num s) = 1 by rewrite (path_value snap _ _ _ _ p76021) T.fit_uint_low size_low.
 have H6:=allP H5 _ (listed _ _ W76021).
 have W76485:size (Store.acc 76485%num s) = 1 by rewrite (path_value snap _ _ _ _ p76485) T.fit_uint_low size_low.
 have H7:=allP H6 _ (listed _ _ W76485).
 unfold evaluate in H7.
 have Eq:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) H7.
 rewrite (path_value snap _ _ _ _ p8872) Eq. reflexivity.
Qed.
End Run.
Print Assumptions enabled.
End RFJointWBEnable.
