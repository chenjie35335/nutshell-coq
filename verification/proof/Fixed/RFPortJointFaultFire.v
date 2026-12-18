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
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointClockPins CSRPortLaunch.
Module RFJointFaultFire.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t76438:check_wire S.table S.base 76438%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76438:chain S.table S.base regs 1 76438%num 79622%num [::19145].
Proof. vm_compute;reflexivity. Qed.
Lemma t76439:check_wire S.table S.base 76439%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p76439:chain S.table S.base regs 1 76439%num 80198%num [::18528].
Proof. vm_compute;reflexivity. Qed.
Lemma t8918:check_wire S.table S.base 8918%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8918:chain S.table S.base regs 1 8918%num 76400%num [::23129].
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_23074;lo_module_0_stmt_23075;lo_module_0_stmt_23076;lo_module_0_stmt_23077;lo_module_0_stmt_23078].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed a:=[::(8367%num,(Fuint 3,from_nat 3 1));(8409%num,(Fuint 1,[::true]));
  (76438%num,(Fuint 1,a));(76439%num,(Fuint 1,[::true]))].
Lemma result:all (fun a=>V.check_value_target 76400%num [::true] (V.run_value_flow (seed a) nodes)) (words 1).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem fire : Store.acc 8367%num s=from_nat 3 1 ->
 is_zero (Store.acc 8409%num s)=false -> Store.acc 80198%num s=[::true] ->
 is_zero (Store.acc 8856%num s)=false.
Proof.
 move=> Unit Valid Active.
 have [b B]:=RFJointClockPins.bit _ (w8409 snap). rewrite B in Valid. destruct b;last discriminate.
 have M:Store.acc 76439%num s=[::true] by rewrite (path_value snap _ _ _ _ p76439) Active.
 have Facts:V.frontier_facts te s (seed (Store.acc 76438%num s)).
 { constructor; first exact (conj (wire snap _ _ t8367) Unit).
   constructor; first exact (conj (wire snap _ _ t8409) B).
   constructor; first exact (conj (wire snap _ _ t76438) Logic.eq_refl).
   constructor; first exact (conj (wire snap _ _ t76439) M). constructor. }
 have A:size (Store.acc 76438%num s) = 1 by rewrite (path_value snap _ _ _ _ p76438) T.fit_uint_low size_low.
 have X:=allP result _ (listed _ _ A).
 have L:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ checked) X.
 have [_ E]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93487)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ RFJointEntry.t8352) (wire snap _ _ t8918) in E.
 have [word [Ev Out]]:=S.connections snap _ _ (connection_pending _ _
   (CSRPortLaunch.CSRPortLaunch.member lo_module_0_stmt_93037 ltac:(do 4 right;by left)) CSRPortLaunch.CSRPortLaunch.clean).
 change (Some [::true] = Some word) in Ev. injection Ev as W.
 have Hi:Store.acc 8352%num s = [::true] by rewrite Out -W (wire snap _ _ RFJointEntry.t8352).
 by rewrite E (path_value snap _ _ _ _ p8918) L Hi.
Qed.
End Run.
Print Assumptions fire.
End RFJointFaultFire.
