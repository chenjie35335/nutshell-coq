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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenTypes RFPortJointTokenCapture.
From NutFixed Require Import RFPortJointTokenInput RFPortJointExitCone.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortJointExitMux RFPortJointTokenRelease.
Module RFJointExitBuffer.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish RFJointTokenInput RFJointExitCone RFJointExitMux.
Lemma member : List.In lo_module_0_stmt_102841 lo_module_0_stmts.
Proof.
 have I : select [::102841]=[::lo_module_0_stmt_102841] by vm_compute;reflexivity.
 have H : List.In lo_module_0_stmt_102841 (select [::102841]) by rewrite I;left.
 apply (selected_nth_member (@Sskip VarOrder.T) _ [::102841]);last exact H.
 move=> i [<-|Bad];last contradiction. vm_compute;reflexivity.
Qed.
Lemma gone : ~~KeyTrie.seen 76%num regs.
Proof. vm_compute;reflexivity. Qed.
Lemma w3589:check_wire S.table S.base 3589%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma w3714:check_wire S.table S.base 3714%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma w3554:check_wire S.table S.base 3554%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma w3700:check_wire S.table S.base 3700%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma w3715:check_wire S.table S.base 3715%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma w76:check_wire S.table S.base 76%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma low:Store.acc 76%num s=[::false].
Proof.
 have [v [Eval Save]]:=S.connections snap _ _ (connection_pending _ _ member gone).
 change (Some [::false]=Some v) in Eval.
 by rewrite Save -(Some_inj Eval) (wire snap _ _ w76).
Qed.
Lemma typed:TE.vtyp 3553%num te=Fuint 1.
Proof.
 apply (checked_type_targets_sound (map (fun x=>(x,Fuint 1)) [::3589%num;3714%num;3554%num;3700%num;3715%num;76%num])
    pipe [::3553%num] (Fuint 1) te).
 - constructor;first exact (wire snap _ _ w3589).
   constructor;first exact (wire snap _ _ w3714).
   constructor;first exact (wire snap _ _ w3554).
   constructor;first exact (wire snap _ _ w3700).
   constructor;first exact (wire snap _ _ w3715).
   constructor;first exact (wire snap _ _ w76).
   constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s pipe).
   exact (equations snap _ pipe_checked).
 - exact RFJointExitCone.width.
 - by left.
Qed.
Theorem drive (r b o:bool):
 Store.acc 3589%num s=[::r] -> Store.acc 3715%num s=[::r] ->
 Store.acc 3554%num s=[::b] -> Store.acc 3700%num s=[::o] ->
 Store.acc 3553%num s=[::if r then o else b].
Proof.
 move=> A D B O.
 have Pin:Store.acc 3714%num s=[::b] by rewrite (path_value snap _ _ _ _ p3714) B single.
 have F:V.frontier_facts te s (pipe_seed r b o).
 { constructor;first exact (conj (wire snap _ _ w3589) A).
   constructor;first exact (conj (wire snap _ _ w3714) Pin).
   constructor;first exact (conj (wire snap _ _ w3554) B).
   constructor;first exact (conj (wire snap _ _ w3700) O).
   constructor;first exact (conj (wire snap _ _ w3715) D).
   constructor;first exact (conj (wire snap _ _ w76) low). constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s F (equations snap _ pipe_checked) (pipe_result r b o)).
Qed.
End Run.
Print Assumptions drive.
End RFJointExitBuffer.
