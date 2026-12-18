From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
From NutFixed Require Import ForwardNodes.
Import ForwardNodes.ForwardNodes.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require Import RFPortForwardTypes RFPortForwardBank RFPortForwardOperands.
From NutFixed Require Import CheckerWiring RFPortForwardDependency RFPortJointHazardWords.
From NutFixed Require Import RFPortJointNoAGates RFPortJointHazardPair.
Module RFJointScoreMask.
Import CSRRead RFJointNoAGates.
Definition address (p:bool):=if p then 8496%num else 8427%num.
Definition dest (p:bool):=if p then 81253%num else 81256%num.
Definition cone (p:bool):=if p then [::lo_module_0_stmt_16731;lo_module_0_stmt_16732]
 else [::lo_module_0_stmt_16727;lo_module_0_stmt_16728].
Definition seed p (a:bits):=[::(address p,(Fuint 5,a))].
Definition mask a:=low 32 (zeros (to_nat a)++[::true]).
Definition checked p a:=V.check_value_target (dest p) (mask a) (V.run_value_flow (seed p a) (cone p)).
Lemma nodes p:all (check_node dictionary) (cone p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma computed p:all (checked p) (words 5).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma t8496:check_wire S.table S.base 8496%num 5.
Proof. vm_compute;reflexivity. Qed.
Lemma p8496:chain S.table S.base regs 5 8496%num 1202%num [::93972].
Proof. vm_compute;reflexivity. Qed.
Definition valid a i:=nth false (mask a) i == (to_nat a==i).
Lemma table:all (fun a=>all (valid a) (iota 0 32)) (words 5).
Proof. vm_compute;reflexivity. Qed.
Lemma test a i:size a=5 -> i<32 -> nth false (mask a) i=(to_nat a==i).
Proof.
 move=> W I. have K:i \in iota 0 32 by rewrite mem_iota add0n leq0n I.
 exact (eqP (allP (allP table _ (listed _ _ W)) _ K)).
Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs cone.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) p:
 let s:=C.current_values state in let a:=Store.acc (address p) s in
 size a=5 /\ Store.acc (dest p) s=mask a.
Proof.
 move=> s a.
 have T0:TE.vtyp (address p) te=Fuint 5.
 { destruct p;[exact (wire snap _ _ t8496)|exact (wire snap _ _ (RFForwardDependency.dest_ok false))]. }
 have W:size a=5.
 { unfold a,address,s. destruct p;last exact (RFJointHazardPair.bits snap false).
   by rewrite (path_value snap _ _ _ _ p8496) T.fit_uint_low size_low. }
 split;first exact W.
 have F:V.frontier_facts te s (seed p a) by constructor;[exact (conj T0 Logic.eq_refl)|constructor].
 have A:=allP (computed p) _ (listed _ _ W).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s F (equations snap _ (nodes p)) A).
Qed.
Print Assumptions actual.
End RFJointScoreMask.
