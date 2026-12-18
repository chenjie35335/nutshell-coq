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
From NutFixed Require Import RFPortJointNoAGates RFPortJointHazardEnable.
From NutFixed Require Import RFPortJointHazardFlags RFPortJointScoreReady RFPortJointScoreBlock.
Module RFJointScoreInterlock.
Import CSRRead RFForwardOperands RFForwardDependency RFJointHazardEnable RFJointHazardFlags.
Definition busy s:=forall n, 0<n -> to_nat (Store.acc 8419%num s)=n ->
 ~~is_zero (Store.acc 81261%num s)=true ->
 nth false (Store.acc 81183%num s) n=true.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Theorem permit {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 let s:=C.current_values state in size (Store.acc 81183%num s)=32 -> busy s ->
 is_zero (Store.acc 8924%num s)=false -> source p true s=true ->
 fast (Store.acc 8367%num s)=true.
Proof.
 move=> s W H Fire D.
 have [E B]:=RFJointHazardFlags.actual snap p.
 case K:(fast _);first reflexivity.
 rewrite D K in E,B. rewrite /= andbF in B.
 have /andP[/andP[N /eqP Id] En]:=D.
 have Q:=H (to_nat (Store.acc (RFForwardBank.src p) s)) ltac:(rewrite lt0n;exact N) Id En.
 have O:=RFJointScoreBlock.stop snap p W Q E B.
 have [A1 A2]:=RFJointScoreReady.ready snap Fire.
 have R:is_zero (Store.acc (RFJointScoreBlock.ready p) s)=false by destruct p;assumption.
 by rewrite O in R.
Qed.
Print Assumptions permit.
End RFJointScoreInterlock.
