From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortActivity
 CSRPortDecode CSRPortTrapLogic CSRPortGuardIntent CSRPortGuardPolicy CSRPortInvalidForms
 CSRPortDeniedGuard CSRPortRequestsTrap CSRPortSyncTrap.
Module CSRPortSyncGuard.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortSyncTrap.CSRPortSyncTrap CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy.
Lemma transition x y :
 CSRPortInvalidForms.CSRPortInvalidForms.disabled y -> control x y ->
 RequestsGuard.issue (Some x) y.
Proof.
 move=> Off [Reset [Quiet [TrapBit [Enable [Fault [[Target Width] PC]]]]]].
 unfold RequestsGuard.issue.
 rewrite (CSRPortDeniedGuard.CSRPortDeniedGuard.mepc y Off)
   (CSRPortDeniedGuard.CSRPortDeniedGuard.mtvec y Off)
   (CSRPortDeniedGuard.CSRPortDeniedGuard.mideleg y Off)
   (CSRPortDeniedGuard.CSRPortDeniedGuard.medeleg y Off).
 unfold CSRPortDeniedGuard.CSRPortDeniedGuard.mepc_rest,branch. unfold pc in PC.
 split;[left|split;[left|split;left]].
 all: unfold previous,mepc_issue,mtvec_issue,mideleg_issue,medeleg_issue,
          CSRPortTrapLogic.CSRPortTrapLogic.reset,choose;
   rewrite Reset ?TrapBit ?Enable ?Fault ?Target !(CSRPortActivity.CSRPortActivity.disabled _ _ Quiet);
   case Decision:(active x 77999%num) in Width PC |- *;
   destruct Width as [Low High];rewrite ?Low ?High ?PC;(split;[reflexivity|exact Logic.I]).
Qed.
Print Assumptions transition.
End CSRPortSyncGuard.
