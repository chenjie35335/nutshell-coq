From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortActivity
 CSRPortDecode CSRPortTrapLogic CSRPortTrap CSRPortInvalidForms CSRPortDeniedTrap CSRPortRequestsTrap
 EventPortVector.
Module CSRPortSyncTrap.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortTrap.CSRPortTrapIntent CSRPortTrapRelaxed EventPortVector.EventPortVector.
Definition raw_cause x := run_binop Bor 64 4 (Store.acc 78463%num x) (Store.acc 78462%num x).
Definition reference_cause y := run_binop Bcat 1 63 (literal 1 (zeros 1))
  (run_binop Bcat 57 6 (literal 57 (zeros 57)) (Store.acc 19341%num y)).
Lemma expansion m :
 run_binop Bor 64 4 (zeros 64) (from_nat 4 (cause m)) =
 run_binop Bcat 1 63 (literal 1 (zeros 1))
  (run_binop Bcat 57 6 (literal 57 (zeros 57)) (from_nat 6 (cause m))).
Proof. unfold cause. split_priority m. Qed.
Definition destination x y :=
 active y 19320%num=active x 77999%num /\
 if active x 77999%num then active y 19449%num=false /\ active y 19455%num=true
 else active y 19328%num=false /\ active y 19334%num=true.
Definition pc x y :=
 Store.acc 19147%num y=run_binop Bcat 25 39
   (Store.acc (if active x 77999%num then 78026%num else 78023%num) x) (Store.acc 76034%num x).
Definition control x y :=
 active x 76042%num=false /\ is_zero (Store.acc 79019%num x)=true /\
 active x 77895%num=true /\ active y 11610%num=true /\ active y 19315%num=true /\
 destination x y /\ pc x y.
Lemma transition x y :
 CSRPortInvalidForms.CSRPortInvalidForms.disabled y -> control x y ->
 raw_cause x=reference_cause y -> RequestsTrap.issue (Some x) y.
Proof.
 move=> Off [Reset [Quiet [TrapBit [Enable [Fault [[Target Width] PC]]]]]] Cause.
 unfold RequestsTrap.issue.
 rewrite (CSRPortDeniedTrap.CSRPortDeniedTrap.sepc y Off)
   (CSRPortDeniedTrap.CSRPortDeniedTrap.scause y Off)
   (CSRPortDeniedTrap.CSRPortDeniedTrap.mcause y Off)
   (CSRPortDeniedTrap.CSRPortDeniedTrap.mcounteren y Off).
 unfold CSRPortDeniedTrap.CSRPortDeniedTrap.sepc_rest,
   CSRPortDeniedTrap.CSRPortDeniedTrap.scause_rest,
   CSRPortDeniedTrap.CSRPortDeniedTrap.mcause_rest,branch.
 unfold raw_cause,reference_cause in Cause. unfold pc in PC.
 split;[left|split;[left|split;left]].
 all: unfold previous,sepc_issue,scause_issue,mcause_issue,mcounteren_issue,
          CSRPortTrapLogic.CSRPortTrapLogic.reset,choose;
   rewrite Reset ?TrapBit ?Enable ?Fault ?Target !(CSRPortActivity.CSRPortActivity.disabled _ _ Quiet) ?Cause;
   case Decision:(active x 77999%num) in Width PC |- *;
   destruct Width as [Low High];rewrite ?Low ?High ?PC;reflexivity.
Qed.
Print Assumptions transition.
End CSRPortSyncTrap.
