From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.

From NutFixed Require Import CSRPortArithmetic CSRPortALU CSRPortDecode CSRPortActivity CSRPortData CSRPortWrites CSRPortTrapLogic CSRPortWindow CSRPortRequestsTrap.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode CSRPortActivity.CSRPortActivity CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
From NutFixed Require Import CSRPortTrap.
From NutFixed Require Import CSRPortGuard CSRPortActiveTrap CSRPortInvalidForms CSRPortDeniedTrap CSRPortDeniedGuard CSRPortGuardIntent CSRPortGuardPolicy.
Module CSRPortSyncIdle.
Definition quiet y := active y 11610%num=false \/
 (CSRPortInvalidForms.CSRPortInvalidForms.disabled y /\ active y 19315%num=false).
Definition off x := active x 76042%num=true \/
 (is_zero (Store.acc 79019%num x)=true /\ active x 77895%num=false).
Module Trap.
Import CSRPortTrapIntent CSRPortTrapRelaxed.
Import ActiveTrap.
Lemma silence x s : quiet s -> off x -> RequestsTrap.issue (Some x) s.
Proof.
 move=> Ref Idle.
 have Rsepc : sepc_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (sepc_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - rewrite (CSRPortDeniedTrap.CSRPortDeniedTrap.sepc s Block). unfold CSRPortDeniedTrap.CSRPortDeniedTrap.sepc_rest,branch. rewrite No. by case:(active s 11610%num). }
 have Dsepc : previous (Some x) sepc_issue = None.
 { change (sepc_issue x = None).
   unfold sepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rscause : scause_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (scause_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - rewrite (CSRPortDeniedTrap.CSRPortDeniedTrap.scause s Block). unfold CSRPortDeniedTrap.CSRPortDeniedTrap.scause_rest,branch. rewrite No. by case:(active s 11610%num). }
 have Dscause : previous (Some x) scause_issue = None.
 { change (scause_issue x = None).
   unfold scause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmcause : mcause_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (mcause_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - rewrite (CSRPortDeniedTrap.CSRPortDeniedTrap.mcause s Block). unfold CSRPortDeniedTrap.CSRPortDeniedTrap.mcause_rest,branch. rewrite No. by case:(active s 11610%num). }
 have Dmcause : previous (Some x) mcause_issue = None.
 { change (mcause_issue x = None).
   unfold mcause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmcounteren : mcounteren_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (mcounteren_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - exact (CSRPortDeniedTrap.CSRPortDeniedTrap.mcounteren s Block). }
 have Dmcounteren : previous (Some x) mcounteren_issue = None.
 { change (mcounteren_issue x = None).
   unfold mcounteren_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsTrap.issue.
 split; first (rewrite Rsepc; left; exact Dsepc).
 split; first (rewrite Rscause; left; exact Dscause).
 split; first (rewrite Rmcause; left; exact Dmcause).
 (rewrite Rmcounteren; left; exact Dmcounteren).
Qed.
Print Assumptions silence.
End Trap.
Module Guard.
Import CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardRelaxed.
Import ActiveGuard.
Lemma silence x s : quiet s -> off x -> RequestsGuard.issue (Some x) s.
Proof.
 move=> Ref Idle.
 have Rmepc : mepc_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (mepc_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - rewrite (CSRPortDeniedGuard.CSRPortDeniedGuard.mepc s Block). unfold CSRPortDeniedGuard.CSRPortDeniedGuard.mepc_rest,branch. rewrite No. by case:(active s 11610%num). }
 have Dmepc : previous (Some x) mepc_issue = None.
 { change (mepc_issue x = None).
   unfold mepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     unfold choose. rewrite Trap.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmtvec : mtvec_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (mtvec_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - exact (CSRPortDeniedGuard.CSRPortDeniedGuard.mtvec s Block). }
 have Dmtvec : previous (Some x) mtvec_issue = None.
 { change (mtvec_issue x = None).
   unfold mtvec_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmideleg : mideleg_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (mideleg_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - exact (CSRPortDeniedGuard.CSRPortDeniedGuard.mideleg s Block). }
 have Dmideleg : previous (Some x) mideleg_issue = None.
 { change (mideleg_issue x = None).
   unfold mideleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmedeleg : medeleg_reference s = None.
 { case:Ref=>[Low|[Block No]].
   - change (medeleg_enabled s (active s 11610%num) = None). rewrite Low. reflexivity.
   - exact (CSRPortDeniedGuard.CSRPortDeniedGuard.medeleg s Block). }
 have Dmedeleg : previous (Some x) medeleg_issue = None.
 { change (medeleg_issue x = None).
   unfold medeleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. destruct Idle as [Reset|[Write Trap]].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 unfold RequestsGuard.issue.
 split; first (rewrite Rmepc; left; split; [exact Dmepc|exact Logic.I]).
 split; first (rewrite Rmtvec; left; split; [exact Dmtvec|exact Logic.I]).
 split; first (rewrite Rmideleg; left; split; [exact Dmideleg|exact Logic.I]).
 (rewrite Rmedeleg; left; split; [exact Dmedeleg|exact Logic.I]).
Qed.
Print Assumptions silence.
End Guard.
End CSRPortSyncIdle.
