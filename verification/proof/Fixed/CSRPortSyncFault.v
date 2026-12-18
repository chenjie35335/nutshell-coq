From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortDecode
 CSRPortTransaction CSRPortALU CSRPortOpcode CSRPortPlainFrame CSRPortPlainAccess CSRPortPlainEnable
 CSRPortWritePolicy CSRPortPlainMatch CSRPortIRQRoute CSRPortPermission CSRPortSelectors
 CSRPortIssueEnable CSRPortPrivCheck CSRPortInvalidForms CSRPortSilent FixedCSRAllowed.
From NutFixed Require Import CSRPortSoftware CSRPortTrap CSRPortTrapRoute CSRPortGuard CSRPortGuardIntent CSRPortGuardPolicy CSRPortGuardRoute CSRPortRequestsTrap.
From NutFixed Require Import CSRPortSyncCells CSRPortSyncEvents CSRPortPlainOther CSRPortActivity FixedCSRGuards.
Module CSRPortSyncFault.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortSyncCells.CSRPortSyncCells CSRPortSyncEvents.CSRPortSyncEvents.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition excluded y f := forall n, List.In n addresses -> CSRPortWritePolicy.CSRPortWritePolicy.hit y n = true -> CSRPortWritePolicy.CSRPortWritePolicy.permit f y=false.
Lemma cutoff {choices phase states st te} (snap:S.snapshot choices phase states st te) f :
 let y:=C.current_values st in
 (selected y -> denied y=false -> requests_write f y=true -> False) -> excluded y f.
Proof.
 move=> y Limit n Member Hit.
 have Addr:=selected_address y n (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) Hit.
 have Write:=proj1 (supported _ Member).
 have P:CSRPortWritePolicy.CSRPortWritePolicy.permit f y=(~~denied y && requests_write f y):=CSRPortPermission.CSRPortPermission.access snap f n Write Addr.
 rewrite P. case Bad:(denied y);first reflexivity.
 case Request:(requests_write f y);last reflexivity.
 exfalso. refine (Limit _ Bad Request). exists n. exact (conj Member Hit).
Qed.
Module TrapFault.
Import CSRPortTrap.CSRPortTrapIntent CSRPortTrapRelaxed.
Lemma quiet x y f : fetched f y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 clear x y -> excluded y f -> RequestsTrap.issue (Some x) y.
Proof.
 move=> [Live Code] Idle [Clear NoneY] Cut. have Miss:=NoneY Live.
 have Skip n (Member:List.In n addresses):
    (if CSRPortWritePolicy.CSRPortWritePolicy.permit f y then CSRPortTrapRoute.CSRPortTrapRoute.slot y n (CSRPortOpcode.CSRPortOpcode.drive f y) None else None)=None.
 { unfold CSRPortTrapRoute.CSRPortTrapRoute.slot. case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n);last by case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
   by rewrite (Cut n Member Hit). }
 have Dsepc:previous (Some x) sepc_issue=None.
 { change (sepc_issue x=None).
   unfold sepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     unfold choose. rewrite Clear. rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 have Dscause:previous (Some x) scause_issue=None.
 { change (scause_issue x=None).
   unfold scause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     unfold choose. rewrite Clear. rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 have Dmcause:previous (Some x) mcause_issue=None.
 { change (mcause_issue x=None).
   unfold mcause_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     unfold choose. rewrite Clear. rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 have Dmcounteren:previous (Some x) mcounteren_issue=None.
 { change (mcounteren_issue x=None).
   unfold mcounteren_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 unfold RequestsTrap.issue.
 rewrite (CSRPortTrapRoute.CSRPortTrapRoute.sepc_ref y f Live Miss Code) (Skip 321 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 rewrite (CSRPortTrapRoute.CSRPortTrapRoute.scause_ref y f Live Miss Code) (Skip 322 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 rewrite (CSRPortTrapRoute.CSRPortTrapRoute.mcause_ref y f Live Miss Code) (Skip 834 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 rewrite (CSRPortTrapRoute.CSRPortTrapRoute.mcounteren_ref y f Live Miss Code) (Skip 774 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 split;[left|split;[left|split;left]].
 - exact Dsepc.
 - exact Dscause.
 - exact Dmcause.
 - exact Dmcounteren.
Qed.
Print Assumptions quiet.
End TrapFault.
Module GuardFault.
Import CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardRelaxed.
Lemma quiet x y f : fetched f y -> CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 clear x y -> excluded y f -> RequestsGuard.issue (Some x) y.
Proof.
 move=> [Live Code] Idle [Clear NoneY] Cut. have Miss:=NoneY Live.
 have Skip n (Member:List.In n addresses):
    (if CSRPortWritePolicy.CSRPortWritePolicy.permit f y then CSRPortGuardRoute.CSRPortGuardRoute.slot y n (CSRPortOpcode.CSRPortOpcode.drive f y) None else None)=None.
 { unfold CSRPortGuardRoute.CSRPortGuardRoute.slot. case Hit:(CSRPortWritePolicy.CSRPortWritePolicy.hit y n);last by case:(CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
   by rewrite (Cut n Member Hit). }
 have Dmepc:previous (Some x) mepc_issue=None.
 { change (mepc_issue x=None).
   unfold mepc_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     unfold choose. rewrite Clear. rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 have Dmtvec:previous (Some x) mtvec_issue=None.
 { change (mtvec_issue x=None).
   unfold mtvec_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 have Dmideleg:previous (Some x) mideleg_issue=None.
 { change (mideleg_issue x=None).
   unfold mideleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 have Dmedeleg:previous (Some x) medeleg_issue=None.
 { change (medeleg_issue x=None).
   unfold medeleg_issue, CSRPortTrapLogic.CSRPortTrapLogic.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num);first reflexivity.
     rewrite !(CSRPortActivity.CSRPortActivity.disabled _ _ Write). reflexivity. }
 unfold RequestsGuard.issue.
 rewrite (CSRPortGuardRoute.CSRPortGuardRoute.mepc_ref y f Live Miss Code) (Skip 833 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 rewrite (CSRPortGuardRoute.CSRPortGuardRoute.mtvec_ref y f Live Miss Code) (Skip 773 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 rewrite (CSRPortGuardRoute.CSRPortGuardRoute.mideleg_ref y f Live Miss Code) (Skip 771 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 rewrite (CSRPortGuardRoute.CSRPortGuardRoute.medeleg_ref y f Live Miss Code) (Skip 770 ltac:(unfold addresses;cbn [List.In];repeat first [left;reflexivity|right])).
 split;[left|split;[left|split;left]].
 - exact (conj Dmepc Logic.I).
 - exact (conj Dmtvec Logic.I).
 - exact (conj Dmideleg Logic.I).
 - exact (conj Dmedeleg Logic.I).
Qed.
Print Assumptions quiet.
End GuardFault.
Print Assumptions cutoff.
End CSRPortSyncFault.
