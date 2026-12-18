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
From NutFixed Require Import CSRPortSoftware CSRPortStateBranches CSRPortStatusPolicy
 CSRPortRequestsState FixedCSRGuards CSRPortLegalBits CSRPortIRQPolicy.
Module CSRPortStatePair.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTransaction.CSRPortTransaction
 CSRPortPlainAccess.CSRPortPlainAccess CSRPortStateBranches.CSRPortStateBranches.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition addresses := [::256;768;323;835].
Definition selected y := exists n,List.In n addresses /\ WP.hit y n=true.
Lemma decide y : selected y \/ ~selected y.
Proof.
 unfold selected. case E:(List.existsb (WP.hit y) addresses).
 - left. by apply List.existsb_exists.
 - right. move=> Exists. apply List.existsb_exists in Exists. by rewrite Exists in E.
Qed.
Lemma supported n : List.In n addresses ->
 CSRPortPermission.CSRPortPermission.writable n /\ CSRPortPlainEnable.CSRPortPlainEnable.ordinary n.
Proof.
 unfold addresses;cbn [List.In].
 move=> [<-|[<-|[<-|[<-|FalseCase]]]];last contradiction.
 all: split;vm_compute;reflexivity.
Qed.
Definition safety x y f :=
 Status.safety x y f 256 CSRPortStatusPolicy.CSRPortStatusPolicy.Supervisor /\
 Status.safety x y f 768 CSRPortStatusPolicy.CSRPortStatusPolicy.Machine /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 323 76569%num /\
 CSRPortSoftware.CSRPortSoftware.retained x y f 835 76579%num.
Definition clear x := Status.clear x /\ Value.clear x.
Definition both q y := RequestsStatus.issue q y /\ RequestsValue.issue q y.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation y:=(C.current_values st).
Lemma step x f :
 fetched f y -> CSRPortSelectors.CSRPortSelectors.aligned x y ->
 regular x y -> clear x ->
 (selected y -> CSRPortPlainFrame.CSRPortPlainFrame.frame x y /\ reads f x y /\
 matched f x y /\ privilege_prior x y /\ denied y=false /\ safety x y f) ->
 both (Some x) y.
Proof.
 move=> [_ Code] Addr Ready [Ret Fault] Rule.
 have Sw n (In:List.In n addresses) : switches x y f n.
 { move=> Hit.
   have [Frame [_ [Match [Priv [Good _]]]]]:=Rule (ex_intro _ n (conj In Hit)).
   have [Writable Ordinary]:=supported n In.
   exact (CSRPortSoftware.CSRPortSoftware.normal snap x f n Frame Match Priv Good Writable Ordinary Hit). }
 split.
 - apply (Status.step snap x f Code Ready Ret Addr
    (Sw 256 ltac:(by left)) (Sw 768 ltac:(right;by left))).
   + move=> Hit. have In:List.In 256 addresses by left.
     have [_ [_ [_ [_ [_ [Guard _]]]]]]:=Rule (ex_intro _ 256 (conj In Hit)).
     exact (Guard Hit).
   + move=> Hit. have In:List.In 768 addresses by right;left.
     have [_ [_ [_ [_ [_ [_ [Guard _]]]]]]]:=Rule (ex_intro _ 768 (conj In Hit)).
     exact (Guard Hit).
 - apply (Value.step snap x f Code Ready Fault Addr
    (Sw 323 ltac:(do 2 right;by left)) (Sw 835 ltac:(do 3 right;by left))).
   + move=> Hit Readonly. have In:List.In 323 addresses by do 2 right;left.
     have [Frame [Read [_ [_ [_ [_ [_ [Prior _]]]]]]]]:=Rule (ex_intro _ 323 (conj In Hit)).
     exact (CSRPortIRQPolicy.unchanged_read _ _
       (CSRPortSoftware.CSRPortSoftware.passive x y f 323 76569%num Frame Read Prior Hit Readonly)).
   + move=> Hit Readonly. have In:List.In 835 addresses by do 3 right;left.
     have [Frame [Read [_ [_ [_ [_ [_ [_ Prior]]]]]]]]:=Rule (ex_intro _ 835 (conj In Hit)).
     exact (CSRPortIRQPolicy.unchanged_read _ _
       (CSRPortSoftware.CSRPortSoftware.passive x y f 835 76579%num Frame Read Prior Hit Readonly)).
Qed.
End Snap.
Print Assumptions step.
End CSRPortStatePair.
