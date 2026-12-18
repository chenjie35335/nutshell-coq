From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.

From NutFixed Require Import CSRPortArithmetic CSRPortALU CSRPortDecode CSRPortActivity CSRPortData CSRPortWrites CSRPortTrapLogic CSRPortWindow CSRPortRequestsState.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortDecode.CSRPortDecode CSRPortActivity.CSRPortActivity CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
From NutFixed Require Import CSRPortIRQ CSRPortIRQIntent CSRPortIRQPolicy CSRPortIRQCones.
From NutFixed Require Import CSRPortActiveState CSRPortIssueEnable CSRPortDeniedIRQ CSRPortInvalidForms
 CSRPortPlainOther CSRPortPlainIdle CheckerRows CheckerSnapshot.
Module CSRPortIRQIdle.
Import ActiveIRQ CSRPortIRQInstructions CSRPortIRQPolicy CSRPortIRQHistory CSRPortIRQRelaxed CheckerRows.CheckerRows.
Module D := CSRPortDeniedIRQ.CSRPortDeniedIRQ.
Module I := CSRPortInvalidForms.CSRPortInvalidForms.
Definition quiet s := active s 11610%num = false \/ I.disabled s.
Lemma unrelated s : CSRPortPlainOther.CSRPortPlainOther.unrelated s -> quiet s.
Proof. move=> [Off|Miss]; first by left. right. move=> g. by rewrite (Miss g). Qed.
Lemma deny {choices phase states st te}
 (snap:S.snapshot choices phase states st te) s :
 let x:=C.current_values st in
 CSRPortPlainOther.CSRPortPlainOther.disabled (Some x) ->
 quiet s -> RequestsIRQ.issue (Some x) s.
Proof.
 move=> x Idle Ref.
 have IPeq:Store.acc 78923%num x=Store.acc 79019%num x := proj2 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 have Rsatp : satp_reference s = None.
 { case:Ref=>[Ref|G];last exact (D.satp s G). change (satp_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsatp : previous (Some x) satp_issue = None.
 { change (satp_issue x = None).
   unfold satp_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rmisa : misa_reference s = None.
 { case:Ref=>[Ref|G];last exact (D.misa s G). change (misa_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dmisa : previous (Some x) misa_issue = None.
 { change (misa_issue x = None).
   unfold misa_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rsie : sie_reference s = None.
 { case:Ref=>[Ref|G];last exact (D.sie s G). change (sie_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsie : previous (Some x) sie_issue = None.
 { change (sie_issue x = None).
   unfold sie_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite !(disabled _ _ Write). reflexivity. }
 have Rsip : sip_reference s = None.
 { case:Ref=>[Ref|G];last exact (D.sip s G). change (sip_enabled s (active s 11610%num) = None). rewrite Ref. reflexivity. }
 have Dsip : previous (Some x) sip_issue = None.
 { change (sip_issue x = None).
   unfold sip_issue, CSRPortWindow.CSRPortWindow.reset. case:Idle=>[Reset|Write].
   - rewrite Reset. reflexivity.
   - case:(active x 76042%num); first reflexivity.
     rewrite IPeq !(disabled _ _ Write). reflexivity. }
 unfold RequestsIRQ.issue.
 split; first (rewrite Rsatp; left; split; [exact Dsatp|exact Logic.I]).
 split; first (rewrite Rmisa; left; split; [exact Dmisa|exact Logic.I]).
 split; first (rewrite Rsie; left; split; [exact Dsie|exact Logic.I]).
 (rewrite Rsip; left; split; [exact Dsip|exact Logic.I]).
Qed.
Print Assumptions deny.
End CSRPortIRQIdle.
