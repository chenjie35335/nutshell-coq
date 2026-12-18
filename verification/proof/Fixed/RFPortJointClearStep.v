From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointBusyValid RFPortJointBusyOrigin RFPortJointLaunch
 RFPortJointClockEX RFPortJointClockHold RFPortJointClockLSU RFPortJointClockPending
 CSRPortIssueCapture CSRPortIssueRegisters LSURequestCapture.
From NutFixed Require Import RFPortJointBusyStep RFPortJointAlignFault RFPortJointAlignHeld
 RFPortJointFlushLine RFPortJointFlushStart.
Module RFJointClearStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointBusyOrigin RFJointBusyStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition resident x:=owner x /\ is_zero (Store.acc 8981%num x)=true /\ Store.acc 80513%num x=[::true].
Section Edge.
Context {choices p0 older i0 s0} (v:edge_view choices p0 older i0 s0).
Local Notation x:=(lane_store v).
Theorem source init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs older ->
 pending (C.next_registers (view_state v)) ->
 (pending x -> resident x) -> Store.acc 80153%num x=zeros 3 -> resident x.
Proof.
 move=> Init Exec Busy Prev Idle.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [_ Reason]:=origin choices init start xs p0 older i0 s0 v Init Exec Busy.
 case:Reason=>[Wait|Sent];first exact (Prev Wait).
 have [Request [LD [ST _]]]:=LSURequestCapture.LSURequestCapture.source choices init start xs p0 older i0 s0 v Init Exec Sent.
 exact (conj (RFJointLaunch.accepted Snap Idle Request)
     (conj (RFJointFlushStart.clear Snap Idle Request) (proj1 (RFJointAlignFault.alignment Snap) Request LD ST))).
Qed.
Lemma normal: resident x -> Store.acc 80464%num x=[::false] -> regular x.
Proof.
 move=> [_ [Clear Good]] Page.
 exact (conj Clear (conj Page (proj2 (RFJointAlignFault.alignment (PCPortRegisters.PCPortRegisters.snap v)) Good))).
Qed.
Context {p1 i1 s1} (w:edge_view choices p1 s0 i1 s1).
Local Notation y:=(lane_store w).
Theorem keep init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs older ->
 pending (C.next_registers (view_state v)) ->
 (pending x -> resident x) -> Store.acc 80153%num x=zeros 3 ->
 Store.acc 80211%num x=[::false] -> Store.acc 80464%num x=[::false] ->
 Store.acc 80153%num y=zeros 3 -> resident y.
Proof.
 move=> Init Exec Busy Prev Idle SC PF Next.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Own:=source _ _ _ Init Exec Busy Prev Idle.
 have Reg:=normal Own PF.
 have [Here [Hold [There _]]]:=transfer v w _ _ _ Init Exec Busy (fun _=>proj1 Own) Idle SC Reg.
 have Silent:is_zero (Store.acc 8924%num x)=true by rewrite Hold.
 have Stop:is_zero (Store.acc 8856%num x)=true.
 { case Test:(is_zero _);first reflexivity.
   have Out:=RFJointClockEX.lane Snap (proj2 Here) Test.
   have Off:is_zero (Store.acc 80211%num x)=true by rewrite SC.
   have [_ [_ [LD ST]]]:=Reg.
   have Valid:=RFJointClockLSU.normal Snap Idle Off PF LD ST Out.
   exfalso. apply Busy.
   exact (RFJointClockPending.consumed choices init start xs p0 older i0 s0 v Init Exec PF LD ST Valid). }
 exact (conj There (conj (RFJointFlushLine.blocked v w Stop)
    (Logic.eq_trans (RFJointAlignHeld.stable v w Idle Next Silent) (proj2 (proj2 Own))))).
Qed.
End Edge.
Print Assumptions keep.
End RFJointClearStep.
