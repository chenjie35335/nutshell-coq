From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortMuxLogic EventPortMuxCertificate.
From NutFixed Require Import EventPortShared CSRPortFaultFold CSRPortFaultGate CSRPortFaultTests
 FixedCSRSelect FixedCSRAllowed FixedCSRImplemented FixedCSRCommon.
From NutFixed Require Import CSRPortFaultBlank CSRPortFaultStatic.
Module CSRPortFaultDecision.
Import FixedCSRCommon.FixedCSRCommon CSRPortFaultStatic.CSRPortFaultStatic
 CSRPortFaultFold.CSRPortFaultFold EventPortMuxLogic.EventPortMuxLogic.
Local Notation op:=FixedCSRSelect.FixedCSRSelect.op.
Local Notation litcode:=FixedCSRSelect.FixedCSRSelect.literal32.
Local Notation hit:=FixedCSRSelect.FixedCSRSelect.active.
Definition apart f := match f with
 | RW=>[::RS;RC;RWI;RSI;RCI]
 | RS=>[::RW;RC;RWI;RSI;RCI]
 | RC=>[::RW;RS;RWI;RSI;RCI]
 | RWI=>[::RW;RS;RC;RSI;RCI]
 | RSI=>[::RW;RS;RC;RWI;RCI]
 | RCI=>[::RW;RS;RC;RWI;RSI]
 end.
Lemma positive:all (fun i=>i != 0%num) CSRPortFaultTests.CSRPortFaultTests.others.
Proof. vm_compute;reflexivity. Qed.
Lemma indices f:others f=map op (apart f).
Proof. by destruct f. Qed.
Lemma exclusive f:all (fun k=>litcode k != litcode f) (apart f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp EventPortShared.EventPortShared.gates.
Section Runtime.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma alternative f:hit s f=true -> controls s (others f) false.
Proof.
 move=> /eqP Eq. rewrite indices.
 have Ex:forall xs:seq form,all (fun k=>litcode k != litcode f) xs -> controls s (map op xs) false.
 { elim=>[|k tl IH];first by move=> _ i [].
   move=> /andP[D Rest] i [<-|In];last exact (IH Rest _ In).
   rewrite /test (FixedCSRSelect.FixedCSRSelect.actual snap) /hit -Eq (negbTE D). by destruct k. }
 exact (Ex _ (exclusive f)).
Qed.
Theorem ordinary f : hit s f=true -> FixedCSRAllowed.FixedCSRAllowed.invalid s f=false ->
 test s 11610%num=true -> read s 65828%num=false -> read s 19315%num=false.
Proof.
 move=> Sel Legal Commit Page.
 have [Fault Has]:=CSRPortFaultGate.CSRPortFaultGate.controls snap f Legal.
 have On:test s (allow f)=true.
 { unfold allow,test. rewrite Has. by destruct f. }
 have Deny:controls s (off f) false.
 { apply pair.
   - move=> i [<-|[<-|In]].
     + exact (CSRPortFaultBlank.CSRPortFaultBlank.blank snap f Sel).
     + unfold test,reject. rewrite Fault. by destruct f.
     + exact (alternative f Sel _ In).
   - move=> i In. rewrite /test (CSRPortFaultTests.CSRPortFaultTests.clear snap f Sel _ In).
     case:ifP=> H;last reflexivity.
     have H0:=eqP H. subst i.
     have Bad:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positive In.
     by vm_compute in Bad. }
 have Init:valid s [::0%num;65189%num].
 { move=> i [<-|[<-|[]]];first reflexivity. exact (fetch snap Commit Page). }
 have End:=CSRPortFaultFold.CSRPortFaultFold.sound _ _ _ _ _ (single _ _ _ On) Deny Init
   (EventPortShared.EventPortShared.actual snap).
 exact (End _ (in_seq _ _ _ (done_flag f))).
Qed.
End Runtime.
Print Assumptions ordinary.
End CSRPortFaultDecision.
