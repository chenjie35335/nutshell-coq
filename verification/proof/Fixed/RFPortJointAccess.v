From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import FixedCSRCommon FixedCSRReadResult CSRPortOpcode CSRPortData CSRPortALU CSRPortTransaction CSRPortPlainIdle.
From NutFixed Require Import CheckerSnapshot FixedCSRAllowed FixedCSRPermit FixedCSRPresence FixedCSRImplemented.
Module RFJointAccess.
Definition output:=FixedCSRReadResult.FixedCSRReadResult.gpr.
Definition signal:=FixedCSRPermit.FixedCSRPermit.legal.
Definition valid k r:=(row_data r!=output k) || (signal k \in row_flags r).
Lemma tags k:all (valid k) writes.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp lanes R.eval_module writes.
Lemma scan k cfg s rows:all (valid k) rows -> RFEffect.winner cfg s rows=Some (output k) ->
 CSRPortData.CSRPortData.active s (signal k)=true.
Proof.
 elim:rows=>[|r tail IH];first by move=> _.
 move/andP=> [V T]. cbn [RFEffect.winner].
 case E:(row_active cfg s r);last exact (IH T).
 move=> Hit. have Eq:=Some_inj Hit.
 rewrite /valid Eq eqxx /= in V.
 move/andP:E=>[G _]. exact (elimT allP G (signal k) V).
Qed.
Theorem permissions {choices phase states state te}
 (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) k e :
 let s:=C.current_values state in
 selected e s=Some (output k) ->
 FixedCSRAllowed.FixedCSRAllowed.invalid s k=false /\
 FixedCSRReadResult.FixedCSRReadResult.implemented (Store.acc 19671%num s).
Proof.
 move=> s. unfold selected.
 case Live:(is_zero (Store.acc 11610%num s));first by [].
 move=> Sel. have Active:=scan k _ _ _ (tags k) Sel.
 have Legal:=FixedCSRAllowed.FixedCSRAllowed.actual snap k.
 change (Store.acc (signal k) s=[::~~FixedCSRAllowed.FixedCSRAllowed.invalid s k]) in Legal.
 have Clear:FixedCSRAllowed.FixedCSRAllowed.invalid s k=false.
 { case B:(FixedCSRAllowed.FixedCSRAllowed.invalid s k);last reflexivity.
   rewrite B in Legal. rewrite /CSRPortData.CSRPortData.active Legal in Active. discriminate. }
 split;first exact Clear.
 rewrite /FixedCSRAllowed.FixedCSRAllowed.invalid /FixedCSRAllowed.FixedCSRAllowed.absent in Clear.
 have Hit:(Store.acc 19671%num s \in FixedCSRPresence.FixedCSRPresence.keys).
 { case B:(_ \in _)=>//. rewrite B orbT in Clear. discriminate. }
 change (List.In (Store.acc 19671%num s) FixedCSRPresence.FixedCSRPresence.keys).
 move:Hit. generalize FixedCSRPresence.FixedCSRPresence.keys.
 elim=>[|x xs IH] //=. rewrite inE. move/orP=> [/eqP ->|Q]; [by left|right;exact (IH Q)].
Qed.
Print Assumptions permissions.
End RFJointAccess.
