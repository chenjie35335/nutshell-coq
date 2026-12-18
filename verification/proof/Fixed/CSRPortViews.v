From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import CSRPortPhysical FixedCSRReadResult FixedCSRPlain FixedCSRBank
 FixedCSRRaw FixedCSRConstants FixedCSRReadPorts FixedCSRMaskValue FixedCSRPrefixWires.
Module CSRPortViews.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding
 CSRPortPhysical.CSRPortPhysical.
Inductive port:= Sstatus | Sie.
Definition number p:=match p with Sstatus=>256 | Sie=>260 end.
Definition row p:=match p with Sstatus=>RMstatus | Sie=>RSie end.
Definition mask p:=match p with Sstatus=>Wire 79415%num | Sie=>Lit 10 [::false;true;false;false;false;true;false;false;false;true] end.
Definition bits64 p:=match p with Sstatus=>[::false;true;false;false;false;true;false;false;true;false;false;false;false;true;true;true;true;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true] | Sie=>[::false;true;false;false;false;true;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false] end.
Definition addr p:=from_nat 12 (number p).
Definition project p x:=low 64 (andB x (bits64 p)).
Definition expression := (@Eprim_binop VarOrder.T Bor (@Econst VarOrder.T (Fuint 20) [:: false; true; false; false; false; true; false; false; true; false; false; false; false; true; true; false; false; false; true; true]) (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true])).
Lemma installed:hit 79415%num expression.
Proof. vm_compute;reflexivity. Qed.
Definition picked p := D.lookup (from_nat 12 (number p)) entries.
Lemma located p : match picked p with
 | None => False
 | Some r => D.pw r = 64 /\ D.rw r = 64 /\ D.raw r = register (row p) /\ D.mask r = mask p
 end.
Proof. destruct p;vm_compute; repeat split; reflexivity. Qed.
Lemma raw_field k : FixedCSRBank.FixedCSRBank.lookup (addr k)
 (FixedCSRRaw.FixedCSRRaw.rows FixedCSRReadPorts.FixedCSRReadPorts.ReadRW) =
 Some (FixedCSRBank.FixedCSRBank.Wire (raw (row k))).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma visible_mask k : FixedCSRMaskValue.FixedCSRMaskValue.lookup (addr k)
 FixedCSRConstants.FixedCSRConstants.entries=bits64 k.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma visible p : zext (64-D.mw (mask p)) (field_val s (mask p))=bits64 p.
Proof.
 destruct p;last reflexivity.
 have [_ K]:=read snap _ _ installed Logic.eq_refl.
 change (Store.acc 79415%num s=bits64 Sstatus) in K.
 change (zext 0 (Store.acc 79415%num s)=bits64 Sstatus). by rewrite zext0 K.
Qed.
Lemma dut p : D.pick s (picked p) = project p (CSRPortData.CSRPortData.read s (register (row p))).
Proof.
 have Spec:=located p. case Eq:(picked p)=>[r|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 change (D.projection s r = project p (C.fit (Fuint 64) (Store.acc (register (row p)) s))).
 rewrite /D.projection /D.portion /D.source /D.visible PW RW Raw Mask (visible p) subnn !zext0.
 rewrite /project dut_fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 by rewrite FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
Qed.
Lemma reference p : FixedCSRReadResult.FixedCSRReadResult.visible s (addr p) =
 project p (CSRPortData.CSRPortData.read s (spec (row p))).
Proof.
 rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old raw_field visible_mask.
 change (low 64 (C.fit (Fuint 64) (andB (zext 0 (low 64 (low 64 (Store.acc (raw (row p)) s)))) (zext 0 (bits64 p)))) =
 project p (C.fit (Fuint 64) (Store.acc (spec (row p)) s))).
 rewrite (current snap (row p)) /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm
 /project !zext0 !dut_fit_uint_low !FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
 reflexivity.
Qed.
End Runtime.
Print Assumptions dut.
Print Assumptions reference.
End CSRPortViews.
