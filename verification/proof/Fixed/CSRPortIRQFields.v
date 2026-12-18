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
From NutFixed Require Import CSRPortArithmetic CSRPortIRQPolicy CSRPortIRQPorts CSRPortIRQMasks.
Module CSRPortIRQFields.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding
 CSRPortPhysical.CSRPortPhysical.
Inductive port:= ISA | MIE | SIP | MIP.
Definition number p:=match p with ISA=>769 | MIE=>772 | SIP=>324 | MIP=>836 end.
Definition row p:=match p with ISA=>RMisa | MIE=>RSie | SIP | MIP=>RSip end.
Definition mask p:=match p with ISA=>Wire 79385%num | MIE=>Wire 79405%num | SIP=>Lit 10 [::false;true;false;false;false;true;false;false;false;true] | MIP=>Wire 79364%num end.
Definition rawid p:=match p with ISA | MIE=>register (row p) | SIP=>79420%num | MIP=>79365%num end.
Definition width p:=match p with ISA | MIE=>64 | _=>12 end.
Definition pw p:=match p with SIP=>12 | _=>64 end.
Definition bits64 p:=match p with ISA=>[::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true] | SIP=>[::false;true;false;false;false;true;false;false;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false] | MIE| MIP=>CSRPortIRQMasks.CSRPortIRQMasks.machine_mask end.
Definition addr p:=from_nat 12 (number p).
Definition project p x:=low 64 (andB x (bits64 p)).
Definition supervisor := [::false;true;false;false;false;true;false;false;false;true;false;false].
Definition exposed p (x:bits) :=match p with
 | ISA|MIE=> x
 | MIP=>zext 52 (low 12 x)
 | SIP=>zext 52 (low 12 (andB (low 12 x) supervisor))
 end.
Definition shape p (x:bits):=match p with
 | ISA=>x=CSRPortIRQPorts.CSRPortIRQPorts.misa_reset
 | _ => CSRPortIRQPolicy.CSRPortIRQPolicy.machine x
 end.
Lemma agrees p x: shape p x -> exposed p x=project p x.
Proof.
 destruct p.
 - by move=> ->.
 - move=> H. symmetry. unfold project. rewrite -dut_fit_uint_low.
   exact (CSRPortIRQPolicy.CSRPortIRQPolicy.machine_flags _ H).
 - move=> [a [b [c [d [e [f ->]]]]]].
   by case:a;case:b;case:c;case:d;case:e;case:f.
 - move=> H. have Clear:=CSRPortIRQPolicy.CSRPortIRQPolicy.machine_flags _ H.
   unfold project. rewrite -dut_fit_uint_low.
   change (zext 52 (low 12 x)=CSRPortArithmetic.CSRPortArithmetic.inter x CSRPortIRQMasks.CSRPortIRQMasks.machine_mask). rewrite Clear.
   move:H=> [a [b [c [d [e [f ->]]]]]]. reflexivity.
Qed.
Definition full := @Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true])
 (@Econst VarOrder.T (Fuint 64) (ones 64)) (@Econst VarOrder.T (Fuint 64) (zeros 64)).
Lemma masks : hit 79385%num full /\ hit 79405%num full /\ hit 79364%num full.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition picked p := D.lookup (from_nat 12 (number p)) entries.
Lemma located p : match picked p with
 | None => False
 | Some r => D.pw r = pw p /\ D.rw r = width p /\ D.raw r = rawid p /\ D.mask r = mask p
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
Print Assumptions agrees.
Print Assumptions reference.
End CSRPortIRQFields.
