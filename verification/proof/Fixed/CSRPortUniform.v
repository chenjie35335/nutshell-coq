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
Module CSRPortUniform.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding
 CSRPortPhysical.CSRPortPhysical.
Inductive port := USatp | USepc | UScause | UMcause | UMcounteren | UMideleg | UMedeleg | UMstatus | UStval | UMtval.
Definition row p := match p with | USatp=>RSatp | USepc=>RSepc | UScause=>RScause | UMcause=>RMcause | UMcounteren=>RMcounteren | UMideleg=>RMideleg | UMedeleg=>RMedeleg | UMstatus=>RMstatus | UStval=>RStval | UMtval=>RMtval end.
Definition number p := match p with | USatp=>384 | USepc=>321 | UScause=>322 | UMcause=>834 | UMcounteren=>774 | UMideleg=>771 | UMedeleg=>770 | UMstatus=>768 | UStval=>323 | UMtval=>835 end.
Definition mask p := match p with | USatp=>(79474%num) | USepc=>(79444%num) | UScause=>(79299%num) | UMcause=>(79439%num) | UMcounteren=>(79434%num) | UMideleg=>(79349%num) | UMedeleg=>(79454%num) | UMstatus=>(79380%num) | UStval=>(79390%num) | UMtval=>(79314%num) end.
Definition addr p:=from_nat 12 (number p).
Definition full := @Emux VarOrder.T (@Econst VarOrder.T (Fuint 1) [::true])
 (@Econst VarOrder.T (Fuint 64) (ones 64)) (@Econst VarOrder.T (Fuint 64) (zeros 64)).
Lemma masks p : hit (mask p) full.
Proof. destruct p;vm_compute;reflexivity. Qed.
Definition picked p := D.lookup (from_nat 12 (number p)) entries.
Lemma located p : match picked p with
 | None => False
 | Some r => D.pw r = 64 /\ D.rw r = 64 /\ D.raw r = register (row p) /\ D.mask r = Wire (mask p)
 end.
Proof. destruct p;vm_compute; repeat split; reflexivity. Qed.
Lemma raw_field k : FixedCSRBank.FixedCSRBank.lookup (addr k)
 (FixedCSRRaw.FixedCSRRaw.rows FixedCSRReadPorts.FixedCSRReadPorts.ReadRW) =
 Some (FixedCSRBank.FixedCSRBank.Wire (raw (row k))).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma visible_mask k : FixedCSRMaskValue.FixedCSRMaskValue.lookup (addr k)
 FixedCSRConstants.FixedCSRConstants.entries=ones 64.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma dut p : D.pick s (picked p) = CSRPortData.CSRPortData.read s (register (row p)).
Proof.
 have [_ M]:=read snap _ _ (masks p) Logic.eq_refl.
 change (Store.acc (mask p) s = ones 64) in M.
 change (D.pick s (picked p) = C.fit (Fuint 64) (Store.acc (register (row p)) s)).
 have Spec:=located p. case Eq:(picked p)=>[r|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 change (D.projection s r = C.fit (Fuint 64) (Store.acc (register (row p)) s)).
 rewrite /D.projection /D.portion /D.source /D.visible PW RW Raw Mask.
 cbn [D.mw field_val]. rewrite M subnn !zext0 dut_fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have O:low 64 (ones 64) = ones 64 by reflexivity. rewrite O.
 have Keep:=andB1 (low 64 (Store.acc (register (row p)) s)). rewrite size_low in Keep. exact Keep.
Qed.
Lemma reference p : FixedCSRReadResult.FixedCSRReadResult.visible s (addr p) =
 CSRPortData.CSRPortData.read s (spec (row p)).
Proof.
 rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old
  raw_field visible_mask FixedCSRPlain.FixedCSRPlain.unmask.
 change (low 64 (low 64 (Store.acc (raw (row p)) s))=C.fit (Fuint 64) (Store.acc (spec (row p)) s)).
 rewrite (current snap (row p)) /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm
  !dut_fit_uint_low !FixedCSRPrefixWires.FixedCSRPrefixWires.twice. reflexivity.
Qed.
End Runtime.
Print Assumptions dut.
Print Assumptions reference.
End CSRPortUniform.
