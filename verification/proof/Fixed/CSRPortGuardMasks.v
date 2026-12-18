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
From NutFixed Require Import CSRPortReserved.
Module CSRPortGuardMasks.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding
 CSRPortPhysical.CSRPortPhysical CSRPortReserved.CSRPortReserved.
Inductive port := EPC | VEC.
Definition row p := match p with EPC=>RMepc | VEC=>RMtvec end.
Definition number p := match p with EPC=>833 | VEC=>773 end.
Definition mask p := match p with EPC=>79319%num | VEC=>79410%num end.
Definition bit p := match p with EPC=>0 | VEC=>1 end.
Definition readable p:=match p with EPC=>epc_mask | VEC=>vec_mask end.
Lemma preserve p b: size b = 64 -> nth false b (bit p)=false -> andB b (readable p)=b.
Proof.
 destruct p.
 - case:b=>[|x xs] //= Size ->.
   have Len:size xs = 63 by injection Size.
   have Eq:=andB1 xs. rewrite Len in Eq.
   change (andB (false::xs) (false::ones 63)=false::xs). by rewrite andB_cons Eq.
 - case:b=>[|x [|y xs]] //= Size ->.
   have Len:size xs = 62 by injection Size.
   have Eq:=andB1 xs. rewrite Len in Eq.
   change (andB (x::false::xs) (true::false::ones 62)=x::false::xs).
   rewrite !andB_cons Eq. by case:x.
Qed.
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
 FixedCSRConstants.FixedCSRConstants.entries=readable k.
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
Lemma reference p :
 nth false (CSRPortData.CSRPortData.read s (spec (row p))) (bit p)=false ->
 FixedCSRReadResult.FixedCSRReadResult.visible s (addr p) =
 CSRPortData.CSRPortData.read s (spec (row p)).
Proof.
 move=> Clear.
 pose b:=CSRPortData.CSRPortData.read s (spec (row p)).
 have Size:size b= 64 by rewrite /b /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm dut_fit_uint_low size_low.
 have Keep:=preserve p b Size Clear.
 rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old raw_field visible_mask.
 change (low 64 (C.fit (Fuint 64) (andB (zext 0 (low 64 (low 64 (Store.acc (raw (row p)) s)))) (zext 0 (readable p))))=b).
 rewrite (current snap (row p)) !zext0 dut_fit_uint_low.
 change (low 64 (low 64 (andB (low 64 (low 64 b)) (readable p)))=b).
 by rewrite !(D.trim b Size) Keep !(D.trim b Size).
Qed.
End Runtime.
Print Assumptions dut.
Print Assumptions reference.
End CSRPortGuardMasks.
