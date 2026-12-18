From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRStateFrame FixedCSRImplemented FixedCSRWriterBindings
 FixedCSRBank FixedCSRMaskValue FixedCSRConstants FixedCSRRaw FixedCSRXLen
 FixedCSRReadPorts FixedCSRReadResult FixedCSRPrefixWires.
Module FixedCSRPlain.
Import FixedCSRWriterBindings.FixedCSRWriterBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation register := FixedCSRStateFrame.FixedCSRStateFrame.register.
Local Notation result := FixedCSRReadPorts.FixedCSRReadPorts.result.
Local Notation rv64 := FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation gpr := FixedCSRReadResult.FixedCSRReadResult.gpr.
Local Notation visible := FixedCSRReadResult.FixedCSRReadResult.visible.
Local Notation supported := FixedCSRReadResult.FixedCSRReadResult.implemented.
Local Notation twice := FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
Definition addr k := from_nat 12 (address k).
Lemma raw_field k : FixedCSRBank.FixedCSRBank.lookup (addr k)
 (FixedCSRRaw.FixedCSRRaw.rows FixedCSRReadPorts.FixedCSRReadPorts.ReadRW) =
 Some (FixedCSRBank.FixedCSRBank.Wire (old k)).
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma mask k : FixedCSRMaskValue.FixedCSRMaskValue.lookup (addr k)
 FixedCSRConstants.FixedCSRConstants.entries=ones 64.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma ordinary k : (FixedCSRPrefixWires.FixedCSRPrefixWires.code == addr k)=false.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma included k : supported (addr k).
Proof.
 unfold supported.
 have Hit: (addr k \in map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW))
  by destruct k;vm_compute;reflexivity.
 move:Hit. generalize (map FixedCSRImplemented.FixedCSRImplemented.key
  (FixedCSRImplemented.FixedCSRImplemented.rows FixedCSRImplemented.FixedCSRImplemented.GateRW)).
 elim=> [|v vs IH] //=. rewrite inE. move/orP=> [/eqP ->|Q]; [by left|right; exact (IH Q)].
Qed.
Lemma unmask x : low 64 (run_binop Band 64 64 (low 64 x) (ones 64))=low 64 x.
Proof.
 have Keep:=andB1 (low 64 x). rewrite size_low in Keep.
 change (low 64 (C.fit (Fuint 64) (andB (zext 0 (low 64 x)) (zext 0 (ones 64))))=low 64 x).
 by rewrite !zext0 Keep fit_uint_low !twice.
Qed.
Local Opaque lo_module_0_stmts TE.vtyp C.pending C.type_env.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma value k : visible s (addr k)=low 64 (Store.acc (register k) s).
Proof.
 rewrite /visible /FixedCSRReadResult.FixedCSRReadResult.old raw_field mask unmask.
 change (low 64 (low 64 (Store.acc (old k) s))=low 64 (Store.acc (register k) s)).
 by rewrite (FixedCSRStateFrame.FixedCSRStateFrame.current snap k) !twice.
Qed.
Theorem source k f : rv64 s -> Store.acc 19671%num s=addr k ->
 Store.acc (result f) s=low 64 (Store.acc (register k) s).
Proof.
 move=> Mode Addr.
 have Eq:=FixedCSRReadResult.FixedCSRReadResult.actual snap f Mode.
 rewrite Addr in Eq. exact (Logic.eq_trans (Eq (included k) (ordinary k)) (value k)).
Qed.
Theorem readback k f : rv64 s -> Store.acc 19671%num s=addr k ->
 Store.acc (gpr f) s=low 64 (Store.acc (register k) s).
Proof.
 move=> Mode Addr.
 have Eq:=FixedCSRReadResult.FixedCSRReadResult.readback snap f Mode.
 rewrite Addr in Eq. exact (Logic.eq_trans (Eq (included k) (ordinary k)) (value k)).
Qed.
End Runtime.
Print Assumptions source.
Print Assumptions readback.
End FixedCSRPlain.
