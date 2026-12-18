From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel CheckerRows
 CSRPortData CSRPortOpcode CSRPortALU CSRPortDecode CSRPortGuardMasks
 CSRPortStatusPolicy CSRPortOldBank FixedCSRPresence FixedCSRPrefixWires
 FixedCSRReadResult FixedCSRReadPorts FixedCSRXLen RFPortJointScoreBits RFPortJointIRQStep
 CSRPortPhysical DUTAdd64Cone.
Module RFJointGuardOperand.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortOpcode.CSRPortOpcode CSRPortALU.CSRPortALU RFJointIRQOperands.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Local Notation epc:=CSRPortGuardMasks.CSRPortGuardMasks.EPC.
Local Notation vec:=CSRPortGuardMasks.CSRPortGuardMasks.VEC.
Local Notation addr:=CSRPortGuardMasks.CSRPortGuardMasks.addr.
Local Notation idx:=CSRPortGuardMasks.CSRPortGuardMasks.bit.
Local Notation mask:=CSRPortGuardMasks.CSRPortGuardMasks.readable.
Local Notation low_bit:=CSRPortStatusPolicy.CSRPortStatusPolicy.nth_low_inside.
Local Notation result_port:=FixedCSRReadPorts.FixedCSRReadPorts.result.
Local Notation visible:=FixedCSRReadResult.FixedCSRReadResult.visible.
Definition operand f s i :=
 match f with
 | RW | RS=>bit i (Store.acc 30773%num s)
 | RWI | RSI=>bit i (Store.acc 26367%num s)
 | RC | RCI=>false
 end.
Lemma index p:idx p<64.
Proof. by destruct p. Qed.
Lemma old_hidden p s:bit (idx p) (visible s (addr p))=false.
Proof.
 have K:=index p.
 have Off:bit (idx p) (mask p)=false by destruct p;reflexivity.
 rewrite /FixedCSRReadResult.FixedCSRReadResult.visible /FixedCSRReadResult.FixedCSRReadResult.old
   CSRPortGuardMasks.CSRPortGuardMasks.raw_field CSRPortGuardMasks.CSRPortGuardMasks.visible_mask.
 change (bit (idx p) (low 64 (norm (andB (zext 0 (low 64 (low 64 (Store.acc
   (CSRPortPhysical.CSRPortPhysical.raw (CSRPortGuardMasks.CSRPortGuardMasks.row p)) s))))
   (zext 0 (mask p)))))=false).
 rewrite !zext0 /bit (low_bit _ _ _ K).
 rewrite /bit in Off.
 by rewrite /norm dut_fit_uint_low (low_bit _ _ _ K) RFJointScoreBits.nth_and Off andbF.
Qed.
Lemma immediate i x:i<64 ->bit i (CSRPortDecode.CSRPortDecode.expand x)=bit i x.
Proof.
 move=> N. change (bit i (norm (x++zeros 59))=bit i x).
 rewrite (normal _ _ N) /bit nth_cat.
 case L:(i<size x);first reflexivity.
 have H:nth false x i=false by apply nth_default;rewrite leqNgt L.
 rewrite H.
 by rewrite /zeros nth_nseq;case:(i-size x<59).
Qed.
Section Feed.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variable p:CSRPortGuardMasks.CSRPortGuardMasks.port.
Hypothesis Adr:Store.acc 19671%num s=addr p.
Hypothesis Mode:FixedCSRXLen.FixedCSRXLen.rv64 s.
Hypothesis Compressed:forall k,addr p=from_nat 12 833 ->
 Store.acc (result_port k) s=visible s (addr p).
Lemma old k:bit (idx p) (Store.acc (result_port k) s)=false.
Proof.
 have Key:addr p \in FixedCSRPresence.FixedCSRPresence.keys by destruct p;vm_compute;reflexivity.
 case Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code == addr p).
 - rewrite (Compressed k (Logic.eq_sym (elimT eqP Other))). exact (old_hidden _ _).
 rewrite -Adr in Key Other.
 have Inc:=CSRPortOldBank.CSRPortOldBank.member _ _ Key.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual snap k Mode Inc Other) Adr.
 exact (old_hidden _ _).
Qed.
Theorem projected f:bit (idx p) (data (drive f s))=operand f s (idx p).
Proof.
 have K:=index p.
 have A:bit (idx p) (Store.acc 45407%num s)=false:=old FixedCSRReadPorts.FixedCSRReadPorts.SourceRS.
 have B:bit (idx p) (Store.acc 46612%num s)=false:=old FixedCSRReadPorts.FixedCSRReadPorts.SourceRC.
 have D:bit (idx p) (Store.acc 47823%num s)=false:=old FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI.
 have E:bit (idx p) (Store.acc 49028%num s)=false:=old FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI.
 rewrite (request_bit _ _ K).
 destruct f;cbn [operand drive requested result_bit op0 op1 op2 op3 op4 op5];
 rewrite ?A ?B ?D ?E ?(immediate _ _ K) ?orbF ?orFb ?andFb;reflexivity.
Qed.
End Feed.
End RFJointGuardOperand.
Definition guard_operand_audit :=
 (@RFJointGuardOperand.old_hidden,@RFJointGuardOperand.immediate,
  @RFJointGuardOperand.old,@RFJointGuardOperand.projected).
Print Assumptions guard_operand_audit.

