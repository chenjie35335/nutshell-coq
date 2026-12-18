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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRImplemented FixedCSRReadHas
 FixedCSRReadPorts FixedCSRBank FixedCSRRaw FixedCSRConstants FixedCSRXLen
 FixedCSRRawValue FixedCSRMaskValue FixedCSRPrefixTypes FixedCSRPrefixWires.
From NutFixed Require Import RFPortJointCSRPrefix RFPortJointCSRAdjust RFPortCSRIALign RFPortCSRVisible FixedCSRReadResult.
Module RFJointCSRRead.
Import FixedCSRReadResult.FixedCSRReadResult.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Local Notation row := FixedCSRRaw.FixedCSRRaw.rows.
Local Notation pick := FixedCSRBank.FixedCSRBank.pick.
Local Notation lookup := FixedCSRBank.FixedCSRBank.lookup.
Local Notation entries := FixedCSRConstants.FixedCSRConstants.entries.
Local Notation mask_lookup := FixedCSRMaskValue.FixedCSRMaskValue.lookup.
Local Notation rv64 := FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation code := FixedCSRPrefixWires.FixedCSRPrefixWires.code.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Definition from_bank s:=
 let a:=Store.acc 19671%num s in
 if RFJointCSRPrefix.special s then CSRVisible.Src 64 (low 64 (Store.acc 20529%num s)) CSRIALign.epc_bits
 else CSRVisible.Src 64 (low 64 (old s a)) (mask_lookup a entries).
Lemma band a b : low 64 (run_binop Band 64 64 a b)=low 64 (andB a b).
Proof.
 change (low 64 (C.fit (Fuint 64) (andB (zext 0 a) (zext 0 b)))=low 64 (andB a b)).
 by rewrite !zext0 fit_uint_low FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation addr := (Store.acc 19671%num s).
Theorem readback f : rv64 s -> implemented addr ->
 low 64 (Store.acc (gpr f) s) = CSRVisible.exposes (from_bank s).
Proof.
 move=> Mode Inc.
 have [Ty Size]:=FixedCSRGuards.FixedCSRGuards.address snap.
 have Hit:=FixedCSRReadHas.FixedCSRReadHas.hit (nodes snap) Ty (read f) Inc Size.
 have [MT MV]:=FixedCSRMaskValue.FixedCSRMaskValue.actual snap (read f).
 have [_ Old]:=FixedCSRRawValue.FixedCSRRawValue.actual snap (read f).
 have V:=RFJointCSRPrefix.actual snap f Ty Size MT Mode Hit.
 rewrite Old MV in V.
 have E:=nodes snap _ _ (member f).
 have Slice:=nodes snap _ _ (FixedCSRPrefixWires.FixedCSRPrefixWires.member (read f)
   (@Snode VarOrder.T (result (read f)) (@Eprim_unop VarOrder.T (Uextr 63 0)
     (@Eref VarOrder.T (FixedCSRPrefixTypes.FixedCSRPrefixTypes.link (read f))))) ltac:(do 8 right;by left)).
 have TyResult:TE.vtyp (result (read f)) te=Fuint 64:=proj1 Slice.
 have [_ A]:=node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 change (Store.acc (gpr f) s=C.fit (TE.vtyp (result (read f)) te) (Store.acc (result (read f)) s)) in A.
 rewrite A TyResult V fit_uint_low FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
 unfold from_bank. case:(RFJointCSRPrefix.special s).
 - unfold RFJointCSRAdjust.value,CSRVisible.exposes. cbn [CSRVisible.span CSRVisible.old CSRVisible.mask].
   by rewrite band CSRVisible.swap !FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
 - unfold CSRVisible.exposes. cbn [CSRVisible.span CSRVisible.old CSRVisible.mask].
   by rewrite band !FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
Qed.
End Runtime.
Print Assumptions readback.
End RFJointCSRRead.
