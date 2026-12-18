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
From NutFixed Require Import CSRPortData.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require ForwardNodes.
From NutProof Require DecoderMaskProjection.
From NutFixed Require RFPortCSRBinding CSRPortPhysical CSRPortPendingPack CSRPortIRQFields.
Module CSRPortIRQExposure.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead RFPortCSRBinding.CSRBinding
 CSRPortPhysical.CSRPortPhysical CSRPortIRQFields.CSRPortIRQFields.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Lemma remove x : low 64 (andB x (ones 64))=low 64 x.
Proof.
 rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have O:low 64 (ones 64)=ones 64 by reflexivity. rewrite O.
 have E:=andB1 (low 64 x). rewrite size_low in E. exact E.
Qed.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma dut p: D.pick s (picked p) = exposed p (CSRPortData.CSRPortData.read s (register (row p))).
Proof.
 have [_ I]:=read snap _ _ (proj1 masks) Logic.eq_refl.
 have [_ E1]:=read snap _ _ (proj1 (proj2 masks)) Logic.eq_refl.
 have [_ M]:=read snap _ _ (proj2 (proj2 masks)) Logic.eq_refl.
 change (Store.acc 79385%num s=ones 64) in I.
 change (Store.acc 79405%num s=ones 64) in E1.
 change (Store.acc 79364%num s=ones 64) in M.
 have [SIPpath MIPpath]:=CSRPortPendingPack.CSRPortPendingPack.actual snap.
 have Spec:=located p. case Eq:(picked p)=>[r|] in Spec |- *;last contradiction.
 case:Spec=>[PW [RW [Raw Mask]]].
 change (D.projection s r = exposed p (C.fit (Fuint 64) (Store.acc (register (row p)) s))).
 rewrite /D.projection /D.portion /D.source /D.visible PW RW Raw Mask dut_fit_uint_low.
 destruct p;cbn [width pw mask rawid row exposed D.mw field_val].
 - by rewrite I subnn !zext0 remove.
 - by rewrite E1 subnn !zext0 remove.
 - rewrite SIPpath subnn zext0 low_low;last done. reflexivity.
 - rewrite MIPpath M subnn !zext0 remove low_low;last done.
   have H:=low_size (zext 52 (low 12 (Store.acc 76587%num s))). rewrite size_zext size_low in H. exact H.
Qed.
End Runtime.
Print Assumptions dut.
End CSRPortIRQExposure.
