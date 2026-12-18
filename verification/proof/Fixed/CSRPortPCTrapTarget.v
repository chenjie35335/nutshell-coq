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
From NutFixed Require Import CSRPortPCTrapWidth ForwardNodes RFPortJointBits.
Module CSRPortPCTrapTarget.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes.
Lemma m78451:check_node dictionary lo_module_0_stmt_20854.
Proof. vm_compute;reflexivity. Qed.
Lemma m78450:check_node dictionary lo_module_0_stmt_20855.
Proof. vm_compute;reflexivity. Qed.
Lemma m78443:check_node dictionary lo_module_0_stmt_20856.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Definition vector s:=if is_zero (Store.acc 77999%num s) then Store.acc 76595%num s else Store.acc 76573%num s.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Local Notation wt:=(CSRPortPCTrapWidth.CSRPortPCTrapWidth.widths snap).
Theorem computed:Store.acc 78443%num s=low 39 (vector s).
Proof.
 have A:=wt 76573%num 64 ltac:(vm_compute;reflexivity).
 have B:=wt 76595%num 64 ltac:(vm_compute;reflexivity).
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78451)) Logic.eq_refl.
 rewrite (value_mux64 (@Eref VarOrder.T 77999%num) (@Eref VarOrder.T 76573%num)
   (@Eref VarOrder.T 76595%num) s te A B) !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. rewrite A B in V.
 change (Store.acc 78451%num s=C.fit (Fuint 64) (vector s)) in V.
 have [T [E _]]:=RFJointBits.raw snap 78450%num 78451%num 38 0 m78450.
 have [_ F]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78443)) Logic.eq_refl.
 rewrite value_ref in F. cbn [LoFirrtl.type_of_fexpr] in F. rewrite T in F.
 by rewrite F E V -(@low_as_extract 39 _ (Logic.eq_refl true)) !fit_uint_low
    (low_low _ (leqnn 39)) (low_low _ (Logic.eq_refl true:39<=64)).
Qed.
End Snap.
Print Assumptions computed.
End CSRPortPCTrapTarget.
