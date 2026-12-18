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
From NutFixed Require Import FixedCSRAliases CSRPortPCTrapReference CSRPortPCTrapTarget CSRPortData.
Module CSRPortPCTrapStored.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 FixedCSRAliases.FixedCSRAliases CSRPortPCTrapReference.CSRPortPCTrapReference
 CSRPortPCTrapTarget.CSRPortPCTrapTarget.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma m:List.In (Path 19340%num 11514%num 11513%num 64) paths.
Proof. do 166 right;by left. Qed.
Lemma supervisor:List.In (Path 19460%num 11086%num 11085%num 64) paths.
Proof. do 12 right;by left. Qed.
Definition delegated x u:=is_zero (Store.acc 77999%num x)=is_zero (Store.acc 19152%num u).
Definition link x u:=if is_zero (Store.acc 77999%num x) then
 CSRPortData.CSRPortData.read u 11513%num=CSRPortData.CSRPortData.read x 76595%num
 else CSRPortData.CSRPortData.read u 11085%num=CSRPortData.CSRPortData.read x 76573%num.
Theorem paired {choices phase states st te} (snap:S.snapshot choices phase states st te) x:
 let u:=C.current_values st in delegated x u ->link x u ->
 low 39 (vector x)=low 39 (reference u).
Proof.
 move=> u Eq. unfold delegated in Eq. rewrite /link /vector /reference -Eq /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm.
 have M:Store.acc 19340%num u=low 64 (Store.acc 11513%num u):=current snap _ m.
 have K:Store.acc 19460%num u=low 64 (Store.acc 11085%num u):=current snap _ supervisor.
 rewrite M K. case:(is_zero (Store.acc 77999%num x));rewrite !fit_uint_low;move=> H;
 by rewrite H (low_low _ (Logic.eq_refl true:39<=64)).
Qed.
Print Assumptions paired.
End CSRPortPCTrapStored.
