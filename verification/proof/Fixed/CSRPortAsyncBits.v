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
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import CSRPortAsyncTypes CSRPortAsyncWires CSRPortFaultMath.
Module CSRPortAsyncBits.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortAsyncTypes.CSRPortAsyncTypes
 CSRPortAsyncWires.CSRPortAsyncWires EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma single x:size x = 1 -> x=[::~~is_zero x].
Proof. by case:x=>[|[|][|b z]]. Qed.
Definition fields s:=[::(active s 76011%num);(active s 76010%num);(active s 76009%num);(active s 76008%num);(active s 76007%num);(active s 76006%num);(active s 76005%num);(active s 76004%num);(active s 76003%num);(active s 76002%num);(active s 76001%num);(active s 76000%num)].
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma pack78542:Store.acc 78542%num s=[::(active s 76011%num);(active s 76010%num);(active s 76009%num);(active s 76008%num);(active s 76007%num);(active s 76006%num);(active s 76005%num);(active s 76004%num);(active s 76003%num);(active s 76002%num);(active s 76001%num);(active s 76000%num)].
Proof.
 rewrite (n78542 snap) (n78544 snap) (n78546 snap) (n78547 snap) (n78545 snap) (n78548 snap) (n78543 snap) (n78550 snap) (n78551 snap) (n78549 snap) (n78552 snap).
 rewrite (single _ (l76011 snap)) (single _ (l76010 snap)) (single _ (l76009 snap)) (single _ (l76008 snap)) (single _ (l76007 snap)) (single _ (l76006 snap)) (single _ (l76005 snap)) (single _ (l76004 snap)) (single _ (l76003 snap)) (single _ (l76002 snap)) (single _ (l76001 snap)) (single _ (l76000 snap)).
 reflexivity.
Qed.
End Snap.
Print Assumptions pack78542.
End CSRPortAsyncBits.
