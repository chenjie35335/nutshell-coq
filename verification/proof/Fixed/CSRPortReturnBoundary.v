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
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortModeDriver CSRPortModeLogic CSRPortModeRegisters.
From NutFixed Require Import CSRPortDecode CSRPortReturnActive CSRPortReturnTest CSRPortModeConditions CSRPortAlternate.
Module CSRPortReturnBoundary.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortModeLogic.CSRPortModeLogic CSRPortModeConditions.CSRPortModeConditions
 CSRPortDecode.CSRPortDecode CSRPortReturnActive.CSRPortReturnActive
 CSRPortReturnTest.CSRPortReturnTest.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition machine y:=encoded y CSRPortAlternate.CSRPortAlternate.test45115 && active y 45128%num.
Definition supervisor y:=encoded y CSRPortAlternate.CSRPortAlternate.test45344 && ~~active y 45354%num.
Definition packet x y :=
 if machine y then
  ready x=true /\ Store.acc 78898%num x = from_nat 12 770 /\
  mpp (Store.acc 76599%num x)=mpp (Store.acc 21061%num y)
 else if supervisor y then
  ready x=true /\ Store.acc 78898%num x = from_nat 12 258 /\
  spp (Store.acc 76599%num x)=spp (Store.acc 21061%num y)
 else ready x=true ->
  testR 12 2 (from_nat 2 2) (Store.acc 78898%num x)=false /\
  testR 12 9 (from_nat 9 258) (Store.acc 78898%num x)=false /\
  testR 12 10 (from_nat 10 770) (Store.acc 78898%num x)=false.
Lemma off x y : active y 11610%num=false -> idle x -> returns x y.
Proof.
 move=> Live [U [S0 M]]. unfold returns. rewrite Live U S0 M.
 split;[reflexivity|split;[reflexivity|split;[reflexivity|split;discriminate]]].
Qed.
Lemma one (b:bool) : ~~is_zero [::b]=b.
Proof. by case:b. Qed.
Lemma enabled {choices p0 p2 states0 states2 st0 st2 te0 te2}
 (v:S.snapshot choices p0 states0 st0 te0)
 (u:S.snapshot choices p2 states2 st2 te2) :
 let x:=C.current_values st0 in let y:=C.current_values st2 in
 active y 11610%num=true -> packet x y -> returns x y.
Proof.
 move=> x y Live P.
 have [MX SX]:=commands u.
 have AM:ms y=machine y.
 { unfold y,ms,machine,active. by rewrite MX one. }
 have AS:ss y=supervisor y.
 { unfold y,ss,supervisor,active. by rewrite SX one. }
 unfold packet in P. rewrite /returns Live AM AS.
 unfold x in P |- *. rewrite (a78033 v) (a78131 v) (a78233 v) /selects.
 case:(machine y) P.
 - move=> [Valid [Address Old]]. rewrite Valid Address.
   split;first reflexivity. split;first reflexivity. split;first reflexivity.
   split;first discriminate. exact (fun _=>Old).
 case:(supervisor y).
 - move=> [Valid [Address Old]]. rewrite Valid Address.
   split;first reflexivity. split;first reflexivity. split;first reflexivity.
   split;last discriminate. exact (fun _=>Old).
 case:(ready (C.current_values st0)).
 - move=> H. have [A [B D]]:=H erefl. rewrite A B D.
   split;[reflexivity|split;[reflexivity|split;[reflexivity|split;discriminate]]].
 move=> _. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;discriminate]]].
Qed.
Print Assumptions enabled.
End CSRPortReturnBoundary.
