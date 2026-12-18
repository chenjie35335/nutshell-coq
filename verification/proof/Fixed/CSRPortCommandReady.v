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
From NutFixed Require Import CSRPortIssueRegisters CSRPortIssueCapture DUTAdd64Cone CSRPortOwnerTypes CSRPortThreeView CSRPortIdleTypes CSRPortIdleWiring.
From NutFixed Require Import CSRPortReturnActive CSRPortCandidate.
Module CSRPortCommandReady.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma func a : size a=7 -> testR 7 1 [::false] a -> a=zeros 7.
Proof.
 move=> Len. set b:=[::false].
 change (~~is_zero (C.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b]) = true -> a=zeros 7).
 rewrite Len. change (~~is_zero (C.fit (Fuint 1) [::zext 0 a==zeros 7]) = true -> a=zeros 7). rewrite zext0. case Eq:(a==zeros 7);first exact (fun _=>eqP Eq).
 discriminate.
Qed.
Lemma unit a:size a=3 -> testR 3 2 [::true;true] a -> a=from_nat 3 3.
Proof. by destruct a as [|[|][|[|][|[|][|h t]]]];vm_compute. Qed.
Theorem reverse {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 CSRPortReturnActive.CSRPortReturnActive.ready s=true ->
 Store.acc 8367%num s=from_nat 3 3 /\ Store.acc 8366%num s=zeros 7.
Proof.
 move=> s /andP[/andP[A B] _].
 have P:=N.all_list_member _ _ _ _ paths (listed Func).
 have X:Store.acc 8366%num s=C.fit (Fuint 7) (Store.acc 7594%num s):=path_value snap _ _ _ _ P.
 have L:size (Store.acc 8366%num s)=7 by rewrite X dut_fit_uint_low size_low.
 have O:Store.acc 76037%num s=Store.acc 8366%num s.
 { rewrite /s (proj2 (proj2 (CSRPortThreeView.CSRPortThreeView.ports snap))).
   apply dut_fit_at_width. exact L. }
 rewrite O in B. split;last exact (func _ L B).
 have T:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 8367%num 3 Logic.eq_refl.
 have E:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _
  (S.nodes snap _ _ (CSRPortIdleTypes.CSRPortIdleTypes.member lo_module_0_stmt_23013 ltac:(do 2 right;by left))) T.
 unfold s in A |- *.
 rewrite (CSRPortIdleWiring.CSRPortIdleWiring.n76041 snap) (CSRPortIdleWiring.CSRPortIdleWiring.n76040 snap)
 (CSRPortIdleWiring.CSRPortIdleWiring.n76486 snap) (CSRPortIdleWiring.CSRPortIdleWiring.n76511 snap) in A.
 have /andP[/andP[U _] _]:=A. rewrite /active E in U.
 apply unit;last exact U.
 by rewrite (path_value snap _ _ _ _ CSRPortCandidate.CSRPortCandidate.unit_route) dut_fit_uint_low size_low.
Qed.
Print Assumptions reverse.
End CSRPortCommandReady.
