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
From NutFixed Require Import CSRPortTrapXL CSRPortModeTypes CSRPortModeNodes CSRPortModeLogic CSRPortModeDriver
 EventPortSources.
Module CSRPortTrapDestination.
Import CSRPortData.CSRPortData CSRPortModeNodes.CSRPortModeNodes.
Import CheckerRows.CheckerRows ForwardNodes.CSRRead.
Definition checked :=
 hit 19153%num (@Ecast VarOrder.T AsUInt (@Econst VarOrder.T (Fuint 1) [:: true])) &&
 hit 19152%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (13771%num)) (@Eref VarOrder.T (19153%num))).
Lemma bound: checked=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp ForwardNodes.ForwardNodes.dictionary.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma routed : active s 11610%num=true -> active s 19315%num=true ->
 is_zero (Store.acc 19152%num s)=is_zero (Store.acc 19320%num s).
Proof.
 move=> Live Fault.
 have [Cast Choice]:=andP bound.
 have [Ty X]:=read snap _ _ Cast Logic.eq_refl.
 change (TE.vtyp 19153%num te=Fuint 1) in Ty.
 change (Store.acc 19153%num s=[::true]) in X.
 have [_ Y]:=read snap _ _ Choice Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in Y. cbn [E.type_of_fexpr] in Y.
 rewrite Ty (CSRPortModeTypes.CSRPortModeTypes.t13771 snap) X in Y.
 rewrite (n13771 snap) (n19154 snap) Live (n19165 snap) Fault (CSRPortModeDriver.CSRPortModeDriver.delegated snap) in Y.
 by rewrite Y /active;case:(is_zero (Store.acc 19320%num s)).
Qed.
Theorem actual :
 CSRPortTrapXL.CSRPortTrapXL.rv64 s -> active s 11610%num=true -> active s 19315%num=true ->
 EventPortSources.EventPortSources.destination s.
Proof.
 move=> Mode Live Fault.
 have [M32 M64]:=CSRPortTrapXL.CSRPortTrapXL.actual snap false Mode.
 have [S32 S64]:=CSRPortTrapXL.CSRPortTrapXL.actual snap true Mode.
 cbn [CSRPortTrapXL.CSRPortTrapXL.is32 CSRPortTrapXL.CSRPortTrapXL.is64] in M32, M64, S32, S64.
 rewrite /EventPortSources.EventPortSources.destination (routed Live Fault) M32 M64 S32 S64.
 by case:(is_zero (Store.acc 19320%num s)).
Qed.
End Runtime.
Print Assumptions routed.
Print Assumptions actual.
End CSRPortTrapDestination.
