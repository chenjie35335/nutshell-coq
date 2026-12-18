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
From NutFixed Require Import CSRPortOwnerTypes CSRPortOwnerFlow DUTAdd64Cone CSRPortLocal CSRZero.
From NutFixed Require Import CSRPortGateWords CSRPortIssueEnable CSRPortAbsentTypes CSRPortAbsentNodes CSRPortFaultTypes.
Module CSRPortIllegal.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition combine (missing:bool) (g:bits*bits*bits):=
 let '(enable,denied,killed):=g in
 run_binop Band 1 1 (run_binop Band 1 1 (run_binop Bor 1 1 [::missing] denied) enable)
  (run_binop (Bcomp Beq) 1 1 killed (literal 1 [::false])).
Definition flag s word:=~~is_zero (combine (CSRPortAbsentNodes.CSRPortAbsentNodes.absent (Store.acc 78898%num s))
 (CSRPortGateWords.CSRPortGateWords.controls s word)).
Theorem actual {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in active s 78525%num=flag s (Store.acc 78921%num s).
Proof.
 move=> s.
 have T75992:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 75992%num 1 Logic.eq_refl.
 have T78529:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 78529%num 1 Logic.eq_refl.
 have T78531:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 78531%num 1 Logic.eq_refl.
 have T78533:=CSRPortAbsentTypes.CSRPortAbsentTypes.t78533 snap.
 have E78532:=S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20755 ltac:(do 83 right;by left)).
 have [T78532 V78532]:=node_legacy _ _ _ _ _ _ _ E78532 Logic.eq_refl.
 rewrite value_ref in V78532. cbn [LoFirrtl.type_of_fexpr] in T78532,V78532. rewrite T78533 in T78532 V78532.
 rewrite (CSRPortAbsentNodes.CSRPortAbsentNodes.actual snap) in V78532.
 have E78530:=S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20756 ltac:(do 111 right;by left)).
 have V78530:=CSRPortIssueEnable.CSRPortIssueEnable.binary _ _ _ _ _ _ _ _ _ _ E78530 T78532 T78531.
 have T78530:=proj1 E78530. cbn [LoFirrtl.type_of_fexpr] in T78530. rewrite ?T78532 ?T78531 in T78530.
 change (TE.vtyp 78530%num te=Fuint 1) in T78530.
 have E78528:=S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20757 ltac:(do 112 right;by left)).
 have V78528:=CSRPortIssueEnable.CSRPortIssueEnable.binary _ _ _ _ _ _ _ _ _ _ E78528 T78530 T78529.
 have T78528:=proj1 E78528. cbn [LoFirrtl.type_of_fexpr] in T78528. rewrite ?T78530 ?T78529 in T78528.
 change (TE.vtyp 78528%num te=Fuint 1) in T78528.
 have E78527:=S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20758 ltac:(do 113 right;by left)).
 have V78527:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ E78527 T75992.
 have T78527:=proj1 E78527. cbn [LoFirrtl.type_of_fexpr] in T78527. rewrite ?T75992 in T78527.
 change (TE.vtyp 78527%num te=Fuint 1) in T78527.
 have E78525:=S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20759 ltac:(do 114 right;by left)).
 have V78525:=CSRPortIssueEnable.CSRPortIssueEnable.binary _ _ _ _ _ _ _ _ _ _ E78525 T78528 T78527.
 rewrite /flag /active /s -(CSRPortGateWords.CSRPortGateWords.actual snap)
 V78525 V78528 V78530 V78532 V78527.
 reflexivity.
Qed.
Print Assumptions actual.
End CSRPortIllegal.
