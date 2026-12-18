From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRColumns RFPortCSRPrefix RFPortCSRBinding.
From NutProof Require Import ValueFlowCertificates.
Module CSRXLen.
Import CSRRead CSRColumns.
Module X := CSRPrefix.
Module F := ValueFlowCertificates.ValueFlowCertificates.
Definition rv64 s := extract 63 62 (low 64 (Store.acc 20533%num s))=[::false;true].
Record path := Path { misa:id; top:id; nodes:seq C.stmt }.
Definition row k := match k with
 | RCI=>Path 20557%num 20556%num [::lo_module_0_stmt_84478;lo_module_0_stmt_84481;lo_module_0_stmt_84479;lo_module_0_stmt_84480;lo_module_0_stmt_84482;lo_module_0_stmt_84483;lo_module_0_stmt_84497]
 | RSI=>Path 22887%num 22886%num [::lo_module_0_stmt_82493;lo_module_0_stmt_82496;lo_module_0_stmt_82494;lo_module_0_stmt_82495;lo_module_0_stmt_82497;lo_module_0_stmt_82498;lo_module_0_stmt_82512]
 | RWI=>Path 25083%num 25082%num [::lo_module_0_stmt_80476;lo_module_0_stmt_80479;lo_module_0_stmt_80477;lo_module_0_stmt_80478;lo_module_0_stmt_80480;lo_module_0_stmt_80481;lo_module_0_stmt_80495]
 | RC=>Path 27254%num 27253%num [::lo_module_0_stmt_78484;lo_module_0_stmt_78487;lo_module_0_stmt_78485;lo_module_0_stmt_78486;lo_module_0_stmt_78488;lo_module_0_stmt_78489;lo_module_0_stmt_78503]
 | RS=>Path 29424%num 29423%num [::lo_module_0_stmt_76493;lo_module_0_stmt_76496;lo_module_0_stmt_76494;lo_module_0_stmt_76495;lo_module_0_stmt_76497;lo_module_0_stmt_76498;lo_module_0_stmt_76512]
 | RW=>Path 43937%num 43936%num [::lo_module_0_stmt_60922;lo_module_0_stmt_60925;lo_module_0_stmt_60923;lo_module_0_stmt_60924;lo_module_0_stmt_60926;lo_module_0_stmt_60927;lo_module_0_stmt_60941]
end.
Definition seed k := [::(top (row k),(Fuint 2,[::false;true]))].
Definition hi x := @Eprim_unop VarOrder.T (Uextr 63 62) (ref x).
Definition valid k :=
 (hit (misa (row k)) (ref 20533%num) && hit (top (row k)) (hi (misa (row k)))) &&
 (all (check_node dictionary) (nodes (row k)) &&
 (F.check_value_target (X.is32 (X.row k)) [::false] (F.run_value_flow (seed k) (nodes (row k))) &&
  F.check_value_target (X.is64 (X.row k)) [::true] (F.run_value_flow (seed k) (nodes (row k))))).
Lemma valid_all k : valid k.
Proof. case:k; vm_compute; reflexivity. Qed.
Lemma width : W.certified 20533%num 64.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table X.row row.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual k : rv64 s ->
 enabled s (X.is32 (X.row k))=false /\ enabled s (X.is64 (X.row k))=true.
Proof.
 move=> Mode. have [/andP [A B] /andP [H /andP [Narrow Wide]]]:=andP (valid_all k).
 have [_ Av]:=CSRBinding.alias snap _ _ A (W.width snap _ _ width).
 have [Ty V]:=read snap _ _ B Logic.eq_refl.
 change (Store.acc (top (row k)) s=C.fit (Fuint 2) (extract 63 62 (Store.acc (misa (row k)) s))) in V.
 rewrite Av Mode in V.
 have Facts:F.frontier_facts te s (seed k).
 { constructor; last constructor. split; [exact Ty|exact V]. }
 have Eqns:=equations snap _ H.
 have L:=F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Narrow.
 have R:=F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Wide.
 by rewrite /enabled L R.
Qed.
End Runtime.
Print Assumptions actual.
End CSRXLen.
