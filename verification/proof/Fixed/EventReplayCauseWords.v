From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortStorage CSRPortDecode CSRPortCauseInput EventPortVector EventPortReferenceVector.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources CSRPortTrap CSRPortTrapLogic
 CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require Import RFPortJointTrapVisible CSRPortTrapPulse MemoryDataRequest EventPortSources.
From NutFixed Require Import EventReplayLastCause EventInterruptCone.
Module EventReplayCauseWords.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic CSRPortDecode.CSRPortDecode
 CSRPortTrapIntent RFJointTrapLedger RFJointTrapCause EventPortVector.EventPortVector
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation irq:=CSRPortTrapPulse.CSRPortTrapPulse.irq.
Local Notation member:=EventInterruptCone.EventInterruptCone.member.
Local Notation statements:=EventInterruptCone.EventInterruptCone.statements.
Definition number x:= 
 if active x 76008%num then 3 else
 if active x 76000%num then 11 else
 if active x 76004%num then 7 else
 if active x 76010%num then 1 else
 if active x 76002%num then 9 else
 if active x 76006%num then 5 else
 if active x 76011%num then 0 else
 if active x 76003%num then 8 else
 if active x 76007%num then 4 else
 0.
Definition async_word n:=from_nat 4 n++zeros 59++[::true].
Definition dut_word x m:=if irq x then async_word (number x) else from_nat 64 (cause m).
Lemma sync_word m:code (cause m)=from_nat 64 (cause m).
Proof. unfold cause. split_priority m. Qed.
Lemma encoded x:run_binop Bor 64 4 (zeros 63++[::true]) (C.fit (Fuint 4) (zext 0 (from_nat 4 (number x))))=
 async_word (number x).
Proof.
 unfold number.
 case:(active x 76008%num);first reflexivity.
 case:(active x 76000%num);first reflexivity.
 case:(active x 76004%num);first reflexivity.
 case:(active x 76010%num);first reflexivity.
 case:(active x 76002%num);first reflexivity.
 case:(active x 76006%num);first reflexivity.
 case:(active x 76011%num);first reflexivity.
 case:(active x 76003%num);first reflexivity.
 case:(active x 76007%num);first reflexivity.
 reflexivity.
Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma irq_number:Store.acc 77853%num s=from_nat 4 (number s).
Proof.
 have [T78560 V78560]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20724 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78560.
 cbn [LoFirrtl.type_of_fexpr] in T78560,V78560.
 change (TE.vtyp 78560%num te = Fuint 3) in T78560.
 have [T78559 V78559]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20725 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 1 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78559.
 cbn [LoFirrtl.type_of_fexpr] in T78559,V78559.
 rewrite T78560 in T78559,V78559.
 change (TE.vtyp 78559%num te = Fuint 4) in T78559.
 have [T78558 V78558]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20726 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 2 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78558.
 cbn [LoFirrtl.type_of_fexpr] in T78558,V78558.
 rewrite T78559 in T78558,V78558.
 change (TE.vtyp 78558%num te = Fuint 4) in T78558.
 have [T78557 V78557]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20727 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 3 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78557.
 cbn [LoFirrtl.type_of_fexpr] in T78557,V78557.
 rewrite T78558 in T78557,V78557.
 change (TE.vtyp 78557%num te = Fuint 4) in T78557.
 have [T78556 V78556]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20728 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 4 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78556.
 cbn [LoFirrtl.type_of_fexpr] in T78556,V78556.
 rewrite T78557 in T78556,V78556.
 change (TE.vtyp 78556%num te = Fuint 4) in T78556.
 have [T78555 V78555]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20729 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 5 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78555.
 cbn [LoFirrtl.type_of_fexpr] in T78555,V78555.
 rewrite T78556 in T78555,V78555.
 change (TE.vtyp 78555%num te = Fuint 4) in T78555.
 have [T78554 V78554]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20730 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 6 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78554.
 cbn [LoFirrtl.type_of_fexpr] in T78554,V78554.
 rewrite T78555 in T78554,V78554.
 change (TE.vtyp 78554%num te = Fuint 4) in T78554.
 have [T78553 V78553]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20731 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 7 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V78553.
 cbn [LoFirrtl.type_of_fexpr] in T78553,V78553.
 rewrite T78554 in T78553,V78553.
 change (TE.vtyp 78553%num te = Fuint 4) in T78553.
 have [T77853 V77853]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_20732 ltac:(unfold EventInterruptCone.EventInterruptCone.statements;do 8 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref !value_literal in V77853.
 cbn [LoFirrtl.type_of_fexpr] in T77853,V77853.
 rewrite T78553 in T77853,V77853.
 change (TE.vtyp 77853%num te = Fuint 4) in T77853.
 rewrite /number /active V77853 V78553 V78554 V78555 V78556 V78557 V78558 V78559 V78560.
 case:(is_zero (Store.acc 76008%num s));last reflexivity.
 case:(is_zero (Store.acc 76000%num s));last reflexivity.
 case:(is_zero (Store.acc 76004%num s));last reflexivity.
 case:(is_zero (Store.acc 76010%num s));last reflexivity.
 case:(is_zero (Store.acc 76002%num s));last reflexivity.
 case:(is_zero (Store.acc 76006%num s));last reflexivity.
 case:(is_zero (Store.acc 76011%num s));last reflexivity.
 case:(is_zero (Store.acc 76003%num s));last reflexivity.
 case:(is_zero (Store.acc 76007%num s));last reflexivity.
 reflexivity.
Qed.
Theorem actual m:Store.acc 78466%num s=vector m ->
 interrupt_or_code s=dut_word s m.
Proof.
 move=> Bits. have V:=EventReplayLastCause.wire_irq snap.
 rewrite /dut_word. case On:(irq s) in V |- *;last first.
 { have [L R0]:=CSRPortCauseInput.CSRPortCauseInput.actual snap m Bits V.
   by rewrite /interrupt_or_code L R0 (extends m) sync_word. }
 have [Ty Priority]:=priority snap m Bits.
 have [T1 T4]:=CSRPortCauseInput.CSRPortCauseInput.widths snap.
 have [_ Left]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortCauseInput.CSRPortCauseInput.member lo_module_0_stmt_20836 ltac:(by left))) Logic.eq_refl.
 have [_ Right]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (CSRPortCauseInput.CSRPortCauseInput.member lo_module_0_stmt_20837 ltac:(right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in Left. cbn [L.type_of_fexpr] in Left.
 rewrite T1 V in Left.
 change (Store.acc 78463%num s=zeros 63++[::true]) in Left.
 rewrite value_mux !value_ref in Right. cbn [L.type_of_fexpr] in Right.
 rewrite T4 Ty V in Right.
 change (Store.acc 78462%num s=C.fit (Fuint 4) (zext 0 (Store.acc 77853%num s))) in Right.
 by rewrite /interrupt_or_code Left Right irq_number encoded.
Qed.
Theorem reference:exception_code s=from_nat 64 (cause (EventPortSources.EventPortSources.physical s)).
Proof.
 have [_ Word]:=EventPortReferenceVector.EventPortReferenceVector.priority snap _
   (EventPortSources.EventPortSources.actual_flags snap).
 rewrite /exception_code Word. exact (sync_word _).
Qed.
End Current.
Print Assumptions actual.
Print Assumptions reference.
End EventReplayCauseWords.
