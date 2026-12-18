From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointBits RFPortJointClockEX.
Module RFJointFlushLine.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortCommitRegisters.EventPortCommitRegisters ForwardNodes.ForwardNodes RFJointBits.
Lemma p81799:chain S.table S.base regs 1 81799%num 9611%num [::15835;102319;93909;93043].
Proof. vm_compute;reflexivity. Qed.
Lemma p1861:chain S.table S.base regs 4 1861%num 87053%num [::15821;9593].
Proof. vm_compute;reflexivity. Qed.
Lemma p1072:chain S.table S.base regs 2 1072%num 1071%num [::102447].
Proof. vm_compute;reflexivity. Qed.
Lemma t8315:check_wire S.table S.base 8315%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8315:chain S.table S.base regs 1 8315%num 7556%num [::94136].
Proof. vm_compute;reflexivity. Qed.
Lemma t8321:check_wire S.table S.base 8321%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma p8321:chain S.table S.base regs 1 8321%num 7568%num [::94130].
Proof. vm_compute;reflexivity. Qed.
Lemma m87053:check_node dictionary lo_module_0_stmt_9503.
Proof. vm_compute;reflexivity. Qed.
Lemma m1071:check_node dictionary lo_module_0_stmt_101584.
Proof. vm_compute;reflexivity. Qed.
Lemma m8350:check_node dictionary lo_module_0_stmt_93613.
Proof. vm_compute;reflexivity. Qed.
Lemma m8981:check_node dictionary lo_module_0_stmt_93364.
Proof. vm_compute;reflexivity. Qed.
Lemma m9611:check_node dictionary lo_module_0_stmt_92707.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma both : Store.acc 8981%num s=Store.acc 8351%num s /\
 Store.acc 8981%num s=[:: ~~is_zero (Store.acc 81799%num s)].
Proof.
 have [_ R]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87053)) Logic.eq_refl.
 rewrite value_mux value_ref !value_literal in R.
 cbn [LoFirrtl.type_of_fexpr] in R.
 have [_ [A _]]:=raw snap 1071%num 1861%num 3 2 m1071.
 have [_ [B _]]:=raw snap 8350%num 1072%num 1 1 m8350.
 have [_ [D _]]:=raw snap 8981%num 1072%num 0 0 m8981.
 rewrite (path_value snap _ _ _ _ RFJointNoAGates.p8351) B D
   (path_value snap _ _ _ _ p1072) A (path_value snap _ _ _ _ p1861) R.
 case:(is_zero _);split;reflexivity.
Qed.
Lemma off : is_zero (Store.acc 8321%num s)=true -> is_zero (Store.acc 8981%num s)=true.
Proof.
 move=> Low. have W:size (Store.acc 8321%num s) = 1 by rewrite (path_value snap _ _ _ _ p8321) fit_uint_low size_low.
 have B:=EventPortCommit.EventPortCommit.bit_false _ W Low.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m9611)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ t8315) (wire snap _ _ t8321) B RFJointEntry.comm in E.
 change (Store.acc 9611%num s=
  C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) [::false] (Store.acc 8315%num s))) in E.
 by rewrite (proj2 both) (path_value snap _ _ _ _ p81799) E RFJointClockEX.off.
Qed.
End Run.
Theorem blocked {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 is_zero (Store.acc 8856%num (lane_store v))=true ->
 is_zero (Store.acc 8981%num (lane_store w))=true.
Proof.
 move=> Stop. apply (off (PCPortRegisters.PCPortRegisters.snap w)).
 case E:(is_zero _);first reflexivity.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p8321) in E.
 have [T V]:=EventPortCommit.EventPortCommit.valid_mux (PCPortRegisters.PCPortRegisters.snap v).
 have D:=live v ValidWB w T (EventPortCommit.EventPortCommit.unfit _ _ E).
 cbn [data lane_store] in D. unfold lane_store in Stop.
 rewrite V in D. have [_ Fire]:=EventPortCommit.EventPortCommit.decompose _ _ D.
 by rewrite Fire in Stop.
Qed.
Print Assumptions blocked.
End RFJointFlushLine.
