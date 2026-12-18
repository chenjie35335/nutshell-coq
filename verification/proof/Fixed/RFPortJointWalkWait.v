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
 PCPortRegisters RFPortJointTokenIdle RFPortJointTokenRoute RFPortJointTokenQuietTypes
 RFPortJointPageLoadPF RFPortJointPageStorePF.
From NutFixed Require Import RFPortJointWalkRegister RFPortJointWalkTypes RFPortJointWalkSelect
 RFPortJointWalkClean RFPortJointTokenMiss RFPortJointTokenPriorFault.
Module RFJointWalkWait.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Theorem width choices init start xs phase prev sample states (v:edge_view choices phase prev sample states):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs prev -> size (Store.acc 4298%num (lane_store v))=3.
Proof.
 move=> Init Exec. case/lastP:xs Exec=>[|p i] Exec.
 - change (Some start=Some prev) in Exec. injection Exec as Eq. subst prev.
   have [old [Root [_ Zero]]]:=RFJointWalkRegister.initialized choices init start Init.
   by rewrite (RFJointWalkRegister.current_carry v old Root) Zero.
 - have [pr [Earlier Eval]]:=ProtocolRun.split_last choices start p i prev Exec.
   have [w _]:=successful_edge_view _ _ _ _ _ Eval.
   have Next:=RFJointWalkRegister.next_value w (RFJointWalkSelect.t4297 (PCPortRegisters.PCPortRegisters.snap w)).
   rewrite (RFJointWalkRegister.current_carry v _ (view_root w)) Next.
   case:(is_zero _);last reflexivity.
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Theorem prior choices init start xs p0 p1 prev i0 s0 i1 s1
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs prev ->
 Store.acc 4936%num (lane_store v)=[::false] ->
 Store.acc 4953%num (lane_store w)=[::true] ->
 Store.acc 80464%num (lane_store w)=[::false].
Proof.
 move=> Init Exec Miss Wait. have S0:=PCPortRegisters.PCPortRegisters.snap v.
 have S1:=PCPortRegisters.PCPortRegisters.snap w.
 have Next:=RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 S0).
 have W1:size (Store.acc 4298%num (lane_store w))=3.
 { rewrite (RFJointWalkRegister.current_carry w _ (view_root v)) Next.
   case:(is_zero _);last reflexivity.
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have Four:Store.acc 4298%num (lane_store w)=from_nat 3 4:=RFJointWalkSelect.detects4953 S1 W1 Wait.
 case E:(is_zero (Store.acc 5059%num (lane_store v))).
 - have [L P]:=RFJointTokenMiss.miss S0 Miss E. exact (RFJointTokenPriorFault.preserved v w L P).
 - have Two:=RFJointWalkSelect.detects5059 S0 (width _ _ _ _ _ _ _ _ v Init Exec) E.
   rewrite (RFJointWalkRegister.current_carry w _ (view_root v)) Next in Four.
   case:(is_zero _) in Four;last discriminate.
   have Run:=RFJointWalkSelect.entering S0 Two Four.
   have [L P]:=RFJointWalkClean.miss S0 Miss Run.
   exact (RFJointTokenPriorFault.preserved v w L P).
Qed.
Print Assumptions prior.
End RFJointWalkWait.
