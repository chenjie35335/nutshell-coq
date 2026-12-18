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
 LSUResponseRegister RFPortJointPageAlready RFPortJointPageToken
 RFPortJointTokenLaw RFPortJointTokenStep.
From NutFixed Require Import RFPortJointWalkFlag RFPortJointWalkFlagCone RFPortJointWalkSelect RFPortJointWalkWait
 RFPortJointWalkRegister RFPortJointWalkCarried RFPortJointWalkGate RFPortJointTokenHistory.
Module RFJointWalkFlagHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointTokenStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (init:C.sample) (start:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start.
Theorem clear :
 forall xs prev phase sample states (w:edge_view choices phase prev sample states),
 ProtocolRun.execute choices start xs prev ->
 Store.acc 3566%num (lane_store w)=[::true] ->
 Store.acc 4298%num (lane_store w)<>zeros 3 ->
 Store.acc 4288%num (lane_store w)=[::false].
Proof.
 elim/last_ind=>[|xs i IH] prev phase sample states w Trace Token High.
 - change (Some start=Some prev) in Trace. injection Trace as Eq. subst prev.
   have [old [Root [_ Init0]]]:=RFJointWalkFlag.initialized choices _ _ Init.
   by rewrite (RFJointWalkFlag.current_carry w old Root) Init0.
 - have [before [Earlier Eval]]:=ProtocolRun.split_last choices start xs i prev Trace.
   have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   have Snap:=PCPortRegisters.PCPortRegisters.snap v.
   have Step:=RFJointWalkFlag.next_value v (RFJointWalkFlagCone.t4287 Snap).
   rewrite (RFJointWalkFlag.current_carry w _ (view_root v)) Step.
   case Reset:(is_zero (Store.acc 3623%num (lane_store v)));last reflexivity.
   have Off:Store.acc 4287%num (lane_store v)=[::false].
   { case Active:(Store.acc 4298%num (lane_store v)==zeros 3).
     - rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
         (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) Reset in High.
       exact (RFJointWalkFlagCone.idle Snap (elimT eqP Active) High).
     - have Busy:Store.acc 4298%num (lane_store v)<>zeros 3 by move=> Eq;rewrite Eq eqxx in Active.
       have Width:=RFJointWalkWait.width choices init start xs _ _ _ _ v Init Earlier.
       have Stop:=RFJointWalkGate.empty Snap (RFJointWalkFlagCone.blocked Snap Width Busy).
       have [old [Root Prev]]:=RFJointTokenHistory.history choices _ start Init xs before Earlier.
       have [a [b [X [M _]]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
       have [Prior No]:=RFJointWalkCarried.carried v w _ _ X M Stop Token.
       have Silent:is_zero (Store.acc 5222%num (lane_store v))=true by rewrite No.
       exact (RFJointWalkFlagCone.stale Snap (IH _ _ _ _ v Earlier Prior Busy) Silent). }
   by rewrite Off.
Qed.
End Prefix.
Print Assumptions clear.
End RFJointWalkFlagHistory.
