From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution PCPortRegisters
 RFPortJointBusyOrigin RFPortJointTokenBoundary RFPortJointTokenFirst RFPortJointClearHistory
 RFPortJointTokenOutput RFPortJointTokenPriorFault.
From NutFixed Require Import RFPortJointWalkOwner RFPortJointFaultBack RFPortJointFaultYoung RFPortJointClearStep
 RFPortJointNoA LSUIdleHistory RFPortJointTokenTranslated RFPortJointFaultRisk.
From NutFixed Require Import RFPortJointWalkMark RFPortJointWalkClear RFPortJointExitRun.
Module RFJointWalkNormal.
Export SharedCircuitAliases.ExportCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P:=LoRunPrefixSamples.LoRunPrefixSamples.
Import ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Hypothesis Active:RFJointExitRun.rules choices start inputs.
Hypothesis Reg:RFJointWalkClear.registers choices inputs start.
Theorem page : RFJointClearHistory.page_ok choices inputs start.
Proof.
 move=> xs rest prev i states w Split Exec Eval Busy.
 have [Low|[Status [prefix [j [before [v [Eq [Earlier [Prev Case]]]]]]]]]:=
   RFJointTokenBoundary.classify choices _ start xs _ _ _ _ w Init Exec Busy;first exact Low.
 case Translation:(Store.acc 80458%num (lane_store v)==[::true;false]).
 - have One:=elimT eqP Translation.
   case:Status=>[Zero|Wait]; last exact (RFJointTokenTranslated.quiet choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier One Wait).
   have Full:P.samples inputs=prefix++j::i::rest by rewrite Split Eq -cats1 -catA.
   have [Idle _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start prefix (j::i::rest) before j prev v Init Along Full Earlier.
   have [_ [_ SC]]:=RFJointNoA.actual choices inputs start prefix (j::i::rest) before j prev v Init Along Full Earlier.
   have [Idle2 _]:=LSUIdleHistory.LSUIdleHistory.observed choices inputs start xs (i::rest) prev i states w Init Along Split Exec.
   have First:=RFJointWalkOwner.seen choices inputs start Init Along prefix (j::i::rest) _ _ _ _ v Full Earlier Idle One.
   have New:RFJointBusyOrigin.pending (lane_store w)->RFJointClearStep.resident (lane_store w).
   { move=> Bad. exfalso. exact (Bad Zero). }
   have Second:=RFJointClearStep.source w _ _ _ Init Exec Busy New Idle2.
   have [Warm PF]:=RFJointFaultYoung.blocked v w First Second Idle SC.
   exfalso. exact (RFJointFaultBack.next choices _ start prefix _ _ _ _ _ _ _ v w Init Earlier One Warm PF Zero).
 - have NotOne:=elimF eqP Translation.
   have Full:P.samples inputs=prefix++j::i::rest by rewrite Split Eq -cats1 -catA.
   destruct Case as [[Empty Wait]|[[Valid Mark]|[One Zero]]].
   + exfalso. apply NotOne.
     exact (RFJointWalkMark.waiting choices inputs start Init Along Active prefix _ _ _ _ _ v Full Earlier Wait).
   + have [LD ST]:=RFJointWalkClear.marked choices inputs start Init Along Active Reg
       prefix (i::rest) _ _ _ v Full Earlier Valid Mark.
     exact (RFJointTokenPriorFault.preserved v w LD ST).
   + exfalso. exact (NotOne One).
Qed.
End Prefix.
Print Assumptions page.
End RFJointWalkNormal.
