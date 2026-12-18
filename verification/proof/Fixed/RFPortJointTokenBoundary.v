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
 PCPortRegisters RFPortJointBusyOrigin RFPortJointPageState RFPortJointClockPins
 RFPortJointTokenHistory RFPortJointTokenStep RFPortJointTokenPriorFault RFPortJointTokenTranslated.
Module RFJointTokenBoundary.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition overlap x y:=
 (Store.acc 3566%num x=[::false] /\ is_zero (Store.acc 5059%num x)=false) \/
 (Store.acc 3566%num x=[::true] /\ Store.acc 3542%num x=[::true]) \/
 (Store.acc 80458%num x=[::true;false] /\ Store.acc 80458%num y=zeros 2).
Theorem classify choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 RFJointBusyOrigin.pending (C.next_registers (view_state view)) ->
 Store.acc 80464%num (lane_store view)=[::false] \/
 ((Store.acc 80458%num (lane_store view)=zeros 2 \/
   Store.acc 80458%num (lane_store view)=[::false;true]) /\
  exists prefix i before (v:edge_view choices (F.Cycle (size prefix)) before i previous),
    xs=rcons prefix i /\ ProtocolRun.execute choices start prefix before /\
    R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] before i false=Some previous /\
    overlap (lane_store v) (lane_store view)).
Proof.
 move=> Init Trace Busy.
 case/lastP:xs Trace=>[|prefix i] Trace.
 - change (Some start=Some previous) in Trace. injection Trace as E. subst previous.
   left. exact (RFJointTokenPriorFault.initial choices init _ _ _ _ view Init).
 have Snap:=PCPortRegisters.PCPortRegisters.snap view.
 have [p PF]:=RFJointClockPins.bit _ (proj2 (RFJointClockPins.a80464 Snap)).
 destruct p;last by left.
 have State:=RFJointPageState.alternatives choices init start _ _ _ _ _ view Init Trace Busy PF.
 right. split;first exact State.
 have [before [Earlier Eval]]:=ProtocolRun.split_last choices start prefix i previous Trace.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 exists prefix,i,before,v. split;first reflexivity. split;first exact Earlier. split;first exact Eval.
 have [old [Root Prev]]:=RFJointTokenHistory.history choices init start Init prefix before Earlier.
 have [a [b [A [B L]]]]:=RFJointTokenHistory.current choices _ _ _ _ v old Root Prev.
 destruct a.
 - right. destruct b;first exact (or_introl (conj A B)).
   have PrevState:=L Logic.eq_refl Logic.eq_refl. right. split;first exact PrevState.
   destruct State as [Cold|Warm];first exact Cold.
   have Low:=RFJointTokenTranslated.quiet choices init start prefix _ _ _ _ _ _ _ v view Init Earlier PrevState Warm.
   exfalso. have F:=Logic.eq_trans (Logic.eq_sym Low) PF. discriminate F.
 - left. split;first exact A.
   case Q:(is_zero _);last reflexivity.
   have Off:=RFJointTokenPriorFault.idle v view A Q.
   exfalso. have F:=Logic.eq_trans (Logic.eq_sym Off) PF. discriminate F.
Qed.
Print Assumptions classify.
End RFJointTokenBoundary.
