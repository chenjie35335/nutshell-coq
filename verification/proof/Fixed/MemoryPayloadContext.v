From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot RFPortObservation
 RFPortJointWindow RFPortJointStatusVisible RFPortJointSatpVisible CSRPortPhysical CSRPortData
 CSRPortModeLogic CSRPortModeHistory.
Module MemoryPayloadContext.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation satp:=RFJointSatpLedger.spec.
Local Notation status:=RFJointStatusLedger.spec.
Local Notation previous:=CSRPortModeLogic.CSRPortModeLogic.reference.
Definition mode old past:=if ~~is_zero (extract 17 17 (status past))
 then extract 12 11 (status past) else previous old.
Definition translating old past:= (extract 63 60 (satp past)==from_nat 4 8) && (mode old past!=from_nat 2 3).
Section Trace.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variables (init:C.sample) (initial:C.circuit_state) (xs:seq C.sample) (old:Store.t) (rest:seq Store.t).
Local Notation past:=(old::rest).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Hypothesis Log:RFObservation.logged choices initial xs states (s::past).
Theorem actual:
 Store.acc 21029%num s=satp past /\ C.fit (Fuint 64) (Store.acc 21061%num s)=status past /\
 Store.acc 19164%num s=previous old.
Proof.
 have [p [prev [k [u [Tail [Y [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [before [j [v [_ [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 split.
 - have [_ [_ [_ [prior [Root [[_ [_ B]] _]]]]]]:=RFJointSatpLedger.history _ _ _ _ _ _ Init Tail.
   refine (Logic.eq_trans (CSRPortPhysical.CSRPortPhysical.current snap CSRPortPhysical.CSRPortPhysical.RSatp) _).
   change (CSRPortData.CSRPortData.read s 11069%num=satp past).
   rewrite /CSRPortData.CSRPortData.read Y (proj2 (proj2 (RFJointSatpLedger.carry u Eval prior Root))) B.
   exact (Logic.eq_sym (RFJointSatpLedger.canon _ (RFJointSatpLedger.spec_size _))).
 split.
 - have [_ [prior [Root [[_ [_ B]] _]]]]:=RFJointStatusLedger.history _ _ _ _ _ _ Init Tail.
   have V:Store.acc 21061%num s=CSRPortData.CSRPortData.read s 11523%num:=
      CSRPortPhysical.CSRPortPhysical.current snap CSRPortPhysical.CSRPortPhysical.RMstatus.
   rewrite V /CSRPortData.CSRPortData.read Y (proj2 (proj2 (RFJointStatusLedger.carry u Eval prior Root))) B.
   rewrite /CSRPortData.CSRPortData.norm fit_idempotent.
   exact (Logic.eq_sym (RFJointStatusLedger.canon _ (RFJointStatusLedger.spec_size _))).
 rewrite Y X. exact (CSRPortModeHistory.CSRPortModeHistory.carry_ref v u).
Qed.
End Trace.
Print Assumptions actual.
End MemoryPayloadContext.
