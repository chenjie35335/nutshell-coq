From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 EventPortCommit EventPortCommitRegisters CSRPortCursorBase.
From NutFixed Require Import EventPortRegisters MemorySource MemoryObservation X0Logic CSRZero CSRPortTrapPulse.
Module ActualEventOrigin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma event_path:chain S.table S.base regs 1 9942%num 76623%num [::92391;93322;93000;94237;93852;23221;22575;22554].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem zero_step {choices p0 p1 previous input state next_input next_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)b:
 (b=EventPortRegisters.EventPortRegisters.V0 \/ b=EventPortRegisters.EventPortRegisters.V1) ->
 X0Logic.X0Logic.at_zero(lane_store v)(EventPortRegisters.EventPortRegisters.data b) ->
 Store.acc(EventPortRegisters.EventPortRegisters.reg b)(lane_store w)=zeros 1.
Proof.
 move=> Which Source.
 have Form:EventPortRegisters.EventPortRegisters.body b=@Emux VarOrder.T(@Eref VarOrder.T 76042%num)
  (@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T(EventPortRegisters.EventPortRegisters.data b)).
 { destruct Which as [-> | ->];reflexivity. }
 have Width:EventPortRegisters.EventPortRegisters.width b= 1 by destruct Which as [-> | ->].
 have Z:X0Logic.X0Logic.zero(C.value(EventPortRegisters.EventPortRegisters.body b)(lane_store v)(view_types v)).
 { rewrite Form. exact(MemorySource.MemorySource.hold_zero(view_types v)(lane_store v)_ 76042%num Source). }
 destruct Z as[n Value].
 rewrite(EventPortRegisters.EventPortRegisters.carry w b _ (view_root v))
 (EventPortRegisters.EventPortRegisters.next v b)Width Value.
 exact(CSRZero.CSRZero.fit_zero 1 n).
Qed.
Theorem quiet {choices p0 p1 p2 previous input state next_input next_state last_input last_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)
 (u:edge_view choices p2 next_state last_input last_state):
 MemorySource.MemorySource.clean(lane_store v) ->Store.acc 9942%num(lane_store u)=zeros 1.
Proof.
 move=> Clean.
 have Source:=MemoryObservation.MemoryObservation.source_zero(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v)Clean.
 have V0:=zero_step v w EventPortRegisters.EventPortRegisters.V0 (or_introl Logic.eq_refl)Source.
 have Carry:X0Logic.X0Logic.at_zero(lane_store w)76622%num.
 { exists 1. exact V0. }
 have V1:=zero_step w u EventPortRegisters.EventPortRegisters.V1 (or_intror Logic.eq_refl)Carry.
 rewrite(path_value(ActualEdgeSnapshot.ActualEdgeSnapshot.snap u)1 9942%num 76623%num _ event_path)V1.
 exact(CSRZero.CSRZero.fit_zero 1 1).
Qed.
Theorem trap_origin {choices p0 p1 p2 previous input state next_input next_state last_input last_state}
 (v:edge_view choices p0 previous input state)(w:edge_view choices p1 state next_input next_state)
 (u:edge_view choices p2 next_state last_input last_state):
 is_zero(Store.acc 9942%num(lane_store u))=false ->is_zero(Store.acc 77895%num(lane_store v))=false.
Proof.
 move=> Raised. case Low:(is_zero(Store.acc 77895%num(lane_store v)));last reflexivity.
 have Pulse:=CSRPortTrapPulse.CSRPortTrapPulse.pulse(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 change(~~is_zero(Store.acc 77895%num(lane_store v))=
 ((foldr orb false(Store.acc 78466%num(lane_store v)) || foldr orb false(Store.acc 78542%num(lane_store v))) && ~~is_zero(Store.acc 75994%num(lane_store v))))in Pulse.
 rewrite Low in Pulse.
 have Clean:MemorySource.MemorySource.clean(lane_store v).
 { unfold MemorySource.MemorySource.clean.
   destruct(is_zero(Store.acc 75994%num(lane_store v)));first reflexivity.
   destruct(foldr orb false(Store.acc 78466%num(lane_store v))),
    (foldr orb false(Store.acc 78542%num(lane_store v))); simpl in Pulse |- *;try discriminate;reflexivity. }
 rewrite(quiet v w u Clean)in Raised. discriminate Raised.
Qed.
Print Assumptions zero_step.
Print Assumptions quiet.
Print Assumptions trap_origin.
End ActualEventOrigin.
