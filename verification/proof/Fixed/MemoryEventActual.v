From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot EventPortCommit EventPortRegisters ActualEventOrigin ActualEventInitial
 MemoryCertificate MemoryObservation CSRPortTrapLogic CSRPortTrapPulse RFPortObservation.
Module MemoryEventActual.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone EventPortRegisters.EventPortRegisters.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition pulse x:=(CSRPortTrapPulse.CSRPortTrapPulse.sync x || CSRPortTrapPulse.CSRPortTrapPulse.irq x) &&
 lsb (Store.acc 75994%num x).
Definition warm x:=is_zero (Store.acc 76042%num x).
Definition launch x:=warm x && pulse x.
Definition inflight (ss:seq Store.t):=if ss is x::_ then launch x else false.
Definition waiting (ss:seq Store.t):=if ss is w::past then warm w && inflight past else false.
Definition delivered (ss:seq Store.t):=if ss is _::past then waiting past else false.
Section Signal.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma input:
 TE.vtyp 76624%num te=Fuint 1 /\ Store.acc 76624%num x=[::pulse x].
Proof.
 have [T0 V0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (MemoryObservation.MemoryObservation.member _
   (MemoryObservation.MemoryObservation.subset lo_module_0_stmt_20807 ltac:(right;by left)))) Logic.eq_refl.
 have [T1 V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (MemoryObservation.MemoryObservation.member _
   (MemoryObservation.MemoryObservation.subset lo_module_0_stmt_20744 ltac:(by left)))) Logic.eq_refl.
 change (TE.vtyp 76936%num te=Fuint 1) in T0.
 change (TE.vtyp 77856%num te=Fuint 1) in T1.
 change (Store.acc 76936%num x=C.fit (Fuint 1) [::CSRPortTrapPulse.CSRPortTrapPulse.sync x]) in V0.
 change (Store.acc 77856%num x=C.fit (Fuint 1) [::CSRPortTrapPulse.CSRPortTrapPulse.irq x]) in V1.
 have Ty:=MemoryObservation.MemoryObservation.type1 snap 75994%num ltac:(by left).
 have [b Value]:=ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 75993%num x).
 have Valid:Store.acc 75994%num x=[::b].
 { rewrite (path_value snap _ _ _ _ EventPortCommit.EventPortCommit.accepted). exact Value. }
 have N2:=S.nodes snap _ _ (MemoryObservation.MemoryObservation.member _
  (MemoryObservation.MemoryObservation.subset lo_module_0_stmt_21564 ltac:(do 2 right;by left))).
 have V2:=CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ N2 T1 Ty.
 have T2:=proj1 N2. cbn [LoFirrtl.type_of_fexpr] in T2. rewrite T1 Ty in T2.
 change (TE.vtyp 77858%num te=Fuint 1) in T2.
 have N3:=S.nodes snap _ _ (MemoryObservation.MemoryObservation.member _
  (MemoryObservation.MemoryObservation.subset lo_module_0_stmt_21565 ltac:(do 3 right;by left))).
 have V3:=CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ N3 T0 Ty.
 have T3:=proj1 N3. cbn [LoFirrtl.type_of_fexpr] in T3. rewrite T0 Ty in T3.
 change (TE.vtyp 77857%num te=Fuint 1) in T3.
 have N4:=S.nodes snap _ _ (MemoryObservation.MemoryObservation.member _
  (MemoryObservation.MemoryObservation.subset lo_module_0_stmt_21566 ltac:(do 4 right;by left))).
 have V4:=CSRPortTrapLogic.CSRPortTrapLogic.binary _ _ _ _ _ _ _ _ _ _ N4 T2 T3.
 have T4:=proj1 N4. cbn [LoFirrtl.type_of_fexpr] in T4. rewrite T2 T3 in T4.
 change (TE.vtyp 76624%num te=Fuint 1) in T4.
 split;first exact T4.
 rewrite /pulse V4 V3 V2 V1 V0 Valid.
 by case:(CSRPortTrapPulse.CSRPortTrapPulse.sync x);case:(CSRPortTrapPulse.CSRPortTrapPulse.irq x);destruct b.
Qed.
End Signal.
Lemma t76622:check_wire S.table S.base 76622%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma updated {choices phase previous sample states}
 (v:edge_view choices phase previous sample states) b bit :
 (b=V0 \/ b=V1) -> TE.vtyp (data b) (view_types v)=Fuint 1 ->
 Store.acc (data b) (lane_store v)=[::bit] ->
 Store.acc (reg b) (C.next_registers (view_state v))=[::warm (lane_store v) && bit].
Proof.
 move=> Which Ty D.
 have Form:body b=@Emux VarOrder.T (@Eref VarOrder.T 76042%num)
   (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (data b)) by destruct Which as [-> | ->].
 have W:EventPortRegisters.EventPortRegisters.width b= 1 by destruct Which as [-> | ->].
 rewrite (next v b) Form W value_mux !value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Ty D /warm.
 by case:(is_zero _);destruct bit.
Qed.
Section Prefix.
Variables (choices:F.invalid_choices) (sample:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some initial.
Lemma root_exists xs states stores : RFObservation.logged choices initial xs states stores ->
 exists st,C.state_at [::] states=Some st.
Proof.
 move=> Log. destruct Log as [|p prev earlier i final st Prior Eval Root].
 - have [a [A _]]:=ActualEventInitial.ActualEventInitial.initialized V0 _ _ _ Init.
   exact (ex_intro _ a A).
 exact (ex_intro _ st Root).
Qed.
Lemma history xs states stores : RFObservation.logged choices initial xs states stores ->
 forall state,C.state_at [::] states=Some state ->
 Store.acc 76622%num (C.next_registers state)=[::inflight stores] /\
 Store.acc 76623%num (C.next_registers state)=[::waiting stores] /\
 Store.acc 76623%num (C.current_values state)=[::delivered stores].
Proof.
 move=> Log. induction Log as [|prefix prev past i final st Prior IH Eval Root];move=> state At.
 - have [a [A [_ Z]]]:=ActualEventInitial.ActualEventInitial.initialized V0 _ _ _ Init.
   have [b [B [Y X]]]:=ActualEventInitial.ActualEventInitial.initialized V1 _ _ _ Init.
   rewrite At in A,B. have Ea:=Some_inj A. have Eb:=Some_inj B. subst a. subst b.
   exact (conj Z (conj X Y)).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in At,Root.
 have E:=Some_inj At. subst state. have E':=Some_inj Root. subst st.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have [T V]:=input Snap.
 have D:=updated v V0 (pulse (lane_store v)) (or_introl Logic.eq_refl) T V.
 have [prevst Old]:=root_exists _ _ _ Prior.
 have [A [B _]]:=IH prevst Old.
 have X:=Logic.eq_trans (carry v V0 prevst Old) A.
 have Y:=Logic.eq_trans (carry v V1 prevst Old) B.
 have U:=updated v V1 (inflight past) (or_intror Logic.eq_refl) (wire Snap _ _ t76622) X.
 exact (conj D (conj U Y)).
Qed.
Theorem signal xs states stores state te phase :
 RFObservation.logged choices initial xs states stores ->
 S.snapshot choices phase states state te ->
 Store.acc 9942%num (C.current_values state)=[::delivered stores].
Proof.
 move=> Log Snap. have [_ [_ V]]:=history _ _ _ Log _ (S.root Snap).
 rewrite (path_value Snap _ _ _ _ ActualEventOrigin.ActualEventOrigin.event_path) V.
 by case:(delivered stores).
Qed.
End Prefix.
Print Assumptions signal.
End MemoryEventActual.
