From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerSnapshot CheckerRows CheckerWiring CheckerRoutes
 TLBExecution MemoryDataRequest PCPortRegisters EventPortSignals EventPortHistory EventPortRegisters EventPortDelay EventPortCommit EventPortVector.
Module EventPortWindow.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortRegisters.EventPortRegisters EventPortVector.EventPortVector.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp S.table.
Lemma clear x : is_zero x=true -> foldr orb false x=false.
Proof. elim:x=>[|b t IH];first done. rewrite is_zero_cons. move/andP=>[/eqP -> T]. exact (IH T). Qed.
Lemma quiet {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 is_zero (Store.acc 78542%num (C.current_values state))=true ->
 Store.acc 77856%num (C.current_values state)=[::false].
Proof.
 move=> Off. have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
    (EventPortVector.EventPortVector.member lo_module_0_stmt_20744 ltac:(do 29 right;by left))) Logic.eq_refl.
 rewrite MemoryDataRequest.MemoryDataRequest.unary_ref in V.
 change (Store.acc 77856%num (C.current_values state)=C.fit (Fuint 1)
  [::foldr orb false (Store.acc 78542%num (C.current_values state))]) in V.
 by rewrite V (clear _ Off).
Qed.
(* No stage index, WB pulse or EX validity appears in the source conditions.
   A retirement fixes the last three samples uniquely. *)
Definition conditions f total (issue:Store.t->Prop) (report:mask->Store.t->Prop) phase states :=
 match phase with
 | F.Initial => True
 | F.Cycle k => forall state, C.state_at [::] states=Some state ->
   let s:=C.current_values state in
   (k.+3 = total -> Store.acc 78466%num s=vector f /\ is_zero (Store.acc 78542%num s)=true /\
      (raised f -> issue s)) /\
   (k.+1 = total -> is_zero (Store.acc 11610%num s)=false /\
      ~~is_zero (Store.acc 19315%num s)=raised f /\ (raised f -> report f s))
 end.
Definition supported choices inputs issue report :=
 3 < R.input_count inputs /\ exists f,
 P.assumptions_along generated_lo_circuit choices inputs (conditions f (R.input_count inputs) issue report).
Theorem window choices inputs result issue report :
 generated_lo_run choices inputs=Some result -> supported choices inputs issue report ->
 exists f k older i0 s0 i1 s1 i2
 (v:edge_view choices (F.Cycle k) older i0 s0)
 (w:edge_view choices (F.Cycle k.+1) s0 i1 s1)
 (u:edge_view choices (F.Cycle k.+2) s1 i2 (C.final_state result)),
 Store.acc 76623%num (lane_store u)=[::raised f] /\
 (raised f -> Store.acc 76933%num (lane_store u)=from_nat 64 (cause f)) /\
 is_zero (Store.acc 8856%num (lane_store v))=false /\
 is_zero (Store.acc 11610%num (lane_store u))=false /\
 ~~is_zero (Store.acc 19315%num (lane_store u))=raised f /\
 (raised f -> issue (lane_store v)) /\ (raised f -> report f (lane_store u)).
Proof.
 move=> Run [Enough [f Along]].
 have Hist:=EventPortHistory.EventPortHistory.replay choices inputs result _ Run Along.
 destruct (R.input_count inputs) as [|[|[|k]]] eqn:Count;try discriminate Enough.
 have [s1 [i2 [u [Last [_ Prev]]]]]:=Hist.
 have [s0 [i1 [w [_ [Rw Old]]]]]:=Prev.
 have [older [i0 [v [First [Rv _]]]]]:=Old.
 have [Bits [Off Req]]:=proj1 (First _ (view_root v)) Logic.eq_refl.
 have [Active [Trap Resp]]:=proj2 (Last _ (view_root u)) Logic.eq_refl.
 have [Fire Accepted]:=EventPortCommit.EventPortCommit.commit_capture v w u Active.
 have X:=PCPortRegisters.PCPortRegisters.snap v.
 have [[T A] B]:=decode X f Bits Accepted (quiet X Off).
 exists f,k,older,i0,s0,i1,s1,i2,v,w,u.
 have NZ : k != 0 by rewrite -lt0n.
 have E : is_zero (Store.acc 76042%num (lane_store v))=true by rewrite Rv (negbTE NZ).
 have W : is_zero (Store.acc 76042%num (lane_store w))=true by rewrite Rw.
 split.
 - have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[Ty _]]]]]]:=EventPortSignals.EventPortSignals.widths.
   have Y:=EventPortDelay.EventPortDelay.valid_step w u V1 (or_intror Logic.eq_refl)
     (wire (PCPortRegisters.PCPortRegisters.snap w) _ _ Ty) W.
   have Z:=EventPortDelay.EventPortDelay.valid_step v w V0 (or_introl Logic.eq_refl) T E.
   cbn [reg data] in Y,Z. rewrite Y Z /lane_store A. by destruct (raised f).
 split.
 - move=> Act. have Y:=transfer w C1 u Logic.eq_refl. have Z:=transfer v C0 w Logic.eq_refl.
   cbn [reg data width lane_store] in Y,Z.
   rewrite /lane_store (EventPortSignals.EventPortSignals.cause (PCPortRegisters.PCPortRegisters.snap u)) Y Z (B Act).
   unfold cause. split_priority f.
 exact (conj Fire (conj Active (conj Trap (conj Req Resp)))).
Qed.
Print Assumptions window.
End EventPortWindow.
