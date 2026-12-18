From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring TLBExecution
 CommitPCContract PCPortRegisters EventPortRegisters EventPortPriority EventPortSignals.
Module EventPortDelay.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone EventPortRegisters.EventPortRegisters.
Import EventPortPriority.EventPortPriority.
Definition positions := [::21578;21579;21580;21581].
Definition statements := [::lo_module_0_stmt_21578;lo_module_0_stmt_21579;lo_module_0_stmt_21580;lo_module_0_stmt_21581].
Lemma locations : select positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env TE.vtyp.
Lemma pending st : List.In st statements -> List.In st (C.pending lo_module_0_stmts).
Proof.
 move=> H. have M: List.In st lo_module_0_stmts.
 { move: H. rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
   move=> i M. exact (N.all_list_member _ _ _ _ bounds M). }
 destruct H as [<-|[<-|[<-|[<-|[]]]]];exact (snode_is_pending _ _ _ M).
Qed.
Lemma extension_in_view choices phase previous inputs states
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (76615%num) (ActualRegisterLane.lane_store view) =
 CommitPCContract.CommitPCContract.pc_sign_extension39 (Store.acc (76034%num) (ActualRegisterLane.lane_store view)).
Proof.
 have P1 : List.In lo_module_0_stmt_21578 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply pending. by left. }
 have P2 : List.In lo_module_0_stmt_21579 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply pending. right. by left. }
 have P3 : List.In lo_module_0_stmt_21580 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply pending. right. right. by left. }
 have P4 : List.In lo_module_0_stmt_21581 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
 {apply pending. right. right. right. by left. }
 have [_ [w1 [E1 S1]]] := ActualFlatEdgeView.view_nodes view _ _ P1.
 change (Some (extract 38 38 (Store.acc (76034%num) (ActualRegisterLane.lane_store view))) = Some w1) in E1.
 have Eq1 := Some_inj E1. subst w1.
 change (Store.acc (77850%num) (ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 (Store.acc (76034%num) (ActualRegisterLane.lane_store view)))) in S1.
 have [_ [w2 [E2 S2]]] := ActualFlatEdgeView.view_nodes view _ _ P2.
 change (Some (extract 0 0 (Store.acc (77850%num) (ActualRegisterLane.lane_store view))) = Some w2) in E2.
 have Eq2 := Some_inj E2. subst w2.
 change (Store.acc (77849%num) (ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (77850%num) (ActualRegisterLane.lane_store view)))) in S2.
 rewrite S1 in S2.
 have [T3 [w3 [E3 S3]]] := ActualFlatEdgeView.view_nodes view _ _ P3.
 change (TE.vtyp (77848%num) (ActualFlatEdgeView.view_types view) = Fuint 25) in T3.
 change (Some (if ~~ is_zero (Store.acc (77849%num) (ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false) = Some w3) in E3.
 have Eq3 := Some_inj E3. subst w3.
 change (Store.acc (77848%num) (ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (Store.acc (77849%num) (ActualRegisterLane.lane_store view))
   then nseq 25 true else nseq 25 false)) in S3.
 rewrite S2 in S3.
 have PCType : TE.vtyp (76034%num) (ActualFlatEdgeView.view_types view) = Fuint 39.
 {have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[Ty _]]]]]]]:=EventPortSignals.EventPortSignals.widths.
  exact (wire (PCPortRegisters.PCPortRegisters.snap view) _ _ Ty). }
 have [_ [w4 [E4 S4]]] := ActualFlatEdgeView.view_nodes view _ _ P4.
 change (Some (LoFirrtl.ebinop_op Bcat
   (TE.vtyp (77848%num) (ActualFlatEdgeView.view_types view))
   (TE.vtyp (76034%num) (ActualFlatEdgeView.view_types view))
   (Store.acc (77848%num) (ActualRegisterLane.lane_store view))
   (Store.acc (76034%num) (ActualRegisterLane.lane_store view))) = Some w4) in E4.
 rewrite T3 PCType in E4.
 change (Some (cat (Store.acc (76034%num) (ActualRegisterLane.lane_store view))
   (Store.acc (77848%num) (ActualRegisterLane.lane_store view))) = Some w4) in E4.
 have Eq4 := Some_inj E4. subst w4.
 cbn [LoFirrtl.type_of_fexpr] in S4. rewrite T3 PCType in S4.
 change (Store.acc (76615%num) (ActualRegisterLane.lane_store view) = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
   (cat (Store.acc (76034%num) (ActualRegisterLane.lane_store view))
        (Store.acc (77848%num) (ActualRegisterLane.lane_store view)))) in S4.
 rewrite S3 in S4. exact S4.
Qed.


(* Same two clock edges as IMCExceptionEventDelay. *)
Lemma valid_step {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1) b :
 (b=V0 \/ b=V1) -> TE.vtyp (data b) (view_types v)=Fuint 1 ->
 is_zero (Store.acc 76042%num (lane_store v))=true ->
 Store.acc (reg b) (lane_store w)=C.fit (Fuint 1) (Store.acc (data b) (lane_store v)).
Proof.
 move=> Which T Reset. rewrite (carry w b _ (view_root v)) (next v b).
 have Form : body b=@Emux VarOrder.T (ref 76042%num) (@Econst VarOrder.T (Fuint 1) [::false]) (ref (data b))
   by destruct Which as [-> | ->].
 have Size : width b = 1 by destruct Which as [-> | ->].
 rewrite Form Size /ref value_mux !value_ref. cbn [L.type_of_fexpr]. rewrite T Reset. by rewrite ?zext0.
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation ex := (lane_store v).
Local Notation wb := (lane_store w).
Local Notation obs := (lane_store u).
Theorem valid_and_cause f : V.frontier_facts (view_types v) ex (input f) ->
 is_zero (Store.acc 76042%num ex)=true -> is_zero (Store.acc 76042%num wb)=true ->
 Store.acc 76623%num obs=[::raised f] /\ Store.acc 76933%num obs=from_nat 64 (cause f).
Proof.
 move=> H E W. have [[T A] [_ B]] := decode (PCPortRegisters.PCPortRegisters.snap v) f H.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[X _]]]]]]:=EventPortSignals.EventPortSignals.widths.
 split.
 - have Y:=valid_step w u V1 (or_intror Logic.eq_refl)
     (wire (PCPortRegisters.PCPortRegisters.snap w) _ _ X) W.
   have Z:=valid_step v w V0 (or_introl Logic.eq_refl) T E.
   cbn [reg data] in Y,Z. rewrite Y Z /lane_store A. by destruct (raised f).
 - have Y:=transfer w C1 u Logic.eq_refl. have Z:=transfer v C0 w Logic.eq_refl.
   cbn [reg data width lane_store] in Y,Z.
   rewrite /lane_store (EventPortSignals.EventPortSignals.cause (PCPortRegisters.PCPortRegisters.snap u)) Y Z B.
   destruct f;last destruct stMis,ldMis,ldPage,stPage. all:reflexivity.
Qed.
Theorem pc : Store.acc 76614%num obs = CommitPCContract.CommitPCContract.pc_sign_extension39
   (C.fit (Fuint 39) (Store.acc 7676%num ex)).
Proof.
 have Y:=transfer w P1 u Logic.eq_refl. have Z:=transfer v P0 w Logic.eq_refl.
 cbn [reg data width] in Y,Z. rewrite Y Z (extension_in_view _ _ _ _ _ v) /lane_store
   (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut_pc).
 by rewrite /CommitPCContract.CommitPCContract.pc_sign_extension39 !fit_idempotent.
Qed.
Theorem instruction : is_zero (Store.acc 8856%num ex)=false ->
 Store.acc 76612%num obs=C.fit (Fuint 64) (Store.acc 8408%num ex) /\
 Store.acc 8989%num obs=C.fit (Fuint 64) (Store.acc 8408%num ex).
Proof.
 move=> Active. split.
 - have Y:=transfer w I1 u Logic.eq_refl. have Z:=transfer v I0 w Logic.eq_refl.
   cbn [reg data width] in Y,Z. by rewrite Y Z /lane_store
   (path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut) !fit_idempotent.
 - have Y:=transfer w Commit u Logic.eq_refl. have Z:=transfer v WB w Logic.eq_refl.
   cbn [reg data width lane_store] in Y,Z. by rewrite /lane_store Y
   (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ EventPortSignals.EventPortSignals.commit)
   Z (EventPortSignals.EventPortSignals.wb_value (PCPortRegisters.PCPortRegisters.snap v) Active) !fit_idempotent.
Qed.
End Triple.
End EventPortDelay.
