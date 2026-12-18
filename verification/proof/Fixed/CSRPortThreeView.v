From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import EventPortSignals EventPortDelay.
Module CSRPortThreeView.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Signals := EventPortSignals.EventPortSignals.
Module Commit := EventPortCommit.EventPortCommit.
Module Delay := EventPortDelay.EventPortDelay.
Definition positions := [::19773;23000;22999].
Definition statements := [::lo_module_0_stmt_19773;lo_module_0_stmt_23000;lo_module_0_stmt_22999].
Lemma locations : select positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma right_arg : chain S.table S.base regs 64 76038%num 75911%num [::23541].
Proof. vm_compute. reflexivity. Qed.
Lemma left_arg : chain S.table S.base regs 64 76039%num 75913%num [::23540].
Proof. vm_compute. reflexivity. Qed.
Lemma function : chain S.table S.base regs 7 76037%num 8366%num [::23542].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Definition adr word := C.fit (Fuint 12) (extract 11 0 word).
Definition src word := C.fit (Fuint 64) (extract 63 0 word).
Definition payload word := C.fit (Fuint 32) (extract 31 0 word).
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma ports :
 Store.acc 78898%num s = adr (src (Store.acc 8355%num s)) /\
 Store.acc 76039%num s = src (Store.acc 8356%num s) /\
 Store.acc 76037%num s = C.fit (Fuint 7) (Store.acc 8366%num s).
Proof.
 have [_ [a [A AV]]] := S.nodes snap _ _ (member lo_module_0_stmt_19773 ltac:(by left)).
 have [_ [b [B BV]]] := S.nodes snap _ _ (member lo_module_0_stmt_23000 ltac:(right;by left)).
 have [_ [c [D DV]]] := S.nodes snap _ _ (member lo_module_0_stmt_22999 ltac:(do 2 right;by left)).
 change (Some (extract 11 0 (Store.acc 76038%num s)) = Some a) in A.
 change (Some (extract 63 0 (Store.acc 8355%num s)) = Some b) in B.
 change (Some (extract 63 0 (Store.acc 8356%num s)) = Some c) in D.
 have Ea := Some_inj A. have Eb := Some_inj B. have Ec := Some_inj D. subst a b c.
 change (Store.acc 78898%num s = adr (Store.acc 76038%num s)) in AV.
 change (Store.acc 75911%num s = src (Store.acc 8355%num s)) in BV.
 change (Store.acc 75913%num s = src (Store.acc 8356%num s)) in DV.
 rewrite AV (path_value snap _ _ _ _ right_arg) BV (path_value snap _ _ _ _ left_arg) DV.
 rewrite /src !fitted_twice. split; first reflexivity. split; first reflexivity.
 exact (path_value snap _ _ _ _ function).
Qed.
(* A failed reference fetch is encoded as ADDI x0,x0,0. *)
Lemma instruction :
 is_zero (Store.acc 11610%num s) = false ->
 Store.acc 19145%num s <> from_nat 32 19 ->
 Store.acc 19145%num s = payload (Store.acc 8989%num s).
Proof.
 move=> Valid NotNop. case Status:(is_zero (Store.acc 75730%num s)); last exact (Signals.instruction snap Valid Status).
 exfalso. apply NotNop.
 have /andP[_ /andP[_ /andP[_ /andP[B _]]]]:=Signals.widths.
 have [U X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Signals.member lo_module_0_stmt_26307 ltac:(do 7 right;by left))) Logic.eq_refl.
 have [V Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Signals.member lo_module_0_stmt_26308 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ Z]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Signals.member lo_module_0_stmt_26309 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite value_mux !value_ref in X. rewrite value_mux !value_ref in Y. rewrite value_ref in Z.
 cbn [L.type_of_fexpr] in U,V,X,Y,Z. rewrite (wire snap _ _ B) in U,X. change (TE.vtyp 75729%num te=Fuint 32) in U.
 rewrite U in V,Y. change (TE.vtyp 75728%num te=Fuint 32) in V.
 rewrite Z V Y Valid X Status. reflexivity.
Qed.
End Snapshot.
Section Three.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation ex := (lane_store v).
Local Notation obs := (lane_store u).
Theorem committed :
 is_zero (Store.acc 11610%num obs) = false ->
 Store.acc 19145%num obs <> from_nat 32 19 ->
 Store.acc 19145%num obs = payload (Store.acc 76035%num ex) /\
 Store.acc 75994%num ex = [::true] /\
 Store.acc 8409%num ex = [::true].
Proof.
 move=> Live NotNop. have [Fire Valid] := Commit.commit_capture v w u Live.
 have [_ Transfer] := Delay.instruction v w u Fire.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 split; last exact (conj Valid (Commit.from_capture Snap Fire)).
 have I := instruction (PCPortRegisters.PCPortRegisters.snap u) Live NotNop.
 unfold lane_store in Transfer |- *. by rewrite I Transfer (path_value Snap _ _ _ _ Signals.dut).
Qed.
End Three.
Print Assumptions ports.
Print Assumptions committed.
End CSRPortThreeView.
