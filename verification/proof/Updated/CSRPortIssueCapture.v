From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortIssueRegisters DUTAdd64Cone.
Module CSRPortIssueCapture.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortIssueRegisters.CSRPortIssueRegisters.
Definition pos b := match b with Inst=>93408|Unit=>93449|Func=>93450|Left=>93460|Right=>93461 end.
Definition route b := match b with Inst=>94032|Unit=>94073|Func=>94074|Left=>94084|Right=>94085 end.
Definition stmt b := @Snode VarOrder.T (data b)
 (@Emux VarOrder.T (ref 8924%num) (ref (source b)) (ref (reg b))).
Definition positions := map pos banks.
Lemma locations : CheckerWiring.select positions = map stmt banks.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma paths : all (fun b=>chain S.table S.base CheckerWiring.regs (width b) (dest b) (reg b) [::route b]) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma widths : all (fun b => check_wire S.table S.base (reg b) (width b) &&
  check_wire S.table S.base (source b) (width b)) banks.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member b : List.In (stmt b) lo_module_0_stmts.
Proof.
 have H : List.In (stmt b) (map stmt banks) := List.in_map stmt _ _ (listed b).
 rewrite -locations in H. apply (selected_nth_member (@Sskip VarOrder.T) _ positions); last exact H.
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Definition fresh b (s:Store.t) := C.fit (Fuint (width b)) (Store.acc (source b) s).
Definition held b (s:Store.t) := Store.acc (dest b) s.
Definition captured b (s:Store.t) := if is_zero (Store.acc 8924%num s) then held b s else fresh b s.
Section Edge.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma step b : held b y = captured b x.
Proof.
 have P := N.all_list_member _ _ _ _ paths (listed b).
 have /andP[A B] := N.all_list_member _ _ _ _ widths (listed b).
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _ (member b)) Logic.eq_refl.
 unfold ref in V. rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (wire Snap _ _ A) (wire Snap _ _ B) in V.
 change (Store.acc (data b) x = C.fit (Fuint (maxn (width b) (width b)))
   (if ~~is_zero (Store.acc 8924%num x)
    then zext (Nat.max (width b) (width b)-width b) (Store.acc (source b) x)
    else zext (Nat.max (width b) (width b)-width b) (Store.acc (reg b) x))) in V.
 rewrite maxnn Nat.max_id subnn !zext0 in V.
 have Z := transfer v b u Logic.eq_refl.
 unfold captured,held,fresh. unfold lane_store in Z,V |- *.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ P)
   (path_value Snap _ _ _ _ P) Z V !fitted_twice.
 by case:(is_zero (Store.acc 8924%num (C.current_values (view_state v)))).
Qed.
Lemma locked : (is_zero (Store.acc 8924%num x)=true -> forall b, held b y = held b x) /\
 (is_zero (Store.acc 8924%num x)=false -> forall b, held b y = fresh b x).
Proof. split; move=> E b; by rewrite step /captured E. Qed.
End Edge.
Print Assumptions locked.
End CSRPortIssueCapture.
