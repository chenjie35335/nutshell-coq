From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 EdgeSnapshot PCRegisterCapture.
Import PCRegisterCapture.PCRegisterCapture.
From NutFixed Require Import RFPortJointUnitRegister DUTAdd64Cone.
Module RFPortJointUnitCapture.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFPortJointUnitRegister.RFPortJointUnitRegister.
Definition pos (_:bank) :=93591.
Definition route (_:bank) :=94172.
Definition ref := @Eref VarOrder.T.
Definition stmt b := @Snode VarOrder.T (data b)
 (@Emux VarOrder.T (ref 8856%num) (ref (source b)) (ref (reg b))).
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
Definition captured b (s:Store.t) := if is_zero (Store.acc 8856%num s) then held b s else fresh b s.
Section Edge.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma step b : held b y = captured b x.
Proof.
 have P := N.all_list_member _ _ _ _ paths (listed b).
 have /andP[A B] := N.all_list_member _ _ _ _ widths (listed b).
 have Snap := EdgeSnapshot.snapshot v.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes Snap _ _ (member b)) Logic.eq_refl.
 unfold ref in V. rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V.
 rewrite (wire Snap _ _ A) (wire Snap _ _ B) in V.
 change (Store.acc (data b) x = C.fit (Fuint (maxn (width b) (width b)))
   (if ~~is_zero (Store.acc 8856%num x)
    then zext (Nat.max (width b) (width b)-width b) (Store.acc (source b) x)
    else zext (Nat.max (width b) (width b)-width b) (Store.acc (reg b) x))) in V.
 rewrite maxnn Nat.max_id subnn !zext0 in V.
 have Z := transfer v b u Logic.eq_refl.
 unfold captured,held,fresh. unfold lane_store in Z,V |- *.
 rewrite (path_value (EdgeSnapshot.snapshot u) _ _ _ _ P)
   (path_value Snap _ _ _ _ P) Z V !fitted_twice.
 by case:(is_zero (Store.acc 8856%num (C.current_values (view_state v)))).
Qed.
Lemma locked : (is_zero (Store.acc 8856%num x)=true -> forall b, held b y = held b x) /\
 (is_zero (Store.acc 8856%num x)=false -> forall b, held b y = fresh b x).
Proof. split; move=> E b; by rewrite step /captured E. Qed.
End Edge.
Theorem capture {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc 8856%num (lane_store v))=false ->
 Store.acc 8279%num (lane_store u)=C.fit (Fuint 3) (Store.acc 8876%num (lane_store v)).
Proof. move=> H. exact (proj2 (locked v u) H FunctionUnit). Qed.
Lemma input: chain S.table S.base CheckerWiring.regs 3 8876%num 8367%num [::23171].
Proof. vm_compute. reflexivity. Qed.
Theorem unit_at_wb {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1) :
 is_zero (Store.acc 8856%num (lane_store v))=false ->
 Store.acc 8279%num (lane_store u)=C.fit (Fuint 3) (Store.acc 8367%num (lane_store v)).
Proof.
 move=> H. rewrite (capture v u H) /lane_store (path_value (EdgeSnapshot.snapshot v) _ _ _ _ input).
 exact (fit_idempotent _ _).
Qed.
Print Assumptions unit_at_wb.
End RFPortJointUnitCapture.
