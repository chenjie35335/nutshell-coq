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
From NutFixed Require Import CSRPortEventBanks DUTAdd64Cone.
Module CSRPortEventCapture.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortEventBanks.CSRPortEventBanks.
Definition pos b:= match b with
 F76000=>93459 | F76001=>93458 | F76002=>93457 | F76003=>93456 | F76004=>93455 | F76005=>93454 | F76006=>93453 | F76007=>93452 | F76008=>93451 | F76009=>93450 | F76010=>93449 | F76011=>93448 | F76012=>93447 | F76013=>93446 | F76014=>93445 | F76015=>93444 | F76016=>93443 | F76017=>93442 | F76018=>93441 | F76019=>93440 | F76020=>93439 | F76023=>93437 | F76026=>93435 | F76027=>93434 | F76028=>93433 | F76029=>93432 end.
Definition route b:= match b with
 F76000=>[::23577;94083] | F76001=>[::23576;94082] | F76002=>[::23575;94081] | F76003=>[::23574;94080] | F76004=>[::23573;94079] | F76005=>[::23572;94078] | F76006=>[::23571;94077] | F76007=>[::23570;94076] | F76008=>[::23569;94075] | F76009=>[::23568;94074] | F76010=>[::23567;94073] | F76011=>[::23566;94072] | F76012=>[::23565;94071] | F76013=>[::23564;94070] | F76014=>[::23563;94069] | F76015=>[::23562;94068] | F76016=>[::23561;94067] | F76017=>[::23560;94066] | F76018=>[::23559;94065] | F76019=>[::23558;94064] | F76020=>[::23557;94063] | F76023=>[::23555;94061] | F76026=>[::23553;94059] | F76027=>[::23552;94058] | F76028=>[::23551;94057] | F76029=>[::23550;94056] end.
Definition ref := @Eref VarOrder.T.
Definition stmt b := @Snode VarOrder.T (data b)
 (@Emux VarOrder.T (ref 8924%num) (ref (source b)) (ref (reg b))).
Definition positions := map pos banks.
Lemma locations : CheckerWiring.select positions = map stmt banks.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma paths : all (fun b=>chain S.table S.base CheckerWiring.regs (width b) (dest b) (reg b) (route b)) banks.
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
 have Snap := EdgeSnapshot.snapshot v.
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
 rewrite (path_value (EdgeSnapshot.snapshot u) _ _ _ _ P)
   (path_value Snap _ _ _ _ P) Z V !fitted_twice.
 by case:(is_zero (Store.acc 8924%num (C.current_values (view_state v)))).
Qed.
Lemma locked : (is_zero (Store.acc 8924%num x)=true -> forall b, held b y = held b x) /\
 (is_zero (Store.acc 8924%num x)=false -> forall b, held b y = fresh b x).
Proof. split; move=> E b; by rewrite step /captured E. Qed.
End Edge.
Print Assumptions locked.
End CSRPortEventCapture.
