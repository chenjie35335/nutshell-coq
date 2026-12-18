From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutProof Require Import MUL64Arithmetic MULHighArithmetic.
From NutFixed Require Import RFPortArithmetic RFPortCommit RFPortALU RFPortWriteback RFPortCapture RFPortLocalStep RFPortMulOperands RFPortMul RFPortMulPipeline.
Import CheckerRows.CheckerRows ReferenceLayout ReferenceTypes RFEffect RFObservation RFAssertions.
Module RFProduct.
Import ActualFlatEdgeView ActualRegisterLane.
Module H := DUTMULHighResultFacts.
Module M := MUL64Arithmetic.MUL64Arithmetic.
Module A := RFArithmetic.
Lemma signed_width b : size b = 65 ->
 C.fit (Fsint 65) (C.fit (Fuint 65) b) = b.
Proof. move=> W. rewrite (P.fit_at_width _ _ W). exact (M.signed_fit_exact _ _ W). Qed.
Lemma eval_hi x y :
 A.evaluate A.MulHi x y = extract 127 64 (full_mul x y).
Proof.
 change (C.fit (Fuint 64) (extract 127 64 (C.fit (Fuint 128) (full_mul x y))) = extract 127 64 (full_mul x y)).
 rewrite (P.fit_uint_low 128) (RFMultiply.extract_low 127 64 128 _ Logic.eq_refl).
 exact (P.fit_at_width _ _ (size_extract 127 64 (full_mul x y))).
Qed.
Lemma eval_lo x y :
 A.evaluate A.MulLo x y = low 64 (full_mul x y).
Proof.
 change (C.fit (Fuint 64) (extract 63 0 (C.fit (Fuint 128) (full_mul x y))) = low 64 (full_mul x y)).
 rewrite (P.fit_uint_low 128) (RFMultiply.extract_low 63 0 128 _ Logic.eq_refl).
 rewrite -(@low_as_extract 64 _ Logic.eq_refl). exact (P.fit_at_width _ _ (size_low _ _)).
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Section Views.
Context choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4
 (v0:ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.edge_view choices p2 s1 i2 s2)
 (v3:ActualFlatEdgeView.edge_view choices p3 s2 i3 s3)
 (v4:ActualFlatEdgeView.edge_view choices p4 s3 i4 s4).
Local Notation x := (Store.acc 76047%num (lane_store v0)).
Local Notation y := (Store.acc 76046%num (lane_store v0)).
Theorem high :
 Store.acc 76045%num (lane_store v0) = from_nat 7 3 ->
 Store.acc 76045%num (lane_store v4) = from_nat 7 3 ->
 Store.acc 76391%num (lane_store v4) = A.evaluate A.MulHi x y.
Proof.
 move=> Start Finish.
 have [Left Right] := DUTMULHighInputLookup.actual_inputs v0 H.UnsignedUnsigned Start.
 have X := DUTMULHighInputLookup.source_width v0 false.
 have Y := DUTMULHighInputLookup.source_width v0 true.
 change (size x = 64) in X. change (size y = 64) in Y.
 change (Store.acc 79615%num (lane_store v0) = zext 1 x) in Left.
 change (Store.acc 79613%num (lane_store v0) = zext 1 y) in Right.
 have Zx : size (zext 1 x) = 65 by rewrite size_zext X.
 have Zy : size (zext 1 y) = 65 by rewrite size_zext Y.
 rewrite (DUTMULFullPipelineArithmetic.four_edge_high_result choices p0 p1 p2 p3 p4
  older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 v0 v1 v2 v3 v4 H.UnsignedUnsigned Finish).
 rewrite Left Right (signed_width _ Zx) (signed_width _ Zy) eval_hi.
 rewrite -(MULHighArithmetic.MULHighArithmetic.unsigned_extended_product _ _ X Y).
 symmetry. exact (RFMultiply.extract_low 127 64 128 _ Logic.eq_refl).
Qed.
Theorem low_result :
 Store.acc 76045%num (lane_store v0) = from_nat 7 0 ->
 Store.acc 76045%num (lane_store v4) = from_nat 7 0 ->
 Store.acc 76391%num (lane_store v4) = A.evaluate A.MulLo x y.
Proof.
 move=> Start Finish.
 have [L0 R0] := DUTMULInputLookup.actual_inputs v0 Start.
 have X := DUTMULHighInputLookup.source_width v0 false.
 have Y := DUTMULHighInputLookup.source_width v0 true.
 change (size x = 64) in X. change (size y = 64) in Y.
 have [_ [Left [Right Pipe]]] := MDUMultiplierPipelineAlignment.four_edge_alignment
   choices p0 p1 p2 p3 p4 older i0 s0 i1 s1 i2 s2 i3 s3 i4 s4 v0 v1 v2 v3 v4.
 have Width := DUTMULProductInputs.actual_product_width v1.
 rewrite !(@M.signed_fit_exact _ _ Width) in Pipe.
 have [CL CR] := DUTMULProductInputs.actual_casts v1.
 rewrite (DUTMULResult.actual_result v4 Finish) (DUTMULResult.actual_mul_output v4) Pipe
  (DUTMULProduct.actual_product v1) /M.calculate CL CR Left Right.
 rewrite !(P.fit_uint_low 65) !(M.signed_fit_exact _ _ (size_low _ _)).
 rewrite !(@low_low _ 64 65 Logic.eq_refl) L0 R0 eval_lo.
 have LX : low 64 x = x by rewrite -{1}X low_size.
 have LY : low 64 y = y by rewrite -{1}Y low_size.
 by rewrite LX LY.
Qed.
End Views.
Definition request (high:bool) := from_nat 7 (if high then 3 else 0).
Definition mode (high:bool) := if high then A.MulHi else A.MulLo.
Lemma route : chain S.table S.base regs 64 8858%num 76391%num [::23189].
Proof. vm_compute. reflexivity. Qed.
Lemma peel choices initial xs states s stores :
 logged choices initial xs states (s::stores) ->
 exists prefix previous sample (view:edge_view choices (F.Cycle (size prefix)) previous sample states),
 logged choices initial prefix previous stores /\ s = lane_store view /\
 (exists st te, S.snapshot choices (F.Cycle (size prefix)) states st te /\ C.current_values st = s).
Proof.
 move=> Log. remember (s::stores) as ss eqn:Eq in Log.
 destruct Log as [|prefix previous prior sample states st Log Eval Root]; first discriminate.
 have [v _] := successful_edge_view _ _ _ _ _ Eval.
 have [r [te Snap]] := S.evaluated _ _ _ _ _ _ Eval.
 injection Eq as Curr Past. subst prior. subst s.
 exists prefix,previous,sample,v. split; first exact Log.
 rewrite (view_root v) in Root. have E := Some_inj Root. subst st.
 split; first reflexivity. exists r,te. split; first exact Snap.
 have V := view_root v. rewrite (S.root Snap) in V. by rewrite (Some_inj V).
Qed.
Lemma window choices initial xs states s4 s3 s2 s1 s0 rest (upper:bool) :
 logged choices initial xs states (s4::s3::s2::s1::s0::rest) ->
 Store.acc 76045%num s0 = request upper ->
 Store.acc 76045%num s4 = request upper ->
 low 64 (Store.acc 8858%num s4) =
 low 64 (A.evaluate (mode upper) (Store.acc 76047%num s0) (Store.acc 76046%num s0)).
Proof.
 move=> Log Start Finish.
 have [p4 [st3 [i4 [v4 [L3 [E4 [r [te [Snapshot Eq]]]]]]]]] := peel _ _ _ _ _ _ Log.
 have [p3 [st2 [i3 [v3 [L2 _]]]]] := peel _ _ _ _ _ _ L3.
 have [p2 [st1 [i2 [v2 [L1 _]]]]] := peel _ _ _ _ _ _ L2.
 have [p1 [st0 [i1 [v1 [L0 _]]]]] := peel _ _ _ _ _ _ L1.
 have [p0 [older [i0 [v0 [_ [E0 _]]]]]] := peel _ _ _ _ _ _ L0.
 have Wire := path_value Snapshot _ _ _ _ route. rewrite Eq in Wire.
 rewrite Wire -!P.fit_uint_low P.fit_idempotent.
 subst s4. subst s0. destruct upper.
 - rewrite (high _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 Start Finish). reflexivity.
 - rewrite (low_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 Start Finish). reflexivity.
Qed.
Import RFWriteback RFLocalStep RFLaneEvent RFCommit RFCapture.
Lemma suffix choices initial xs states stores :
 logged choices initial xs states stores ->
 forall prefix rest, stores = prefix ++ rest ->
 exists ys previous, logged choices initial ys previous rest.
Proof.
 move=> Log prefix. revert xs states stores Log. induction prefix as [|s prefix IH]; move=> xs states stores Log.
 - move=> rest Eq. subst stores. exists xs,states. exact Log.
 - move=> rest Eq. subst stores.
   have [ys [previous [sample [v [Prior _]]]]] := peel _ _ _ _ _ _ Log.
   exact (IH ys previous _ Prior rest Logic.eq_refl).
Qed.
(* The return must belong to the actual EX capture selected by the WB
   ledger. Its request is four actual samples earlier, excluding Initial. *)
Inductive operation_at e s prev past : Prop :=
 | alu_event : RFALU.operation_at e s prev past -> operation_at e s prev past
 | mul_event f upper origin s3 s2 s1 first stalls rest :
   List.In f A.families -> A.op f = mode upper ->
   selected e s = Some (A.out f) -> wrote (index e) prev = true ->
   owner past = Some origin -> past = stalls ++ origin::s3::s2::s1::first::rest ->
   Store.acc 8279%num prev = from_nat 3 2 ->
   Store.acc 76045%num first = request upper -> Store.acc 76045%num origin = request upper ->
   A.operand (A.left_alias f) (A.left f) s = Store.acc 76047%num first ->
   A.operand (A.right_alias f) (A.right f) s = Store.acc 76046%num first ->
   operation_at e s prev past.
Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition operations e choices samples result :=
 forall state stores, C.state_at [::] (C.final_state result) = Some state ->
 actual_log choices samples result stores ->
 enabled (target (path e)) choices (observation samples) state ->
 match behead stores with
 | [::] => event e (C.current_values state) [::]
 | prev::past => operation_at e (C.current_values state) prev past
 end.
Theorem checked_operations e choices samples result :
 List.In e lanes -> generated_lo_run choices samples = Some result ->
 operations e choices samples result ->
 property (target (path e)) choices (observation samples) (C.final_state result).
Proof.
 move=> In Run Steps. apply (checked_transactions e choices samples result In Run).
 move=> st stores Root Log On. have T := Steps st stores Root Log On.
 destruct Log as [init [_ Log]].
 destruct stores as [|cur [|prev past]]; try exact T.
 change (operation_at e (C.current_values st) prev past) in T.
 destruct T as [Alu|f upper origin s3 s2 s1 first stalls rest M Op Sel Hit Owner Past Unit Start Finish X Y].
 - have Values := RFALU.results _ _ _ _ _ Log.
   exact (RFALU.from_operation e _ _ _ (List.Forall_inv_tail (List.Forall_inv_tail Values)) Alu).
 - have UnitEq : unit_for (A.op f) = MduLane by rewrite Op; destruct upper.
   apply (retire e _ _ _ f origin _ _ M Sel Hit Owner X Y).
   + rewrite UnitEq. exact Unit.
   + subst past.
     have [xs [states Valid]] := suffix _ _ _ _ _ Log (cur::prev::stalls)
       (origin::s3::s2::s1::first::rest) Logic.eq_refl.
     rewrite UnitEq Op. exact (window _ _ _ _ _ _ _ _ _ _ _ Valid Start Finish).
Qed.
End RFProduct.
Print Assumptions RFProduct.checked_operations.
