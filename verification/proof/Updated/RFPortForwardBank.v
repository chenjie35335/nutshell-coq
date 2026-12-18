From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutUpdated Require Import DUTAdd64Cone.
From NutUpdated Require Import RFPortForwardTypes.
Module RFForwardBank.
Import CSRRead.
Module W:=RFForwardTypes.
Definition indices : seq nat := iota 1 31.
Definition bank_register index : VarOrder.T := RFTrace.bank index.
Definition read_index right : VarOrder.T := if right then (8498%num) else (8499%num).
Definition read_output right : VarOrder.T := if right then (81297%num) else (81348%num).
Definition mux_identifier right index : VarOrder.T :=
 N.of_nat ((if right then 81330 else 81381) - index).
Definition literal_width index :=
 if index < 2 then 1 else if index < 4 then 2 else
 if index < 8 then 3 else if index < 16 then 4 else 5.
Definition read_parameters right index : ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.lane_parameters := {|
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_extract := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_data_alias := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_select := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_gate := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_zero := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data := (0%num);
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination := read_index right;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index := index;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width := literal_width index;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal := from_nat (literal_width index) index |}.
Definition src p:=read_index p.
Definition row p k := hit (mux_identifier p k) (gate (T.comparison (read_parameters p k))
 (ref (bank_register k)) (ref (mux_identifier p k.-1))).
Definition valid p k := row p k && (check_wire S.table S.base (bank_register k) 64 &&
 (check_type_targets [::mux_identifier p k.-1] (Fuint 64) W.result &&
 ((literal_width k <= 5) && (zext (5 - literal_width k) (from_nat (literal_width k) k) == from_nat 5 k)))).
Lemma checked p : all (valid p) indices.
Proof. destruct p;vm_compute;reflexivity. Qed.
Definition indices5 := iota 0 32.
Lemma literals : all (fun x=>all (fun k=>(from_nat 5 x == from_nat 5 k) == (k == x)) indices5) indices5.
Proof. vm_compute. reflexivity. Qed.
Lemma encoded i k : i<32 -> k<32 -> (from_nat 5 i == from_nat 5 k)=(k==i).
Proof.
 move=> A B. have X:i \in indices5 by rewrite /indices5 mem_iota.
 have Y:k \in indices5 by rewrite /indices5 mem_iota.
 exact (eqP (allP (allP literals _ X) _ Y)).
Qed.
Lemma index_l p : chain S.table S.base regs 5 (src p)
 (if p then 1206%num else 1208%num) (if p then [::93952] else [::93951]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary W.result.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma index_width p : size (Store.acc (src p) s)=5.
Proof. by rewrite (path_value snap _ _ _ _ (index_l p)) T.fit_uint_low size_low. Qed.
Lemma src_t p : TE.vtyp (src p) te=Fuint 5.
Proof. destruct p;[exact (W.t8498 snap)|exact (W.t8499 snap)]. Qed.
Lemma step p k : 0<k -> k<32 ->
 Store.acc (mux_identifier p k) s =
 C.fit (Fuint 64) (if Store.acc (src p) s == from_nat 5 k then Store.acc (bank_register k) s
 else Store.acc (mux_identifier p k.-1) s).
Proof.
 move=> Pos Bound.
 have In:k \in indices by rewrite /indices mem_iota Pos.
 have /andP[H /andP[B /andP[Tail /andP[Le /eqP Enc]]]]:=allP (checked p) _ In.
 have Ty:=W.types snap _ _ Tail (mux_identifier p k.-1) ltac:(by rewrite inE).
 have [_ V]:=read snap _ _ H Logic.eq_refl.
 rewrite /gate (T.value_mux64 (T.comparison (read_parameters p k)) (ref (bank_register k))
  (ref (mux_identifier p k.-1)) s te (wire snap _ _ B) Ty) !T.value_ref in V.
 have Comp:C.value (T.comparison (read_parameters p k)) s te=[::Store.acc (src p) s == from_nat 5 k]:=
   T.comparison_normalized (read_parameters p k) te s (src_t p) (index_width p)
   (size_from_nat _ _) Le Enc.
 rewrite Comp in V.
 cbn [E.type_of_fexpr ref] in V. rewrite (wire snap _ _ B) Ty in V.
 rewrite V. by case: (_ == _).
Qed.
Lemma lookup p i : 0<i -> i<32 -> Store.acc (src p) s=from_nat 5 i ->
 forall k, i<=k -> k<32 ->
 Store.acc (mux_identifier p k) s=C.fit (Fuint 64) (Store.acc (bank_register i) s).
Proof.
 move=> Pos Bound Code.
 elim=> [|k IH] Le B.
 - have No:=leq_trans Pos Le. discriminate No.
 - rewrite (step p _ (ltn0Sn k) B) Code (encoded _ _ Bound B).
   case Same:(k.+1==i).
   + by rewrite (eqP Same).
   + have Strict:i<k.+1 by rewrite ltn_neqAle eq_sym Same.
     rewrite (IH Strict (ltnW B)) T.fit_idempotent. reflexivity.
Qed.
End Actual.
Print Assumptions lookup.
End RFForwardBank.
