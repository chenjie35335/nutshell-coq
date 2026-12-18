From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot MemoryDataWidthRoute ForwardNodes RFPortJointZeroPath.
Module MemoryWidthSignal.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes CSRRead
 MscratchWriteOwnerZero.MscratchWriteOwnerZero RFJointZeroPath MemoryDataWidthRoute.MemoryDataWidthRoute.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Definition fit7:=C.fit (Fuint 7).
Definition report (load:bool):=if load then 9050%num else 9042%num.
Definition current (load:bool) s :=
 enabled s 1808%num && (if load then enabled s 13%num else ~~enabled s 13%num && enabled s 11%num).
Lemma muxes :
 [&& hit 1820%num (gate (ref 11%num) (ref 5%num) blank),
 hit 1814%num (gate (ref 13%num) (ref 5%num) blank),
 hit 1807%num (gate (ref 13%num) blank (ref 1820%num)),
 hit 1795%num (gate (ref 1808%num) (ref 1814%num) blank),
 hit 1787%num (gate (ref 1808%num) (ref 1807%num) blank),
 hit 1794%num (ref 1795%num),hit 985%num (ref 1794%num),
 hit 1786%num (ref 1787%num),hit 977%num (ref 1786%num),
 hit 9049%num (ref 7686%num) & hit 9041%num (ref 7682%num)].
Proof. vm_compute;reflexivity. Qed.
Section Runtime.
Context {choices phase before sample states} (v:edge_view choices phase before sample states).
Local Notation s:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
Lemma silence x c a: hit x (gate (ref c) (ref a) blank) ->
 (is_zero (Store.acc c s)=false -> cold s a) -> cold s x.
Proof.
 move=> Hit H. have [_ V]:=CSRRead.read snap _ _ Hit Logic.eq_refl.
 unfold cold. rewrite V. apply zero_fit. apply RFJointZeroPath.mux.
 - rewrite !value_ref. exact H.
 by move=> _.
Qed.
Lemma denied x c a: hit x (gate (ref c) blank (ref a)) ->
 (is_zero (Store.acc c s)=true -> cold s a) -> cold s x.
Proof.
 move=> Hit H. have [_ V]:=CSRRead.read snap _ _ Hit Logic.eq_refl.
 unfold cold. rewrite V. apply zero_fit. apply RFJointZeroPath.mux.
 - by move=> _.
 rewrite !value_ref. exact H.
Qed.
Lemma conn x y:Store.acc x s=fit7 (Store.acc y s) -> cold s y -> cold s x.
Proof. rewrite /cold. move=> -> Z. exact (zero_fit _ _ Z). Qed.
Ltac wire7 x y :=
 exact (MemoryDataWidthRoute.MemoryDataWidthRoute.reference v x y 7
  ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto)).
Lemma inactive load:current load s=false -> cold s (report load).
Proof.
 have /andP[A /andP[B /andP[D /andP[E /andP[G /andP[H /andP[I /andP[J /andP[K /andP[L M]]]]]]]]]]:=muxes.
 rewrite /current /enabled. destruct load; move=> Hold.
 - apply (conn 9050%num 9049%num);first wire7 9050%num 9049%num.
   apply (RFJointZeroPath.alias snap _ _ L).
   apply (conn 7686%num 986%num);first wire7 7686%num 986%num.
   apply (conn 986%num 985%num);first wire7 986%num 985%num.
   apply (RFJointZeroPath.alias snap _ _ I). apply (RFJointZeroPath.alias snap _ _ H).
   apply (silence _ _ _ E). move=> Fire. apply (silence _ _ _ B). move=> Read.
   rewrite Fire Read in Hold. discriminate Hold.
 apply (conn 9042%num 9041%num);first wire7 9042%num 9041%num.
 apply (RFJointZeroPath.alias snap _ _ M).
 apply (conn 7682%num 978%num);first wire7 7682%num 978%num.
 apply (conn 978%num 977%num);first wire7 978%num 977%num.
 apply (RFJointZeroPath.alias snap _ _ K). apply (RFJointZeroPath.alias snap _ _ J).
 apply (silence _ _ _ G). move=> Fire. apply (denied _ _ _ D). move=> NoRead.
 apply (silence _ _ _ A). move=> Write. rewrite Fire NoRead Write in Hold. discriminate Hold.
Qed.
Theorem signal load:
 fit7 (Store.acc (report load) s)=if current load s then fit7 (Store.acc 5%num s) else zeros 7.
Proof.
 case E:(current load s).
 - have /andP[Fire Select]:=E.
   have [Read Write]:=active_report_widths v (negbTE Fire).
   rewrite /fit7. destruct load.
   + by rewrite /report (Read (negbTE Select)) fitted_twice.
   move/andP:Select=>[NR W]. by rewrite /report (Write (negbFE (negbTE NR)) (negbTE W)) fitted_twice.
 have Zero:=inactive _ E.
 by rewrite /fit7 fit_uint_low (is_zero_zeros Zero) low_zeros.
Qed.
End Runtime.
Print Assumptions signal.
End MemoryWidthSignal.
