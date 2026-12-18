From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import TLBAddressBuilders TLBAddressCursor TLBExecution ActualEdgeSnapshot.
Module TLBAddressPath.
Import CSRRead RFJointBits TLBAddressBuilders ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma t4290: check_wire S.table S.base 4290%num 32.
Proof. vm_compute;reflexivity. Qed.
Lemma p3649:chain S.table S.base CheckerWiring.regs 32 3649%num 4321%num [::98506].
Proof. vm_compute;reflexivity. Qed.
Lemma m5200: hit 5200%num (@Emux VarOrder.T (@Eref VarOrder.T (5204%num)) (@Eref VarOrder.T (5205%num)) (@Eref VarOrder.T (4290%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5033: hit 5033%num (@Emux VarOrder.T (@Eref VarOrder.T (5199%num)) (@Eref VarOrder.T (4290%num)) (@Eref VarOrder.T (5200%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5113: hit 5113%num (@Emux VarOrder.T (@Eref VarOrder.T (5167%num)) (@Eref VarOrder.T (4290%num)) (@Eref VarOrder.T (5166%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5106: hit 5106%num (@Emux VarOrder.T (@Eref VarOrder.T (5109%num)) (@Eref VarOrder.T (5113%num)) (@Eref VarOrder.T (4290%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5098: hit 5098%num (@Emux VarOrder.T (@Eref VarOrder.T (5005%num)) (@Eref VarOrder.T (4290%num)) (@Eref VarOrder.T (5106%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5066: hit 5066%num (@Emux VarOrder.T (@Eref VarOrder.T (5093%num)) (@Eref VarOrder.T (5098%num)) (@Eref VarOrder.T (4290%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5049: hit 5049%num (@Emux VarOrder.T (@Eref VarOrder.T (5059%num)) (@Eref VarOrder.T (5066%num)) (@Eref VarOrder.T (4290%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5032: hit 5032%num (@Emux VarOrder.T (@Eref VarOrder.T (5042%num)) (@Eref VarOrder.T (4290%num)) (@Eref VarOrder.T (5049%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4289: hit 4289%num (@Emux VarOrder.T (@Eref VarOrder.T (5017%num)) (@Eref VarOrder.T (5033%num)) (@Eref VarOrder.T (5032%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m5014: hit 5014%num (@Eprim_unop VarOrder.T (Uextr 31 0) (@Eref VarOrder.T (5392%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m4987: hit 4987%num (@Eref VarOrder.T (5014%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m4321: hit 4321%num (@Emux VarOrder.T (@Eref VarOrder.T (4947%num)) (@Eref VarOrder.T (4987%num)) (@Eref VarOrder.T (4290%num))).
Proof. vm_compute;reflexivity. Qed.
Definition bit s i := ~~is_zero (Store.acc i s).
Definition start s := bit s 5017%num && ~~bit s 5199%num && bit s 5204%num.
Definition advance s := ~~bit s 5017%num && ~~bit s 5042%num && bit s 5059%num &&
 bit s 5093%num && ~~bit s 5005%num && bit s 5109%num && ~~bit s 5167%num.
Definition current s := C.fit (Fuint 32) (Store.acc 4290%num s).
Definition route s := if start s then Store.acc 5205%num s
 else if advance s then Store.acc 5166%num s else current s.
Definition normalized (te:TE.env) s x a:=
 TE.vtyp x te=Fuint 32 /\ C.fit (Fuint 32) (Store.acc x s)=a.
Section Snapshot.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma projected x a:good te s x 32 a ->normalized te s x a.
Proof. move=> [T0 [V W]]. split;first exact T0. rewrite V. exact (T.fit_at_width _ _ W). Qed.
Lemma mux d c x y a b:hit d (gate (ref c) (ref x) (ref y)) ->
 normalized te s x a ->normalized te s y b ->
 normalized te s d (if bit s c then a else b).
Proof.
 move=> Hit [X A] [Y B]. have [Ty V]:=CSRRead.read snap _ _ Hit Logic.eq_refl.
 rewrite /gate T.value_mux !T.value_ref in V.
 cbn [ref gate E.type_of_fexpr] in Ty,V. rewrite X Y in Ty V.
 split;first exact Ty.
 rewrite V CheckerWiring.fitted_twice.
 change (C.fit (Fuint 32) (if bit s c then zext 0 (Store.acc x s)
            else zext 0 (Store.acc y s)) = (if bit s c then a else b)).
 by rewrite !zext0;case:(bit s c).
Qed.
Lemma held:normalized te s 4290%num (current s).
Proof. exact (conj (wire snap _ _ t4290) Logic.eq_refl). Qed.
Theorem report : Store.acc 3649%num s =
 if bit s 4947%num then NBitsDef.extract 31 0 (Store.acc 5392%num s) else current s.
Proof.
 have A:=alias snap _ _ _ _ m4987 (raw snap _ _ 31 0 m5014).
 have [_ Q]:=mux _ _ _ _ _ _ m4321 (projected _ _ A) held.
 rewrite (path_value snap _ _ _ _ p3649). exact Q.
Qed.
Lemma direct :normalized te s 5205%num (Store.acc 5205%num s).
Proof.
 have H:=root snap. have [_ [V W]]:=H. rewrite V. exact (projected _ _ H).
Qed.
Lemma choice :
 good te s 5169%num 9 (index (if bit s 5171%num then 1 else 0) (Store.acc 3621%num s)).
Proof.
 have [L [V W]]:=alias snap _ _ _ _ m4998 (slice snap _ _ 17 9 _ _ m5536 (virtual snap)).
 have [Q [R0 Y]]:=alias snap _ _ _ _ m4996 (slice snap _ _ 8 0 _ _ m5535 (virtual snap)).
 have [A H]:=CSRRead.read snap _ _ m5169 Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in A,H.
 rewrite L Q in A H. rewrite V R0 in H.
 change (TE.vtyp 5169%num te=Fuint 9) in A.
 change (Store.acc 5169%num s=C.fit (Fuint 9)
    (if bit s 5171%num then zext 0 (index 1 (Store.acc 3621%num s))
     else zext 0 (index 0 (Store.acc 3621%num s)))) in H.
 rewrite !zext0 in H.
 split;first exact A. rewrite H. case:(bit s 5171%num).
 - split;last exact W. exact (T.fit_at_width _ _ W).
 split;last exact Y. exact (T.fit_at_width _ _ Y).
Qed.
Theorem descend_actual :
 good te s 5166%num 32 (descend (Store.acc 3605%num s)
   (if bit s 5171%num then 1 else 0) (Store.acc 3621%num s)).
Proof.
 have A:=copied snap _ _ _ m5223 t3605.
 have B:=slice snap 5170%num 5223%num 29 10 _ _ m5170 A.
 have D:=alias snap _ _ _ _ m4882 B.
 have K:=cat2 snap _ _ _ _ _ _ _ m5168 D choice.
 exact (shift snap 5166%num 5168%num 3 _ _ m5166 K).
Qed.
Lemma lower :normalized te s 5166%num (Store.acc 5166%num s).
Proof.
 have H:=descend_actual. have [_ [V W]]:=H. rewrite V. exact (projected _ _ H).
Qed.
Lemma driver: normalized te s 4289%num (route s).
Proof.
 have U:=mux _ _ _ _ _ _ m5033 held (mux _ _ _ _ _ _ m5200 direct held).
 have D:=mux _ _ _ _ _ _ m5113 held lower.
 have E0:=mux _ _ _ _ _ _ m5106 D held.
 have F0:=mux _ _ _ _ _ _ m5098 held E0.
 have G0:=mux _ _ _ _ _ _ m5066 F0 held.
 have B:=mux _ _ _ _ _ _ m5049 G0 held.
 have V:=mux _ _ _ _ _ _ m5032 held B.
 have [T0 R]:=mux _ _ _ _ _ _ m4289 U V.
 split;first exact T0. rewrite R /route /start /advance.
 case:(bit s 5017%num).
 - by case:(bit s 5199%num);case:(bit s 5204%num).
 case:(bit s 5042%num);first by [].
 case:(bit s 5059%num);last by [].
 case:(bit s 5093%num);last by [].
 case:(bit s 5005%num);first by [].
 case:(bit s 5109%num);last by [].
 by case:(bit s 5167%num).
Qed.
End Snapshot.
Theorem step {choices phase previous inputs states phase' inputs' states'}
 (v:edge_view choices phase previous inputs states)
 (w:edge_view choices phase' states inputs' states'):
 Store.acc 4290%num (lane_store w) = route (lane_store v).
Proof.
 have A:=TLBAddressCursor.carry w TLBAddressCursor.Cursor _ (view_root v).
 rewrite (TLBAddressCursor.next v TLBAddressCursor.Cursor) /TLBAddressCursor.body
   /TLBAddressCursor.width /TLBAddressCursor.reg T.value_ref in A.
 exact (Logic.eq_trans A (proj2 (driver (ActualEdgeSnapshot.snap v)))).
Qed.
Print Assumptions report.
Print Assumptions step.
End TLBAddressPath.
