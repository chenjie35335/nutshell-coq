From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import FixedCSRReadPorts FixedCSRPrefixTypes FixedCSRXLen CheckerSnapshot.
From NutFixed Require Import FixedCSRPrefixWires RFPortCSRIALign ForwardNodes.
Module RFJointCSRAdjust.
Import FixedCSRReadPorts.FixedCSRReadPorts FixedCSRPrefixWires.FixedCSRPrefixWires.
Definition rhs f:=match f with
| RW=>43909%num|RS=>29396%num|RC=>27226%num|RWI=>25055%num|RSI=>22859%num|RCI=>20527%num end.
Definition adjusted f:=match f with
| RW=>43907%num|RS=>29394%num|RC=>27224%num|RWI=>25053%num|RSI=>22857%num|RCI=>20525%num end.
Definition ones_gate f:=match f with
| RW=>43911%num|RS=>29398%num|RC=>27228%num|RWI=>25057%num|RSI=>22861%num|RCI=>20530%num end.
Lemma pad f: CSRRead.hit (ones_gate f) (mux (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 62) (ones 62)) (@Econst VarOrder.T (Fuint 62) (zeros 62))).
Proof. destruct f;vm_compute;reflexivity. Qed.
Definition checks f:=
 CSRRead.hit (rhs f) (@Eprim_unop VarOrder.T (Uextr 63 0) (r 20529%num)) &&
 CSRRead.hit (CSRIALign.mask f) (@Eprim_binop VarOrder.T Bcat (r (ones_gate f)) (@Econst VarOrder.T (Fuint 2) (zeros 2))) &&
 CSRRead.hit (adjusted f) (@Eprim_binop VarOrder.T Band (r (CSRIALign.mask f)) (r (rhs f))) &&
 CSRRead.hit (A.adjust (read f)) (mux (r (CSRIALign.align f)) (r (adjusted f)) (r (ordinary (read f)))).
Lemma verified f: checks f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table ForwardNodes.ForwardNodes.dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Definition value (st:Store.t) := low 64 (run_binop Band 64 64 CSRIALign.epc_bits (low 64 (Store.acc 20529%num st))).
Lemma adjusted_value f: TE.vtyp (ordinary (read f)) te=Fuint 64 ->
 Store.acc (A.adjust (read f)) s =
 if CSRIALign.compressed s then low 64 (Store.acc (ordinary (read f)) s) else value s.
Proof.
 move=> O. have /andP [/andP [/andP [L M] B] G]:=verified f.
 have Eq1:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ L).
 have Eq2:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ M).
 have Eq3:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ B).
 have Eq4:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ G).
 have T1:TE.vtyp (rhs f) te=Fuint 64:=proj1 Eq1.
 have T0:TE.vtyp (ones_gate f) te=Fuint 62:=proj1 (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (pad f))).
 have T2:TE.vtyp (CSRIALign.mask f) te=Fuint 64.
 { have T:=proj1 Eq2. cbn [L.type_of_fexpr r] in T. by rewrite T T0. }
 have T3:TE.vtyp (adjusted f) te=Fuint 64.
 { have T:=proj1 Eq3. cbn [L.type_of_fexpr r] in T. by rewrite T T2 T1. }
 have V1:=slice _ _ _ _ _ _ _ _ Eq1. rewrite bottom in V1.
 have V3:=pair _ _ _ _ _ _ _ _ _ Eq3 T2 T1.
 have [_ V4]:=gate _ _ _ _ Eq4 Logic.eq_refl Logic.eq_refl T3 O.
 have [Align Mask]:=CSRIALign.actual snap f.
 change (Store.acc (A.adjust (read f)) s=low 64
  (if is_zero (Store.acc (CSRIALign.align f) s) then Store.acc (ordinary (read f)) s else Store.acc (adjusted f) s)) in V4.
 rewrite V4 V3 Mask V1. unfold CSRRead.enabled in Align.
 case B0:(is_zero _) in Align |- *;case C0:(CSRIALign.compressed s) in Align |- *;try discriminate;reflexivity.
Qed.
End Runtime.
End RFJointCSRAdjust.
