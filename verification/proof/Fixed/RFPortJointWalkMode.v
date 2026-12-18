From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenTypes RFPortJointTokenCapture.
From NutFixed Require Import RFPortJointHitFlow.
From NutFixed Require Import RFPortJointWalkCompare.
From NutFixed Require Import CSRPortModeTypes.
Module RFJointWalkMode.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
Lemma m79523:hit 79523%num (@Eref VarOrder.T (76599%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m78871:hit 78871%num (@Eprim_unop VarOrder.T (Uextr 19 19) (@Eref VarOrder.T (79523%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m78870:hit 78870%num (@Eref VarOrder.T (78871%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m76937:hit 76937%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (78870%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m78873:hit 78873%num (@Eprim_unop VarOrder.T (Uextr 18 18) (@Eref VarOrder.T (79523%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m78872:hit 78872%num (@Eref VarOrder.T (78873%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m76938:hit 76938%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (78872%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m78876:hit 78876%num (@Eprim_unop VarOrder.T (Uextr 12 11) (@Eref VarOrder.T (79523%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m78874:hit 78874%num (@Eref VarOrder.T (78876%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m78878:hit 78878%num (@Eprim_unop VarOrder.T (Uextr 17 17) (@Eref VarOrder.T (79523%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m78877:hit 78877%num (@Eref VarOrder.T (78878%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma m78875:hit 78875%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (78877%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma m76939:hit 76939%num (@Emux VarOrder.T (@Eref VarOrder.T (78875%num)) (@Eref VarOrder.T (78874%num)) (@Eref VarOrder.T (76658%num))).
Proof. vm_compute;reflexivity. Qed.
Lemma p3599:chain S.table S.base regs 1 3599%num 76937%num [::99338;102844;93906;23209;22571].
Proof. vm_compute;reflexivity. Qed.
Lemma p3600:chain S.table S.base regs 1 3600%num 76938%num [::99337;102843;93905;23208;22570].
Proof. vm_compute;reflexivity. Qed.
Lemma p3601:chain S.table S.base regs 2 3601%num 76939%num [::99336;102842;93904;23207;22569].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.base S.table TE.vtyp dictionary.
Section Run.
Context {choices p0 p1 s0 s1 st0 st1 t0 t1}
 (a:S.snapshot choices p0 s0 st0 t0)
 (b:S.snapshot choices p1 s1 st1 t1).
Local Notation x:=(C.current_values st0).
Local Notation y:=(C.current_values st1).
Definition same i:=TE.vtyp i t0=TE.vtyp i t1 /\ Store.acc i x=Store.acc i y.
Theorem stable:
 Store.acc 76599%num y=C.fit (Fuint 64) (Store.acc 76599%num x) ->
 Store.acc 76658%num y=C.fit (Fuint 2) (Store.acc 76658%num x) ->
 Store.acc 3599%num x=Store.acc 3599%num y /\
 Store.acc 3600%num x=Store.acc 3600%num y /\ Store.acc 3601%num x=Store.acc 3601%num y.
Proof.
 move=> Status Mode.
 have [T0 E0]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes a _ _ (find_member _ m79523)) Logic.eq_refl.
 have [T1 E1]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes b _ _ (find_member _ m79523)) Logic.eq_refl.
 have V79523:same 79523%num.
 { unfold same. rewrite T0 T1 E0 E1 !T.value_ref.
   cbn [LoFirrtl.type_of_fexpr].
   by rewrite (CSRPortModeTypes.CSRPortModeTypes.t76599 a)
      (CSRPortModeTypes.CSRPortModeTypes.t76599 b) Status CheckerWiring.fitted_twice. }
 have V78871:=RFJointHitFlow.unary a b _ _ _ m78871 V79523.
 have V78870:=RFJointHitFlow.alias a b _ _ m78870 V78871.
 have V76937:=RFJointHitFlow.unary a b _ _ _ m76937 V78870.
 have V78873:=RFJointHitFlow.unary a b _ _ _ m78873 V79523.
 have V78872:=RFJointHitFlow.alias a b _ _ m78872 V78873.
 have V76938:=RFJointHitFlow.unary a b _ _ _ m76938 V78872.
 have V78876:=RFJointHitFlow.unary a b _ _ _ m78876 V79523.
 have V78874:=RFJointHitFlow.alias a b _ _ m78874 V78876.
 have V78878:=RFJointHitFlow.unary a b _ _ _ m78878 V79523.
 have V78877:=RFJointHitFlow.alias a b _ _ m78877 V78878.
 have V78875:=RFJointHitFlow.unary a b _ _ _ m78875 V78877.
 have [P0 L]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes a _ _ (find_member _ m76939)) Logic.eq_refl.
 have [P1 R0]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes b _ _ (find_member _ m76939)) Logic.eq_refl.
 have [TA _]:=S.nodes a _ _ (find_member _ m78874).
 have [TB _]:=S.nodes a _ _ (find_member _ m78876).
 have A:TE.vtyp 78874%num t0=Fuint 2.
 { rewrite TA. cbn [LoFirrtl.type_of_fexpr]. by rewrite TB. }
 have B:=Logic.eq_trans (Logic.eq_sym (proj1 V78874)) A.
 have Eq:Store.acc 76939%num x=Store.acc 76939%num y.
 { rewrite L R0 !T.value_mux !T.value_ref.
   cbn [LoFirrtl.type_of_fexpr].
   rewrite (CSRPortModeTypes.CSRPortModeTypes.t76658 a)
      (CSRPortModeTypes.CSRPortModeTypes.t76658 b) Mode A B (proj2 V78875) (proj2 V78874).
   case:(is_zero (Store.acc 78875%num y));last reflexivity.
   change (C.fit (Fuint 2) (zext 0 (Store.acc 76658%num x))=
      C.fit (Fuint 2) (zext 0 (C.fit (Fuint 2) (Store.acc 76658%num x)))).
   by rewrite !zext0 CheckerWiring.fitted_twice. }
 by rewrite (path_value a _ _ _ _ p3599) (path_value b _ _ _ _ p3599) (proj2 V76937)
   (path_value a _ _ _ _ p3600) (path_value b _ _ _ _ p3600) (proj2 V76938)
   (path_value a _ _ _ _ p3601) (path_value b _ _ _ _ p3601) Eq.
Qed.
End Run.
Print Assumptions stable.
End RFJointWalkMode.
