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
Module RFJointHitFlow.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.base S.table TE.vtyp dictionary.
Lemma unary_ref op source store te :
 C.value (@Eprim_unop VarOrder.T op (@Eref VarOrder.T source)) store te=
 LoFirrtl.eunop_op op (TE.vtyp source te) (Store.acc source store).
Proof. reflexivity. Qed.
Section Run.
Context {choices p0 p1 s0 s1 st0 st1 t0 t1}
 (a:S.snapshot choices p0 s0 st0 t0)
 (b:S.snapshot choices p1 s1 st1 t1).
Local Notation x:=(C.current_values st0).
Local Notation y:=(C.current_values st1).
Definition same i:=TE.vtyp i t0=TE.vtyp i t1 /\ Store.acc i x=Store.acc i y.
Lemma alias k i:hit k (@Eref VarOrder.T i) -> same i -> same k.
Proof.
 move=> M [Ti Vi].
 have [P L]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes a _ _ (find_member _ M)) Logic.eq_refl.
 have [Q R]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes b _ _ (find_member _ M)) Logic.eq_refl.
 unfold same. rewrite P Q L R ?LoExpressionFacts.value_binary ?unary_ref ?T.value_ref ?T.value_literal.
 cbn [LoFirrtl.type_of_fexpr]. by rewrite Ti Vi.
Qed.
Lemma unary k op i:hit k (@Eprim_unop VarOrder.T op (@Eref VarOrder.T i)) -> same i -> same k.
Proof.
 move=> M [Ti Vi].
 have [P L]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes a _ _ (find_member _ M)) Logic.eq_refl.
 have [Q R]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes b _ _ (find_member _ M)) Logic.eq_refl.
 unfold same. rewrite P Q L R ?LoExpressionFacts.value_binary ?unary_ref ?T.value_ref ?T.value_literal.
 cbn [LoFirrtl.type_of_fexpr]. by rewrite Ti Vi.
Qed.
Lemma binary k op i j:hit k (@Eprim_binop VarOrder.T op (@Eref VarOrder.T i) (@Eref VarOrder.T j)) -> same i -> same j -> same k.
Proof.
 move=> M [Ti Vi] [Tj Vj].
 have [P L]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes a _ _ (find_member _ M)) Logic.eq_refl.
 have [Q R]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes b _ _ (find_member _ M)) Logic.eq_refl.
 unfold same. rewrite P Q L R ?LoExpressionFacts.value_binary ?unary_ref ?T.value_ref ?T.value_literal.
 cbn [LoFirrtl.type_of_fexpr]. by rewrite Ti Vi Tj Vj.
Qed.
Lemma literal k op n word i:hit k (@Eprim_binop VarOrder.T op (@Econst VarOrder.T (Fuint n) word) (@Eref VarOrder.T i)) -> same i -> same k.
Proof.
 move=> M [Ti Vi].
 have [P L]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes a _ _ (find_member _ M)) Logic.eq_refl.
 have [Q R]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes b _ _ (find_member _ M)) Logic.eq_refl.
 unfold same. rewrite P Q L R ?LoExpressionFacts.value_binary ?unary_ref ?T.value_ref ?T.value_literal.
 cbn [LoFirrtl.type_of_fexpr]. by rewrite Ti Vi.
Qed.
End Run.
End RFJointHitFlow.
