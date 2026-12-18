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
From NutFixed Require Import RFPortJointEntry.
From NutFixed Require Import RFPortJointClockPins CSRPortLaunch.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortJointFaultFire CSRPortIFUFaultExecute CSRPortIFUCacheStateBits.
From NutFixed Require Import CSRPortIFUFU.
Module CSRPortIFUResolvedFU.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes RFJointNoAGates ActualFlatEdgeView ActualRegisterLane.
Lemma p76463:chain S.table S.base regs 1 76463%num 75915%num [::22994;23630].
Proof. vm_compute;reflexivity. Qed.
Lemma p76119:chain S.table S.base regs 1 76119%num 76118%num [::23466].
Proof. vm_compute;reflexivity. Qed.
Lemma m75915:check_node dictionary lo_module_0_stmt_23127.
Proof. vm_compute;reflexivity. Qed.
Lemma m76118:check_node dictionary lo_module_0_stmt_23125.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Lemma single (b:bool): C.fit (Fuint 1) [::b]=[::b]. Proof. by destruct b. Qed.
Section Run.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation s:=(C.current_values (view_state v)).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Theorem dispatch a b c valid killed:
 Store.acc 8367%num s=[::a;b;c] ->Store.acc 8409%num s=[::valid] ->Store.acc 8351%num s=[::killed] ->
 Store.acc 76463%num s=[::~~a && ~~b && c && valid && ~~killed] /\
 Store.acc 76119%num s=[::~~a && ~~b && ~~c && valid && ~~killed].
Proof.
 move=> U B K.
 have Facts:V.frontier_facts te s (CSRPortIFUFU.CSRPortIFUFU.frontier a b c valid killed).
 { constructor; first exact (conj (wire snap _ _ t8367) U).
   constructor; first exact (conj (wire snap _ _ t8409) B).
   constructor; first exact (conj (wire snap _ _ t8351) K). constructor. }
 have [TM M]:=CSRPortIFUFU.CSRPortIFUFU.control_value v a b c valid killed 76402%num (Fuint 1) _ Facts (or_intror (or_introl Logic.eq_refl)).
 have [TA A]:=CSRPortIFUFU.CSRPortIFUFU.control_value v a b c valid killed 76404%num (Fuint 1) _ Facts (or_introl Logic.eq_refl).
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m75915)) Logic.eq_refl.
 have [_ F]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76118)) Logic.eq_refl.
 rewrite value_ref in E. rewrite value_ref in F.
 cbn [L.type_of_fexpr] in E,F.
 rewrite TM M single in E. rewrite TA A single in F.
 rewrite (path_value snap _ _ _ _ p76463) (path_value snap _ _ _ _ p76119) E F.
 split;apply single.
Qed.
End Run.
Print Assumptions dispatch.
End CSRPortIFUResolvedFU.
