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
From NutFixed Require Import RFPortJointTokenInput RFPortJointClockEX RFPortJointHitRegisters TLBExecution PCPortRegisters.
Module RFJointHitPins.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish RFJointTokenInput RFJointHitRegisters ActualFlatEdgeView ActualRegisterLane.
Lemma m3741:check_node dictionary lo_module_0_stmt_99158.
Proof. vm_compute;reflexivity. Qed.
Lemma m3745:check_node dictionary lo_module_0_stmt_99157.
Proof. vm_compute;reflexivity. Qed.
Lemma m3726:check_node dictionary lo_module_0_stmt_99186.
Proof. vm_compute;reflexivity. Qed.
Lemma m66:check_node dictionary lo_module_0_stmt_101710.
Proof. vm_compute;reflexivity. Qed.
Lemma m3602:check_node dictionary lo_module_0_stmt_99170.
Proof. vm_compute;reflexivity. Qed.
Lemma m3563:check_node dictionary lo_module_0_stmt_99192.
Proof. vm_compute;reflexivity. Qed.
Lemma m3567:check_node dictionary lo_module_0_stmt_99162.
Proof. vm_compute;reflexivity. Qed.
Lemma m3569:check_node dictionary lo_module_0_stmt_99161.
Proof. vm_compute;reflexivity. Qed.
Lemma m3571:check_node dictionary lo_module_0_stmt_99160.
Proof. vm_compute;reflexivity. Qed.
Lemma m3573:check_node dictionary lo_module_0_stmt_99159.
Proof. vm_compute;reflexivity. Qed.
Lemma t3744:check_wire S.table S.base 3744%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3743:check_wire S.table S.base 3743%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3742:check_wire S.table S.base 3742%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3740:check_wire S.table S.base 3740%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t104:check_wire S.table S.base 104%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t67:check_wire S.table S.base 67%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t1755:check_wire S.table S.base 1755%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t3564:check_wire S.table S.base 3564%num 39.
Proof. vm_compute;reflexivity. Qed.
Lemma t3568:check_wire S.table S.base 3568%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3570:check_wire S.table S.base 3570%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3572:check_wire S.table S.base 3572%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma t3574:check_wire S.table S.base 3574%num 121.
Proof. vm_compute;reflexivity. Qed.
Lemma p3603:chain S.table S.base CheckerWiring.regs 64 3603%num 3602%num [::99335].
Proof. vm_compute;reflexivity. Qed.
Lemma p67:chain S.table S.base CheckerWiring.regs 64 67%num 66%num [::102846].
Proof. vm_compute;reflexivity. Qed.
Lemma p1755:chain S.table S.base CheckerWiring.regs 64 1755%num 76565%num [::93911;23211;22573].
Proof. vm_compute;reflexivity. Qed.
Lemma p3621:chain S.table S.base CheckerWiring.regs 39 3621%num 3564%num [::99319].
Proof. vm_compute;reflexivity. Qed.
Lemma p3611:chain S.table S.base CheckerWiring.regs 121 3611%num 3568%num [::99328].
Proof. vm_compute;reflexivity. Qed.
Lemma p3612:chain S.table S.base CheckerWiring.regs 121 3612%num 3570%num [::99327].
Proof. vm_compute;reflexivity. Qed.
Lemma p3613:chain S.table S.base CheckerWiring.regs 121 3613%num 3572%num [::99326].
Proof. vm_compute;reflexivity. Qed.
Lemma p3614:chain S.table S.base CheckerWiring.regs 121 3614%num 3574%num [::99325].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma satp: Store.acc 3603%num s=C.fit (Fuint 64) (Store.acc 76565%num s).
Proof.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m66)) Logic.eq_refl.
 have [_ Q]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3602)) Logic.eq_refl.
 rewrite T.value_ref in P. rewrite T.value_ref in Q. cbn [LoFirrtl.type_of_fexpr] in P,Q.
 rewrite (wire snap _ _ t67) in Q. rewrite (wire snap _ _ t1755) in P.
 rewrite (path_value snap _ _ _ _ p3603) Q.
 by rewrite (path_value snap _ _ _ _ p67) P (path_value snap _ _ _ _ p1755) !CheckerWiring.fitted_twice.
Qed.
Lemma locked: Store.acc 80196%num s=[::false] ->
 Store.acc 3726%num s=[::false] /\ Store.acc 3741%num s=[::false].
Proof.
 move=> Cold.
 have [T3726 V3726]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3726)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V3726. cbn [LoFirrtl.type_of_fexpr] in T3726,V3726.
 rewrite (wire snap _ _ t106) (wire snap _ _ t3713) in T3726. rewrite (wire snap _ _ t106) (wire snap _ _ t3713) in V3726.
 rewrite (path_value snap _ _ _ _ p106) Cold single RFJointClockEX.off in V3726.
 have [T3745 V3745]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3745)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V3745. cbn [LoFirrtl.type_of_fexpr] in T3745,V3745.
 rewrite (wire snap _ _ t106) (wire snap _ _ t3713) in T3745. rewrite (wire snap _ _ t106) (wire snap _ _ t3713) in V3745.
 rewrite (path_value snap _ _ _ _ p106) Cold single RFJointClockEX.off in V3745.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3741)) Logic.eq_refl.
 rewrite T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 by rewrite P T3745 V3745 V3726.
Qed.
End Run.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(PCPortRegisters.PCPortRegisters.snap v).
Lemma kept3621:Store.acc 3726%num x=[::false] -> Store.acc 3621%num y=Store.acc 3621%num x.
Proof.
 move=> Cold.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3563)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Address _ (view_root v).
 rewrite (next v Address) /body /width T.value_ref /reg in Q.
 unfold lane_store in Cold,Q |- *.
 rewrite (wire snap _ _ t104) (wire snap _ _ t3564) Cold in P.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p3621) (path_value snap _ _ _ _ p3621) Q P.
 change (C.fit (Fuint 39) (C.fit (Fuint 39) (C.fit (Fuint 39) (zext 0 (Store.acc 3564%num (C.current_values (view_state v))))))=C.fit (Fuint 39) (Store.acc 3564%num x)).
 by rewrite zext0 !CheckerWiring.fitted_twice.
Qed.
Lemma kept3611:Store.acc 3741%num x=[::false] -> Store.acc 3611%num y=Store.acc 3611%num x.
Proof.
 move=> Cold.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3567)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Entry0 _ (view_root v).
 rewrite (next v Entry0) /body /width T.value_ref /reg in Q.
 unfold lane_store in Cold,Q |- *.
 rewrite (wire snap _ _ t3740) (wire snap _ _ t3568) Cold in P.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p3611) (path_value snap _ _ _ _ p3611) Q P.
 change (C.fit (Fuint 121) (C.fit (Fuint 121) (C.fit (Fuint 121) (zext 0 (Store.acc 3568%num (C.current_values (view_state v))))))=C.fit (Fuint 121) (Store.acc 3568%num x)).
 by rewrite zext0 !CheckerWiring.fitted_twice.
Qed.
Lemma kept3612:Store.acc 3741%num x=[::false] -> Store.acc 3612%num y=Store.acc 3612%num x.
Proof.
 move=> Cold.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3569)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Entry1 _ (view_root v).
 rewrite (next v Entry1) /body /width T.value_ref /reg in Q.
 unfold lane_store in Cold,Q |- *.
 rewrite (wire snap _ _ t3742) (wire snap _ _ t3570) Cold in P.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p3612) (path_value snap _ _ _ _ p3612) Q P.
 change (C.fit (Fuint 121) (C.fit (Fuint 121) (C.fit (Fuint 121) (zext 0 (Store.acc 3570%num (C.current_values (view_state v))))))=C.fit (Fuint 121) (Store.acc 3570%num x)).
 by rewrite zext0 !CheckerWiring.fitted_twice.
Qed.
Lemma kept3613:Store.acc 3741%num x=[::false] -> Store.acc 3613%num y=Store.acc 3613%num x.
Proof.
 move=> Cold.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3571)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Entry2 _ (view_root v).
 rewrite (next v Entry2) /body /width T.value_ref /reg in Q.
 unfold lane_store in Cold,Q |- *.
 rewrite (wire snap _ _ t3743) (wire snap _ _ t3572) Cold in P.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p3613) (path_value snap _ _ _ _ p3613) Q P.
 change (C.fit (Fuint 121) (C.fit (Fuint 121) (C.fit (Fuint 121) (zext 0 (Store.acc 3572%num (C.current_values (view_state v))))))=C.fit (Fuint 121) (Store.acc 3572%num x)).
 by rewrite zext0 !CheckerWiring.fitted_twice.
Qed.
Lemma kept3614:Store.acc 3741%num x=[::false] -> Store.acc 3614%num y=Store.acc 3614%num x.
Proof.
 move=> Cold.
 have [_ P]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m3573)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in P. cbn [LoFirrtl.type_of_fexpr] in P.
 have Q:=carry w Entry3 _ (view_root v).
 rewrite (next v Entry3) /body /width T.value_ref /reg in Q.
 unfold lane_store in Cold,Q |- *.
 rewrite (wire snap _ _ t3744) (wire snap _ _ t3574) Cold in P.
 rewrite (path_value (PCPortRegisters.PCPortRegisters.snap w) _ _ _ _ p3614) (path_value snap _ _ _ _ p3614) Q P.
 change (C.fit (Fuint 121) (C.fit (Fuint 121) (C.fit (Fuint 121) (zext 0 (Store.acc 3574%num (C.current_values (view_state v))))))=C.fit (Fuint 121) (Store.acc 3574%num x)).
 by rewrite zext0 !CheckerWiring.fitted_twice.
Qed.
End Pair.
Print Assumptions kept3621.
End RFJointHitPins.
