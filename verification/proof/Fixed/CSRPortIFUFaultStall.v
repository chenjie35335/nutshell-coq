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
Module CSRPortIFUFaultStall.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointFaultFire ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation s:=(C.current_values (view_state v)).
Local Notation te:=(view_types v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Lemma routed : Store.acc 76400%num s=[::true] -> is_zero (Store.acc 8856%num s)=false.
Proof.
 move=> L.
 have [_ E]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointEntry.m93487)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in E. cbn [LoFirrtl.type_of_fexpr] in E.
 rewrite (wire snap _ _ RFJointEntry.t8352) (wire snap _ _ t8918) in E.
 have [word [Ev Out]]:=S.connections snap _ _ (connection_pending _ _
   (CSRPortLaunch.CSRPortLaunch.member lo_module_0_stmt_93037 ltac:(do 4 right;by left)) CSRPortLaunch.CSRPortLaunch.clean).
 change (Some [::true] = Some word) in Ev. injection Ev as W.
 have Hi:Store.acc 8352%num s = [::true] by rewrite Out -W (wire snap _ _ RFJointEntry.t8352).
 by rewrite E (path_value snap _ _ _ _ p8918) L Hi.
Qed.
Theorem stall : is_zero (Store.acc 8409%num s)=false ->
 is_zero (Store.acc 8856%num s)=true ->
 (Store.acc 8367%num s=from_nat 3 2 /\ is_zero (Store.acc 76438%num s)=true) \/
 (Store.acc 8367%num s=from_nat 3 1 /\ is_zero (Store.acc 76439%num s)=true).
Proof.
 move=> Valid Stop.
 have [b0 B]:=RFJointClockPins.bit _ (w8409 snap). rewrite B in Valid. destruct b0;last discriminate.
 have [a [b [c U]]]:=CSRPortIFUCacheStateBits.CSRPortIFUCacheStateBits.fit_three (Store.acc 7596%num s).
 have Unit:Store.acc 8367%num s=[::a;b;c] by rewrite (path_value snap _ _ _ _ p8367) U.
 have A:size (Store.acc 76438%num s) = 1 by rewrite (path_value snap _ _ _ _ p76438) T.fit_uint_low size_low.
 have D:size (Store.acc 76439%num s) = 1 by rewrite (path_value snap _ _ _ _ p76439) T.fit_uint_low size_low.
 have [y Y]:=RFJointClockPins.bit _ A. have [l L]:=RFJointClockPins.bit _ D.
 have Facts:V.frontier_facts te s (CSRPortIFUFaultExecute.CSRPortIFUFaultExecute.frontier a b c true l y).
 { constructor; first exact (conj (wire snap _ _ t8367) Unit).
   constructor; first exact (conj (wire snap _ _ t8409) B).
   constructor; first exact (conj (wire snap _ _ t76438) Y).
   constructor; first exact (conj (wire snap _ _ t76439) L). constructor. }
 have [_ Out]:=CSRPortIFUFaultExecute.CSRPortIFUFaultExecute.control_value v a b c true l y 76400%num (Fuint 1) _ Facts (or_introl Logic.eq_refl).
 rewrite Unit Y L.
 destruct c,a,b;try (exfalso; by rewrite (routed Out) in Stop).
 - destruct l;first (exfalso;by rewrite (routed Out) in Stop). right;split;reflexivity.
 - destruct y;first (exfalso;by rewrite (routed Out) in Stop). left;split;reflexivity.
Qed.
End Run.
Print Assumptions stall.
End CSRPortIFUFaultStall.
