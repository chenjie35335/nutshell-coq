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
From NutFixed Require Import RFPortJointEntry RFPortJointClockEX RFPortJointTokenQuietTypes.
From NutFixed Require Import RFPortJointTokenMiss.
Module RFJointWalkPaths.
Import RFJointTokenMiss.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma p3622:chain S.table S.base regs 1 3622%num 3566%num [::99318].
Proof. vm_compute;reflexivity. Qed.
Lemma t3622:check_wire S.table S.base 3622%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma zero_right b: C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) b [::false])=[::false].
Proof. rewrite RFJointEntry.comm. exact (RFJointClockEX.off b). Qed.
Theorem clean: is_zero (Store.acc 5059%num s)=true ->
 Store.acc 4301%num s=Store.acc 5280%num s /\ Store.acc 4299%num s=Store.acc 5249%num s.
Proof.
 move=> Outside.
 have T5280:=RFJointTokenQuietTypes.typed snap 5280%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have [A5280 [word5280 [_ B5280]]]:=S.nodes snap _ _ (find_member _ m5280).
 have [l Z5280]:=RFJointClockPins.bit (Store.acc 5280%num s)
   ltac:(by rewrite B5280 -A5280 T5280 T.fit_uint_low size_low).
 have T5249:=RFJointTokenQuietTypes.typed snap 5249%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have [A5249 [word5249 [_ B5249]]]:=S.nodes snap _ _ (find_member _ m5249).
 have [r Z5249]:=RFJointClockPins.bit (Store.acc 5249%num s)
   ltac:(by rewrite B5249 -A5249 T5249 T.fit_uint_low size_low).
 have T5251:=RFJointTokenQuietTypes.typed snap 5251%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5250:Store.acc 5250%num s=[::r].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5250)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5251 T5249 Z5249 in H.
   by rewrite H Outside;destruct l,r. }
 have T5250:=RFJointTokenQuietTypes.typed snap 5250%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5248:Store.acc 5248%num s=[::r].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5248)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5249 T5250 Z5249 Z5250 in H.
   by rewrite H; destruct l,r; case: (is_zero (Store.acc 5042%num s)). }
 have T5248:=RFJointTokenQuietTypes.typed snap 5248%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5247:Store.acc 5247%num s=[::r].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5247)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5249 T5248 Z5249 Z5248 in H.
   by rewrite H; destruct l,r; case: (is_zero (Store.acc 5017%num s)). }
 have T5282:=RFJointTokenQuietTypes.typed snap 5282%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5281:Store.acc 5281%num s=[::l].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5281)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5282 T5280 Z5280 in H.
   by rewrite H Outside;destruct l,r. }
 have T5281:=RFJointTokenQuietTypes.typed snap 5281%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5279:Store.acc 5279%num s=[::l].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5279)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5280 T5281 Z5280 Z5281 in H.
   by rewrite H; destruct l,r; case: (is_zero (Store.acc 5042%num s)). }
 have T5279:=RFJointTokenQuietTypes.typed snap 5279%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5278:Store.acc 5278%num s=[::l].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5278)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5280 T5279 Z5280 Z5279 in H.
   by rewrite H; destruct l,r; case: (is_zero (Store.acc 5017%num s)). }
 have T5278:=RFJointTokenQuietTypes.typed snap 5278%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z4301:Store.acc 4301%num s=[::l].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4301)) Logic.eq_refl.
   rewrite !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5278 Z5278 in H.
   by rewrite H;destruct l,r. }
 have T5247:=RFJointTokenQuietTypes.typed snap 5247%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z4299:Store.acc 4299%num s=[::r].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4299)) Logic.eq_refl.
   rewrite !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5247 Z5247 in H.
   by rewrite H;destruct l,r. }
 by rewrite Z4301 Z4299 Z5280 Z5249.
Qed.
End Run.
Print Assumptions clean.
End RFJointWalkPaths.
