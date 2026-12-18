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
From NutFixed Require Import RFPortJointWalkSelect.
Module RFJointWalkClean.
Import RFJointWalkSelect.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma p3622:chain S.table S.base regs 1 3622%num 3566%num [::99318].
Proof. vm_compute;reflexivity. Qed.
Lemma t3622:check_wire S.table S.base 3622%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma m4936:check_node dictionary lo_module_0_stmt_97397.
Proof. vm_compute;reflexivity. Qed.
Lemma m5356:check_node dictionary lo_module_0_stmt_97505.
Proof. vm_compute;reflexivity. Qed.
Lemma m5280:check_node dictionary lo_module_0_stmt_97508.
Proof. vm_compute;reflexivity. Qed.
Lemma m5264:check_node dictionary lo_module_0_stmt_97625.
Proof. vm_compute;reflexivity. Qed.
Lemma m5263:check_node dictionary lo_module_0_stmt_97617.
Proof. vm_compute;reflexivity. Qed.
Lemma m5262:check_node dictionary lo_module_0_stmt_97626.
Proof. vm_compute;reflexivity. Qed.
Lemma m5249:check_node dictionary lo_module_0_stmt_97627.
Proof. vm_compute;reflexivity. Qed.
Lemma m5250:check_node dictionary lo_module_0_stmt_97638.
Proof. vm_compute;reflexivity. Qed.
Lemma m5248:check_node dictionary lo_module_0_stmt_97639.
Proof. vm_compute;reflexivity. Qed.
Lemma m5247:check_node dictionary lo_module_0_stmt_97640.
Proof. vm_compute;reflexivity. Qed.
Lemma m5281:check_node dictionary lo_module_0_stmt_97608.
Proof. vm_compute;reflexivity. Qed.
Lemma m5279:check_node dictionary lo_module_0_stmt_97609.
Proof. vm_compute;reflexivity. Qed.
Lemma m5278:check_node dictionary lo_module_0_stmt_97610.
Proof. vm_compute;reflexivity. Qed.
Lemma m4301:check_node dictionary lo_module_0_stmt_97611.
Proof. vm_compute;reflexivity. Qed.
Lemma m4299:check_node dictionary lo_module_0_stmt_97641.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma zero_right b: C.fit (Fuint 1) (LoFirrtl.ebinop_op Band (Fuint 1) (Fuint 1) b [::false])=[::false].
Proof. rewrite RFJointEntry.comm. exact (RFJointClockEX.off b). Qed.
Theorem miss: Store.acc 4936%num s=[::false] ->
 success s ->
 Store.acc 4301%num s=[::false] /\ Store.acc 4299%num s=[::false].
Proof.
 move=> Z4936 [C0 [C1 [C2 [C3 C4]]]].
 have T5357:=RFJointTokenQuietTypes.typed snap 5357%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T4936:=RFJointTokenQuietTypes.typed snap 4936%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5356:Store.acc 5356%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5356)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5357 T4936 Z4936 in H.
   rewrite H. exact (zero_right _). }
 have T5356:=RFJointTokenQuietTypes.typed snap 5356%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5355:=RFJointTokenQuietTypes.typed snap 5355%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5280:Store.acc 5280%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5280)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5356 T5355 Z5356 in H.
   rewrite H. exact (RFJointClockEX.off _). }
 have T5265:=RFJointTokenQuietTypes.typed snap 5265%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5264:Store.acc 5264%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5264)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5265 T4936 Z4936 in H.
   rewrite H. exact (zero_right _). }
 have T5273:=RFJointTokenQuietTypes.typed snap 5273%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5263:Store.acc 5263%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5263)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5273 T4936 Z4936 in H.
   rewrite H. exact (zero_right _). }
 have T5264:=RFJointTokenQuietTypes.typed snap 5264%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5258:=RFJointTokenQuietTypes.typed snap 5258%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5262:Store.acc 5262%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5262)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5264 T5258 Z5264 in H.
   rewrite H. exact (RFJointClockEX.off _). }
 have T5263:=RFJointTokenQuietTypes.typed snap 5263%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5262:=RFJointTokenQuietTypes.typed snap 5262%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5249:Store.acc 5249%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5249)) Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5263 T5262 Z5263 Z5262 in H.
   by rewrite H. }
 have Z5256:Store.acc 5256%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5256)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5257 snap) (t5249 snap) C4 Z5249. }
 have Z5254:Store.acc 5254%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5254)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5256 snap) (t5249 snap) C3 Z5256. }
 have Z5253:Store.acc 5253%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5253)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5255 snap) (t5254 snap) C2 Z5254. }
 have Z5252:Store.acc 5252%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5252)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5249 snap) (t5253 snap) C1 Z5253. }
 have Z5251:Store.acc 5251%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5251)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5252 snap) (t5249 snap) C0 Z5252. }
 have T5251:=RFJointTokenQuietTypes.typed snap 5251%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5249:=RFJointTokenQuietTypes.typed snap 5249%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5250:Store.acc 5250%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5250)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5251 T5249 Z5249 in H.
   by rewrite H Z5251;case:(is_zero (Store.acc 5059%num s)). }
 have T5250:=RFJointTokenQuietTypes.typed snap 5250%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5248:Store.acc 5248%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5248)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5249 T5250 Z5249 Z5250 in H.
   by rewrite H; case: (is_zero (Store.acc 5042%num s)). }
 have T5248:=RFJointTokenQuietTypes.typed snap 5248%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5247:Store.acc 5247%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5247)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5249 T5248 Z5249 Z5248 in H.
   by rewrite H; case: (is_zero (Store.acc 5017%num s)). }
 have Z5287:Store.acc 5287%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5287)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5288 snap) (t5280 snap) C4 Z5280. }
 have Z5285:Store.acc 5285%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5285)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5287 snap) (t5280 snap) C3 Z5287. }
 have Z5284:Store.acc 5284%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5284)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5286 snap) (t5285 snap) C2 Z5285. }
 have Z5283:Store.acc 5283%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5283)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5280 snap) (t5284 snap) C1 Z5284. }
 have Z5282:Store.acc 5282%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5282)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   by rewrite H (t5283 snap) (t5280 snap) C0 Z5283. }
 have T5282:=RFJointTokenQuietTypes.typed snap 5282%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5280:=RFJointTokenQuietTypes.typed snap 5280%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5281:Store.acc 5281%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5281)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5282 T5280 Z5280 in H.
   by rewrite H Z5282;case:(is_zero (Store.acc 5059%num s)). }
 have T5281:=RFJointTokenQuietTypes.typed snap 5281%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5279:Store.acc 5279%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5279)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5280 T5281 Z5280 Z5281 in H.
   by rewrite H; case: (is_zero (Store.acc 5042%num s)). }
 have T5279:=RFJointTokenQuietTypes.typed snap 5279%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z5278:Store.acc 5278%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5278)) Logic.eq_refl.
   rewrite T.value_mux !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5280 T5279 Z5280 Z5279 in H.
   by rewrite H; case: (is_zero (Store.acc 5017%num s)). }
 have T5278:=RFJointTokenQuietTypes.typed snap 5278%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z4301:Store.acc 4301%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4301)) Logic.eq_refl.
   rewrite !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5278 Z5278 in H.
   by rewrite H. }
 have T5247:=RFJointTokenQuietTypes.typed snap 5247%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Z4299:Store.acc 4299%num s=[::false].
 { have [_ H]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4299)) Logic.eq_refl.
   rewrite !T.value_ref in H. cbn [LoFirrtl.type_of_fexpr] in H.
   rewrite T5247 Z5247 in H.
   by rewrite H. }
 exact (conj Z4301 Z4299).
Qed.
End Run.
Print Assumptions miss.
End RFJointWalkClean.
