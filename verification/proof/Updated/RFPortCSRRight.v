From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutProof Require ValueFlowCertificates.
Module RFCSRRight.
Import CSRRead.
Module F := ValueFlowCertificates.ValueFlowCertificates.
Definition wires := [::(8417%num,64);(8421%num,1);(8423%num,1);(8425%num,64);(8429%num,1);(8488%num,64);(8498%num,5);(8502%num,1);(81076%num,64);
 (81079%num,64);(81082%num,64);(81085%num,64);(81088%num,64);(81091%num,64);(81094%num,64);(81097%num,64);(81100%num,64);(81103%num,64);
 (81106%num,64);(81109%num,64);(81112%num,64);(81115%num,64);(81118%num,64);(81121%num,64);(81124%num,64);(81127%num,64);(81130%num,64);
 (81133%num,64);(81136%num,64);(81139%num,64);(81142%num,64);(81145%num,64);(81148%num,64);(81151%num,64);(81154%num,64);(81157%num,64);
 (81160%num,64);(81163%num,64);(81166%num,64);(81169%num,64)].
Definition inputs := map (fun p=>(p.1,Fuint p.2)) wires.
Definition steps := [::lo_module_0_stmt_16478;lo_module_0_stmt_16479;lo_module_0_stmt_16480;lo_module_0_stmt_16470;lo_module_0_stmt_16481;lo_module_0_stmt_16492;lo_module_0_stmt_16493;lo_module_0_stmt_16608;lo_module_0_stmt_16609;
 lo_module_0_stmt_16610;lo_module_0_stmt_16611;lo_module_0_stmt_16612;lo_module_0_stmt_16613;lo_module_0_stmt_16614;lo_module_0_stmt_16615;lo_module_0_stmt_16616;lo_module_0_stmt_16617;lo_module_0_stmt_16618;
 lo_module_0_stmt_16619;lo_module_0_stmt_16620;lo_module_0_stmt_16621;lo_module_0_stmt_16622;lo_module_0_stmt_16623;lo_module_0_stmt_16624;lo_module_0_stmt_16625;lo_module_0_stmt_16626;lo_module_0_stmt_16627;
 lo_module_0_stmt_16628;lo_module_0_stmt_16629;lo_module_0_stmt_16630;lo_module_0_stmt_16631;lo_module_0_stmt_16632;lo_module_0_stmt_16633;lo_module_0_stmt_16634;lo_module_0_stmt_16635;lo_module_0_stmt_16636;
 lo_module_0_stmt_16637;lo_module_0_stmt_16638;lo_module_0_stmt_16639;lo_module_0_stmt_16640;lo_module_0_stmt_16641;lo_module_0_stmt_16602;lo_module_0_stmt_16603;lo_module_0_stmt_16604;lo_module_0_stmt_16605;
 lo_module_0_stmt_16606;lo_module_0_stmt_16486;lo_module_0_stmt_16487;lo_module_0_stmt_16488;lo_module_0_stmt_16489;lo_module_0_stmt_16497;lo_module_0_stmt_16498;lo_module_0_stmt_16499;lo_module_0_stmt_16600;
 lo_module_0_stmt_16601;lo_module_0_stmt_16599].
Definition result := propagate_node_types steps (frontier_type_table inputs).
Definition wide := [::8417%num;8425%num;8488%num;81293%num].
Definition single := [::8429%num;8502%num;81209%num;81249%num;81294%num;81295%num;81296%num;81331%num;81332%num;
 81333%num;81334%num;81335%num;81336%num;81402%num;81403%num;81406%num;81411%num;81413%num;
 81414%num;81415%num;81419%num;81420%num;81421%num].
Definition source := [::(8502%num,(Fuint 1,[::true]));(8498%num,(Fuint 5,zeros 5))].
Definition ctrl := [::lo_module_0_stmt_16599;lo_module_0_stmt_16602;lo_module_0_stmt_16478;lo_module_0_stmt_16486].
Definition comp_ok x b := F.check_value_target x [::b] (F.run_value_flow source ctrl).
Lemma source_ok : all (fun p=>check_wire S.table S.base p.1 p.2) wires.
Proof. vm_compute. reflexivity. Qed.
Lemma steps_ok : all (check_node dictionary) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma widths : check_type_targets wide (Fuint 64) result &&
 (check_type_targets single (Fuint 1) result && check_type_targets [::8498%num] (Fuint 5) result).
Proof. vm_compute. reflexivity. Qed.
Lemma controls : all (check_node dictionary) ctrl &&
 (comp_ok 81296%num true && (comp_ok 81335%num false && (comp_ok 81421%num false && comp_ok 81415%num false))).
Proof. vm_compute. reflexivity. Qed.
Lemma route : chain S.table S.base regs 64 8925%num 81207%num [::16881].
Proof. vm_compute. reflexivity. Qed.
Lemma n81419 : hit 81419%num (bin Band (ref 81421%num) (ref 81420%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81406 : hit 81406%num (bin Band (ref 81419%num) (ref 81249%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81209 : hit 81209%num (bin Band (ref 81406%num) (ref 81411%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81413 : hit 81413%num (bin Band (ref 81415%num) (ref 81414%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81403 : hit 81403%num (bin Band (ref 81413%num) (ref 8429%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81333 : hit 81333%num (bin Band (ref 81403%num) (ref 81402%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81295 : hit 81295%num (bin Band (ref 81333%num) (ref 81336%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81332 : hit 81332%num (bin Band (ref 81335%num) (ref 81334%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81294 : hit 81294%num (bin Band (ref 81332%num) (ref 81331%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81292 : hit 81292%num (gate (ref 81296%num) (body (Wire 8488%num)) (mux_rhs None)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81291 : hit 81291%num (gate (ref 81209%num) (body (Wire 8417%num)) (mux_rhs None)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81289 : hit 81289%num (gate (ref 81295%num) (body (Wire 8425%num)) (mux_rhs None)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81287 : hit 81287%num (gate (ref 81294%num) (body (Wire 81293%num)) (mux_rhs None)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81290 : hit 81290%num (bin Bor (ref 81292%num) (ref 81291%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81288 : hit 81288%num (bin Bor (ref 81290%num) (ref 81289%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81213 : hit 81213%num (bin Bor (ref 81288%num) (ref 81287%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81207 : hit 81207%num (ref 81213%num).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs steps wires.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma types xs n : check_type_targets xs (Fuint n) result ->
 forall x, x \in xs -> TE.vtyp x te=Fuint n.
Proof.
 move=> Ok x Elem. apply (checked_type_targets_sound inputs steps xs (Fuint n) te).
 - apply List.Forall_forall. move=> field I.
   apply List.in_map_iff in I as [p [<- M]].
   exact (wire snap _ _ (N.all_list_member _ _ _ _ source_ok M)).
 - apply (formal_node_equations_give_type_equations choices phase [::] te s steps).
   exact (equations snap _ steps_ok).
 - unfold result in Ok. exact Ok.
 - exact (N.mem_to_list_in _ _ Elem).
Qed.
Lemma dead (b:bits) : C.fit (Fuint 1) (andB [::false] b)=[::false].
Proof. rewrite T.fit_uint_low. case:b=>[|y ys]; first reflexivity. by rewrite andB_cons low1_cons. Qed.
Lemma zero_gate x a b : hit x (bin Band (ref a) (ref b)) ->
 a \in single -> b \in single -> Store.acc a s=[::false] -> Store.acc x s=[::false].
Proof.
 move=> H IA IB Zero. have [_ /andP [One _]]:=andP widths.
 have [_ V]:=read snap _ _ H Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [ref E.type_of_fexpr] in V.
 rewrite (types _ _ One _ IA) (types _ _ One _ IB) Zero in V.
 rewrite V. cbn [E.ebinop_op]. rewrite maxnn subnn !zext0.
 exact (dead (Store.acc b s)).
Qed.
Lemma joined x a b : hit x (bin Bor (ref a) (ref b)) ->
 shape te a -> shape te b -> Store.acc b s=zeros64 -> size (Store.acc a s) = 64 ->
 shape te x /\ Store.acc x s=Store.acc a s.
Proof.
 move=> H A B Z Sz. have [W V]:=binary64 snap Bor _ _ _ (or_intror Logic.eq_refl) H A B.
 split; first exact W. rewrite V Z. cbn [E.ebinop_op]. rewrite maxnn subnn !zext0.
 have Eq:orB (Store.acc a s) zeros64=Store.acc a s by rewrite /zeros64 -Sz orB0.
 by rewrite Eq -T.fit_uint_low (T.fit_at_width _ _ Sz).
Qed.
Theorem immediate : Store.acc 8502%num s=[::true] -> Store.acc 8498%num s=zeros 5 ->
 Store.acc 8925%num s=low 64 (Store.acc 8488%num s).
Proof.
 move=> Kind NoRead. have [Wide /andP [One Five]]:=andP widths.
 have [Ok /andP [I /andP [R0 /andP [EX WB]]]]:=andP controls.
 have Facts:F.frontier_facts te s source.
 { constructor; first exact (conj (types _ _ One 8502%num Logic.eq_refl) Kind).
   constructor; first exact (conj (types _ _ Five 8498%num Logic.eq_refl) NoRead). constructor. }
 have Eq:=equations snap _ Ok.
 have control x b (H:comp_ok x b):Store.acc x s=[::b]:=
 F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq H.
 have S81296:=control _ _ I. have S81335:=control _ _ R0.
 have S81421:=control _ _ EX. have S81415:=control _ _ WB.
 have S81419:=zero_gate _ _ _ n81419 Logic.eq_refl Logic.eq_refl S81421.
 have S81406:=zero_gate _ _ _ n81406 Logic.eq_refl Logic.eq_refl S81419.
 have S81209:=zero_gate _ _ _ n81209 Logic.eq_refl Logic.eq_refl S81406.
 have S81413:=zero_gate _ _ _ n81413 Logic.eq_refl Logic.eq_refl S81415.
 have S81403:=zero_gate _ _ _ n81403 Logic.eq_refl Logic.eq_refl S81413.
 have S81333:=zero_gate _ _ _ n81333 Logic.eq_refl Logic.eq_refl S81403.
 have S81295:=zero_gate _ _ _ n81295 Logic.eq_refl Logic.eq_refl S81333.
 have S81332:=zero_gate _ _ _ n81332 Logic.eq_refl Logic.eq_refl S81335.
 have S81294:=zero_gate _ _ _ n81294 Logic.eq_refl Logic.eq_refl S81332.
 have [W81292 V81292]:=mux snap _ _ _ _ n81292 (types _ _ Wide 8488%num Logic.eq_refl) Logic.I.
 rewrite /enabled S81296 in V81292.
 change (Store.acc 81292%num s=low 64 (Store.acc 8488%num s)) in V81292.
 have [W81291 V81291]:=mux snap _ _ _ _ n81291 (types _ _ Wide 8417%num Logic.eq_refl) Logic.I.
 rewrite /enabled S81209 in V81291.
 change (Store.acc 81291%num s=zeros64) in V81291.
 have [W81289 V81289]:=mux snap _ _ _ _ n81289 (types _ _ Wide 8425%num Logic.eq_refl) Logic.I.
 rewrite /enabled S81295 in V81289.
 change (Store.acc 81289%num s=zeros64) in V81289.
 have [W81287 V81287]:=mux snap _ _ _ _ n81287 (types _ _ Wide 81293%num Logic.eq_refl) Logic.I.
 rewrite /enabled S81294 in V81287.
 change (Store.acc 81287%num s=zeros64) in V81287.
 have Size:size (Store.acc 81292%num s) = 64 by rewrite V81292 size_low.
 have [W0 V0]:=joined _ _ _ n81290 W81292 W81291 V81291 Size.
 have [W1 V1]:=joined _ _ _ n81288 W0 W81289 V81289 ltac:(by rewrite V0).
 have [W2 V2]:=joined _ _ _ n81213 W1 W81287 V81287 ltac:(by rewrite V1 V0).
 have [_ D]:=read snap _ _ n81207 Logic.eq_refl.
 have W:E.type_of_fexpr (ref 81213%num) te=Fuint 64:=W2.
 rewrite W T.value_ref V2 V1 V0 V81292 in D.
 by rewrite (path_value snap _ _ _ _ route) D -!T.fit_uint_low !T.fit_idempotent.
Qed.
End Runtime.
Print Assumptions immediate.
End RFCSRRight.
