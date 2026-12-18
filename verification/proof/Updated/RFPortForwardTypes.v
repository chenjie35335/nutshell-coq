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
From NutProof Require Import ValueFlowTypedTargets.
From NutUpdated Require Import DUTAdd64Cone.
Module RFForwardTypes.
Import CSRRead.
Definition wires := [::(8417%num,64);(8421%num,1);(8423%num,1);(8425%num,64);(8429%num,1);(8488%num,64);(8498%num,5);(8499%num,5);(8502%num,1);
 (8503%num,1);(8541%num,39);(81076%num,64);(81079%num,64);(81082%num,64);(81085%num,64);(81088%num,64);(81091%num,64);(81094%num,64);
 (81097%num,64);(81100%num,64);(81103%num,64);(81106%num,64);(81109%num,64);(81112%num,64);(81115%num,64);(81118%num,64);(81121%num,64);
 (81124%num,64);(81127%num,64);(81130%num,64);(81133%num,64);(81136%num,64);(81139%num,64);(81142%num,64);(81145%num,64);(81148%num,64);
 (81151%num,64);(81154%num,64);(81157%num,64);(81160%num,64);(81163%num,64);(81166%num,64);(81169%num,64)].
Definition inputs := map (fun p=>(p.1,Fuint p.2)) wires.
Definition steps := [::lo_module_0_stmt_16474;lo_module_0_stmt_16475;lo_module_0_stmt_16476;lo_module_0_stmt_16470;lo_module_0_stmt_16477;lo_module_0_stmt_16490;lo_module_0_stmt_16491;lo_module_0_stmt_16482;lo_module_0_stmt_16483;
 lo_module_0_stmt_16484;lo_module_0_stmt_16485;lo_module_0_stmt_16494;lo_module_0_stmt_16495;lo_module_0_stmt_16496;lo_module_0_stmt_16478;lo_module_0_stmt_16479;lo_module_0_stmt_16480;lo_module_0_stmt_16481;
 lo_module_0_stmt_16492;lo_module_0_stmt_16493;lo_module_0_stmt_16486;lo_module_0_stmt_16487;lo_module_0_stmt_16488;lo_module_0_stmt_16489;lo_module_0_stmt_16497;lo_module_0_stmt_16498;lo_module_0_stmt_16499;
 lo_module_0_stmt_16548;lo_module_0_stmt_16549;lo_module_0_stmt_16558;lo_module_0_stmt_16559;lo_module_0_stmt_16560;lo_module_0_stmt_16561;lo_module_0_stmt_16562;lo_module_0_stmt_16563;lo_module_0_stmt_16564;
 lo_module_0_stmt_16565;lo_module_0_stmt_16566;lo_module_0_stmt_16567;lo_module_0_stmt_16568;lo_module_0_stmt_16569;lo_module_0_stmt_16570;lo_module_0_stmt_16571;lo_module_0_stmt_16572;lo_module_0_stmt_16573;
 lo_module_0_stmt_16574;lo_module_0_stmt_16575;lo_module_0_stmt_16576;lo_module_0_stmt_16577;lo_module_0_stmt_16578;lo_module_0_stmt_16579;lo_module_0_stmt_16580;lo_module_0_stmt_16581;lo_module_0_stmt_16582;
 lo_module_0_stmt_16583;lo_module_0_stmt_16584;lo_module_0_stmt_16585;lo_module_0_stmt_16586;lo_module_0_stmt_16587;lo_module_0_stmt_16588;lo_module_0_stmt_16589;lo_module_0_stmt_16590;lo_module_0_stmt_16591;
 lo_module_0_stmt_16608;lo_module_0_stmt_16609;lo_module_0_stmt_16610;lo_module_0_stmt_16611;lo_module_0_stmt_16612;lo_module_0_stmt_16613;lo_module_0_stmt_16614;lo_module_0_stmt_16615;lo_module_0_stmt_16616;
 lo_module_0_stmt_16617;lo_module_0_stmt_16618;lo_module_0_stmt_16619;lo_module_0_stmt_16620;lo_module_0_stmt_16621;lo_module_0_stmt_16622;lo_module_0_stmt_16623;lo_module_0_stmt_16624;lo_module_0_stmt_16625;
 lo_module_0_stmt_16626;lo_module_0_stmt_16627;lo_module_0_stmt_16628;lo_module_0_stmt_16629;lo_module_0_stmt_16630;lo_module_0_stmt_16631;lo_module_0_stmt_16632;lo_module_0_stmt_16633;lo_module_0_stmt_16634;
 lo_module_0_stmt_16635;lo_module_0_stmt_16636;lo_module_0_stmt_16637;lo_module_0_stmt_16638;lo_module_0_stmt_16639;lo_module_0_stmt_16640;lo_module_0_stmt_16641].
Definition result := propagate_node_types steps (frontier_type_table inputs).
Lemma source_ok : all (fun p=>check_wire S.table S.base p.1 p.2) wires.
Proof. vm_compute. reflexivity. Qed.
Lemma steps_ok : all (check_node dictionary) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma ok64 : check_type_targets [::8417%num;8425%num;8488%num;81293%num;81297%num;81299%num;81343%num;81346%num;81348%num;
 81350%num] (Fuint 64) result.
Proof. vm_compute. reflexivity. Qed.
Lemma ok1 : check_type_targets [::8502%num;8503%num;81209%num;81210%num;81333%num;81384%num] (Fuint 1) result.
Proof. vm_compute. reflexivity. Qed.
Lemma ok5 : check_type_targets [::8498%num;8499%num] (Fuint 5) result.
Proof. vm_compute. reflexivity. Qed.
Lemma n81210 : check_node dictionary lo_module_0_stmt_16491.
Proof. vm_compute. reflexivity. Qed.
Lemma n81384 : check_node dictionary lo_module_0_stmt_16496.
Proof. vm_compute. reflexivity. Qed.
Lemma n81209 : check_node dictionary lo_module_0_stmt_16493.
Proof. vm_compute. reflexivity. Qed.
Lemma n81333 : check_node dictionary lo_module_0_stmt_16499.
Proof. vm_compute. reflexivity. Qed.
Lemma bit1 v : size (v:bits) = 1 -> exists b:bool,v=[::b].
Proof. case:v=>[|x [|y ys]] //; by exists x. Qed.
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
Lemma t8417 : TE.vtyp 8417%num te=Fuint 64.
Proof. exact (types _ _ ok64 8417%num Logic.eq_refl). Qed.
Lemma t8425 : TE.vtyp 8425%num te=Fuint 64.
Proof. exact (types _ _ ok64 8425%num Logic.eq_refl). Qed.
Lemma t8488 : TE.vtyp 8488%num te=Fuint 64.
Proof. exact (types _ _ ok64 8488%num Logic.eq_refl). Qed.
Lemma t8498 : TE.vtyp 8498%num te=Fuint 5.
Proof. exact (types _ _ ok5 8498%num Logic.eq_refl). Qed.
Lemma t8499 : TE.vtyp 8499%num te=Fuint 5.
Proof. exact (types _ _ ok5 8499%num Logic.eq_refl). Qed.
Lemma t8502 : TE.vtyp 8502%num te=Fuint 1.
Proof. exact (types _ _ ok1 8502%num Logic.eq_refl). Qed.
Lemma t8503 : TE.vtyp 8503%num te=Fuint 1.
Proof. exact (types _ _ ok1 8503%num Logic.eq_refl). Qed.
Lemma t81209 : TE.vtyp 81209%num te=Fuint 1.
Proof. exact (types _ _ ok1 81209%num Logic.eq_refl). Qed.
Lemma t81210 : TE.vtyp 81210%num te=Fuint 1.
Proof. exact (types _ _ ok1 81210%num Logic.eq_refl). Qed.
Lemma t81293 : TE.vtyp 81293%num te=Fuint 64.
Proof. exact (types _ _ ok64 81293%num Logic.eq_refl). Qed.
Lemma t81297 : TE.vtyp 81297%num te=Fuint 64.
Proof. exact (types _ _ ok64 81297%num Logic.eq_refl). Qed.
Lemma t81299 : TE.vtyp 81299%num te=Fuint 64.
Proof. exact (types _ _ ok64 81299%num Logic.eq_refl). Qed.
Lemma t81333 : TE.vtyp 81333%num te=Fuint 1.
Proof. exact (types _ _ ok1 81333%num Logic.eq_refl). Qed.
Lemma t81343 : TE.vtyp 81343%num te=Fuint 64.
Proof. exact (types _ _ ok64 81343%num Logic.eq_refl). Qed.
Lemma t81346 : TE.vtyp 81346%num te=Fuint 64.
Proof. exact (types _ _ ok64 81346%num Logic.eq_refl). Qed.
Lemma t81348 : TE.vtyp 81348%num te=Fuint 64.
Proof. exact (types _ _ ok64 81348%num Logic.eq_refl). Qed.
Lemma t81350 : TE.vtyp 81350%num te=Fuint 64.
Proof. exact (types _ _ ok64 81350%num Logic.eq_refl). Qed.
Lemma t81384 : TE.vtyp 81384%num te=Fuint 1.
Proof. exact (types _ _ ok1 81384%num Logic.eq_refl). Qed.
Lemma bit81210 : exists b:bool, Store.acc 81210%num s=[::b].
Proof.
 have [Ty [word [_ Eq]]]:=S.nodes snap 81210%num (bin Band (ref 81410%num) (ref 81412%num)) (find_member _ n81210).
 apply bit1. by rewrite Eq -Ty t81210 T.fit_uint_low size_low.
Qed.
Lemma bit81384 : exists b:bool, Store.acc 81384%num s=[::b].
Proof.
 have [Ty [word [_ Eq]]]:=S.nodes snap 81384%num (bin Band (ref 81408%num) (ref 81407%num)) (find_member _ n81384).
 apply bit1. by rewrite Eq -Ty t81384 T.fit_uint_low size_low.
Qed.
Lemma bit81209 : exists b:bool, Store.acc 81209%num s=[::b].
Proof.
 have [Ty [word [_ Eq]]]:=S.nodes snap 81209%num (bin Band (ref 81406%num) (ref 81411%num)) (find_member _ n81209).
 apply bit1. by rewrite Eq -Ty t81209 T.fit_uint_low size_low.
Qed.
Lemma bit81333 : exists b:bool, Store.acc 81333%num s=[::b].
Proof.
 have [Ty [word [_ Eq]]]:=S.nodes snap 81333%num (bin Band (ref 81403%num) (ref 81402%num)) (find_member _ n81333).
 apply bit1. by rewrite Eq -Ty t81333 T.fit_uint_low size_low.
Qed.
End Runtime.
Print Assumptions bit81210.
End RFForwardTypes.
