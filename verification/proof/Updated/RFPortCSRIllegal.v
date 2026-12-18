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
From NutUpdated Require Import RFPortCSRBank RFPortCSRDUT RFPortCSRBinding RFPortCSRColumns RFPortCSRHas RFPortCSRScope.
From NutUpdated Require Import CSRPortIssueEnable CSRPortDecode.
From NutProof Require ValueFlowCertificates.
Module RFCSRIllegal.
Import CSRRead CSRColumns RFCSRScope CSRPortDecode.CSRPortDecode.
Module F := ValueFlowCertificates.ValueFlowCertificates.
(* These are local decode facts. They do not establish reachability, privilege
   checks on the reference side, or the eventual trap priority. *)
Definition functions := map (from_nat 7) [::1;2;3;5;6;7].
Definition not_satp a := run_binop (Bcomp Bneq) 12 9 a (literal 9 (from_nat 9 384)).
Definition nonzero a := run_binop (Bcomp Bneq) 7 1 a (literal 1 [::false]).
Lemma tables : all (fun a=>not_satp a == [::true]) only_front &&
 all (fun a=>nonzero a == [::true]) functions.
Proof. vm_compute. reflexivity. Qed.
Definition seed (b c:bool) :=
 [:: (79247%num,(Fuint 1,[::true]));(79248%num,(Fuint 1,[::true]));
     (76029%num,(Fuint 1,[::true]));(79246%num,(Fuint 1,[::b]));
     (75980%num,(Fuint 1,[::false]));(78519%num,(Fuint 1,[::c]));
     (78520%num,(Fuint 1,[::true]))].
Definition cone := [::lo_module_0_stmt_19957;lo_module_0_stmt_19959;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19962;lo_module_0_stmt_20750;lo_module_0_stmt_20751;lo_module_0_stmt_20752;lo_module_0_stmt_20753;
 lo_module_0_stmt_20758].
Lemma cone_ok : all (check_node dictionary) cone.
Proof. vm_compute. reflexivity. Qed.
Lemma target b c : F.check_value_target 78424%num [::true] (F.run_value_flow (seed b c) cone).
Proof. case:b;case:c;vm_compute;reflexivity. Qed.
Lemma bit1 v : size (v:bits) = 1 -> exists b:bool,v=[::b].
Proof. case:v=>[|x [|y ys]] //; by exists x. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem front_allowed : Store.acc 82315%num s \in only_front -> Store.acc 82296%num s=[::true].
Proof. rewrite /only_front mem_filter. move/andP=> [_ H0]. by rewrite (frontend snap) H0. Qed.
Theorem recognized k : Store.acc 19671%num s \in only_front ->
 enabled s (CSRHas.X.implemented (CSRHas.X.row k))=true.
Proof.
 rewrite /only_front mem_filter. move/andP=> [_ H0].
 rewrite (CSRHas.present snap) /CSRHas.implemented. by rewrite -(proj1 same).
Qed.
Lemma mask_typed : TE.vtyp 78520%num te=Fuint 1.
Proof.
 have [/andP [_ Dut] /andP [_ Link]]:=andP locations.
 have [W0 _]:=andP CSRBinding.address_ty. have [H0 _]:=andP CSRBinding.address_node.
 have [Ty _]:=truth snap _ _ _ (W.width snap _ _ W0) (CSRBinding.sizes snap _ _ _ H0 W0) Dut.
 change (TE.vtyp 78521%num te=Fuint 1) in Ty.
 have [WT _]:=read snap _ _ Link Logic.eq_refl.
 change (TE.vtyp 78520%num te=TE.vtyp 78521%num te) in WT. rewrite Ty in WT.
 exact WT.
Qed.
Lemma comparisons :
 Store.acc 79247%num s=not_satp (Store.acc 78886%num s) /\
 Store.acc 79248%num s=nonzero (Store.acc 76025%num s).
Proof.
 have T76025:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 76025%num 7 Logic.eq_refl.
 have T78886:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 78886%num 12 Logic.eq_refl.
 have E79247:=S.nodes snap _ _ (CSRPortIssueEnable.CSRPortIssueEnable.member lo_module_0_stmt_19958 ltac:(do 23 right;by left)).
 have E79248:=S.nodes snap _ _ (CSRPortIssueEnable.CSRPortIssueEnable.member lo_module_0_stmt_19956 ltac:(do 24 right;by left)).
 have V47:=CSRPortIssueEnable.CSRPortIssueEnable.Decode.right _ _ _ _ _ _ _ _ _ _ E79247 T78886.
 have V48:=CSRPortIssueEnable.CSRPortIssueEnable.Decode.right _ _ _ _ _ _ _ _ _ _ E79248 T76025.
 exact (conj V47 V48).
Qed.
Lemma single :
 (exists b:bool, Store.acc 79246%num s=[::b]) /\ (exists c:bool, Store.acc 78519%num s=[::c]).
Proof.
 have T78519:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 78519%num 1 Logic.eq_refl.
 have T79246:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 79246%num 1 Logic.eq_refl.
 have E78519:=S.nodes snap _ _ (CSRPortIssueEnable.CSRPortIssueEnable.member lo_module_0_stmt_19975 ltac:(do 5 right;by left)).
 have E79246:=S.nodes snap _ _ (CSRPortIssueEnable.CSRPortIssueEnable.member lo_module_0_stmt_19955 ltac:(do 22 right;by left)).
 have [T46 [v46 [_ V46]]]:=E79246. have [T19 [v19 [_ V19]]]:=E78519.
 have [b Sat]:=bit1 (Store.acc 79246%num s) ltac:(by rewrite V46 -T46 T79246 T.fit_uint_low size_low).
 have [c Perm]:=bit1 (Store.acc 78519%num s) ltac:(by rewrite V19 -T19 T78519 T.fit_uint_low size_low).
 split; [by exists b|by exists c].
Qed.
Lemma fixed : Store.acc 75980%num s=[::false].
Proof.
 have T75980:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 75980%num 1 Logic.eq_refl.
 have [Flag _]:=andP CSRPortIssueEnable.CSRPortIssueEnable.flags.
 have [y [K V]]:=S.connections snap _ _ (connection_pending _ _ (CSRPortIssueEnable.CSRPortIssueEnable.member lo_module_0_stmt_23578 ltac:(do 39 right;by left)) Flag).
 change (Some [::false]=Some y) in K. rewrite -(Some_inj K) T75980 in V.
 exact V.
Qed.
Lemma all_true (g:bits->bits) (xs:seq bits) x :
 all (fun a=>g a == [::true]) xs -> x \in xs -> g x=[::true].
Proof. move=> A H. exact (eqP (allP A _ H)). Qed.
Lemma hits x : x \in only_front -> (x \notin mapped) = true.
Proof. rewrite /only_front mem_filter. move/andP=> [V _]. exact V. Qed.
Lemma gates : Store.acc 79247%num s=[::true] -> Store.acc 79248%num s=[::true] ->
 Store.acc 76029%num s=[::true] -> Store.acc 78520%num s=[::true] ->
 Store.acc 78424%num s=[::true].
Proof.
 move=> V47 V48 Live Mask.
 have T76029:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 76029%num 1 Logic.eq_refl.
 have T75980:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 75980%num 1 Logic.eq_refl.
 have T78519:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 78519%num 1 Logic.eq_refl.
 have T79246:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 79246%num 1 Logic.eq_refl.
 have T79247:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 79247%num 1 Logic.eq_refl.
 have T79248:=CSRPortIssueEnable.CSRPortIssueEnable.Width.widths snap 79248%num 1 Logic.eq_refl.
 have [[b Sat] [c Perm]]:=single.
 have WT:=mask_typed. have V:=fixed.
 have Facts:F.frontier_facts te s (seed b c).
 { constructor; first exact (conj T79247 V47).
   constructor; first exact (conj T79248 V48).
   constructor; first exact (conj T76029 Live).
   constructor; first exact (conj T79246 Sat).
   constructor; first exact (conj T75980 V).
   constructor; first exact (conj T78519 Perm).
   constructor; first exact (conj WT Mask).
   constructor. }
 exact (F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ cone_ok) (target b c)).
Qed.
Theorem exception : Store.acc 78886%num s \in only_front ->
 Store.acc 76025%num s \in functions -> Store.acc 76029%num s=[::true] ->
 Store.acc 78424%num s=[::true].
Proof.
 move=> Adr Fun Live.
 have [A B0]:=andP tables.
 have [V47 V48]:=comparisons.
 apply (gates (Logic.eq_trans V47 (all_true not_satp _ _ A Adr))
               (Logic.eq_trans V48 (all_true nonzero _ _ B0 Fun)) Live).
 exact (Logic.eq_trans (illegal snap) (f_equal (fun b:bool=>[::b]) (hits _ Adr))).
Qed.
End Runtime.
Print Assumptions front_allowed.
Print Assumptions recognized.
Print Assumptions exception.
End RFCSRIllegal.
