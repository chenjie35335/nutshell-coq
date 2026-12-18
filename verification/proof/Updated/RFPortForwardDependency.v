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
From NutUpdated Require Import RFPortForwardTypes RFPortForwardBank RFPortForwardOperands.
Module RFForwardDependency.
Import CSRRead RFForwardOperands.
Definition dep (p e:bool):= if e then (if p then 81406%num else 81410%num) else (if p then 81403%num else 81408%num).
Definition pair (p e:bool):= if e then (if p then 81419%num else 81422%num) else (if p then 81413%num else 81416%num).
Definition nz (p e:bool):= if e then (if p then 81421%num else 81424%num) else (if p then 81415%num else 81418%num).
Definition same (p e:bool):= if e then (if p then 81420%num else 81423%num) else (if p then 81414%num else 81417%num).
Definition en (e:bool) := if e then 81249%num else 8429%num.
Definition dest (e:bool) := if e then 8419%num else 8427%num.
Definition permit (p e:bool):= if e then (if p then 81411%num else 81412%num) else (if p then 81402%num else 81407%num).
Definition flag (p e:bool):= if e then ex_flag p else wb_flag p.
Definition both a b := bin Band (ref a) (ref b).
Lemma n0 p e : hit (flag p e) (both (dep p e) (permit p e)).
Proof. destruct p,e;vm_compute;reflexivity. Qed.
Lemma n1 p e : hit (dep p e) (both (pair p e) (en e)).
Proof. destruct p,e;vm_compute;reflexivity. Qed.
Lemma n2 p e : hit (pair p e) (both (nz p e) (same p e)).
Proof. destruct p,e;vm_compute;reflexivity. Qed.
Lemma n3 p e : hit (nz p e) (bin (Bcomp Bneq) (ref (B.src p)) blank).
Proof. destruct p,e;vm_compute;reflexivity. Qed.
Lemma n4 p e : hit (same p e) (bin (Bcomp Beq) (ref (B.src p)) (ref (dest e))).
Proof. destruct p,e;vm_compute;reflexivity. Qed.
Lemma witnesses p e :
 check_type_targets [::pair p e;dep p e;nz p e;same p e;permit p e;en e] (Fuint 1) RFForwardTypes.result.
Proof. destruct p,e;vm_compute;reflexivity. Qed.
Lemma dest_ok e : check_wire S.table S.base (dest e) 5.
Proof. destruct e;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs RFForwardTypes.steps.
Definition live (a:bits):=~~is_zero a.
Lemma bit_imp (a b:bits): live (C.fit (Fuint 1) (andB a b))=true ->
 live a=true /\ live b=true.
Proof.
 rewrite T.fit_uint_low /andB /lift0. case:a=>[|[|] a];case:b=>[|[|] b]; rewrite liftE ?low1_cons; try discriminate; by split.
Qed.
Lemma compare_true (a b:bits): live (C.fit (Fuint 1) (E.binop_bcmp Beq a b))=true -> to_nat a=to_nat b.
Proof.
 cbn [E.binop_bcmp]. set x:=zext _ a. set y:=zext _ b.
 case V:(x==y);last discriminate.
 move/eqP:V=>V _. have H:=f_equal to_nat V. by rewrite /x /y !to_nat_zext in H.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma invert z a b : hit z (both a b) -> TE.vtyp a te=Fuint 1 -> TE.vtyp b te=Fuint 1 ->
 live (Store.acc z s)=true -> live (Store.acc a s)=true /\ live (Store.acc b s)=true.
Proof.
 move=> H A B0. have [_ V]:=read snap _ _ H Logic.eq_refl.
 unfold both,bin,ref in V. rewrite LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [E.type_of_fexpr] in V. rewrite A B0 in V. rewrite V.
 cbn [E.ebinop_op]. rewrite !zext0. exact (bit_imp _ _).
Qed.
Theorem selected p e :
 live (Store.acc (flag p e) s)=true ->
 let i:=to_nat (Store.acc (B.src p) s) in
 (i==0)=false /\ to_nat (Store.acc (dest e) s)= i /\ live (Store.acc (en e) s)=true.
Proof.
 move=> Act i.
 have Ty:=RFForwardTypes.types snap _ _ (witnesses p e).
 have [D _]:=invert _ _ _ (n0 p e) (Ty (dep p e) ltac:(by rewrite !in_cons eqxx orTb orbT)) (Ty (permit p e) ltac:(by rewrite !in_cons eqxx orTb !orbT)) Act.
 have [A En]:=invert _ _ _ (n1 p e) (Ty (pair p e) ltac:(by rewrite !in_cons eqxx orTb)) (Ty (en e) ltac:(by rewrite !in_cons eqxx orTb !orbT)) D.
 have [N M]:=invert _ _ _ (n2 p e) (Ty (nz p e) ltac:(by rewrite !in_cons eqxx orTb !orbT)) (Ty (same p e) ltac:(by rewrite !in_cons eqxx orTb !orbT)) A.
 have [_ U]:=read snap _ _ (n3 p e) Logic.eq_refl.
 have [_ V]:=read snap _ _ (n4 p e) Logic.eq_refl.
 unfold bin,ref,blank,num in U. unfold bin,ref in V.
 rewrite LoExpressionFacts.value_binary !T.value_ref T.value_literal in U.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [E.type_of_fexpr] in U,V. rewrite (B.src_t snap p) in U.
 rewrite (B.src_t snap p) (wire snap _ _ (dest_ok e)) in V.
 rewrite U in N. rewrite V in M. split.
 - case H:(i==0);last reflexivity.
   have X:=from_nat_to_nat (Store.acc (B.src p) s).
   rewrite (B.index_width snap p) in X. fold i in X.
   rewrite (eqP H) in X. rewrite -X in N. discriminate.
 - exact (conj (esym (compare_true _ _ M)) En).
Qed.
End Runtime.
Print Assumptions selected.
End RFForwardDependency.
