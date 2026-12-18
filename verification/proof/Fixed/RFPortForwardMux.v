From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
From NutFixed Require Import ForwardNodes.
Import ForwardNodes.ForwardNodes.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require Import RFPortForwardSelect RFPortForwardTypes.
Module RFForwardMux.
Import CSRRead RFForwardSelectors.
Module W:=RFForwardTypes.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Lemma n81342 : hit 81354%num (gate (ref 81359%num) (ref 81358%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81341 : hit 81353%num (gate (ref 81222%num) (ref 8417%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81339 : hit 81351%num (gate (ref 81357%num) (ref 8425%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81337 : hit 81349%num (gate (ref 81356%num) (ref 81355%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81292 : hit 81304%num (gate (ref 81308%num) (ref 8488%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81291 : hit 81303%num (gate (ref 81221%num) (ref 8417%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81289 : hit 81301%num (gate (ref 81307%num) (ref 8425%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81287 : hit 81299%num (gate (ref 81306%num) (ref 81305%num) blank).
Proof. vm_compute. reflexivity. Qed.
Lemma n81340 : hit 81352%num (bin Bor (ref 81354%num) (ref 81353%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81338 : hit 81350%num (bin Bor (ref 81352%num) (ref 81351%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81214 : hit 81226%num (bin Bor (ref 81350%num) (ref 81349%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81290 : hit 81302%num (bin Bor (ref 81304%num) (ref 81303%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81288 : hit 81300%num (bin Bor (ref 81302%num) (ref 81301%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81213 : hit 81225%num (bin Bor (ref 81300%num) (ref 81299%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma n81208 : hit 81220%num (ref 81226%num).
Proof. vm_compute. reflexivity. Qed.
Lemma n81207 : hit 81219%num (ref 81225%num).
Proof. vm_compute. reflexivity. Qed.
Lemma lhs : chain S.table S.base regs 64 8926%num 81220%num [::16886].
Proof. vm_compute. reflexivity. Qed.
Lemma rhs : chain S.table S.base regs 64 8925%num 81219%num [::16887].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma mask x c k b : hit x (gate (ref c) (ref k) blank) ->
 shape te k -> Store.acc c s=[::b] ->
 shape te x /\ Store.acc x s=operand_mask64 b (Store.acc k s).
Proof.
 move=> H A E0. have [Ty M]:=mux snap _ _ (Wire k) None H A Logic.I.
 split;first exact Ty. rewrite M /enabled E0. by destruct b.
Qed.
Lemma pair x a b : hit x (bin Bor (ref a) (ref b)) ->
 shape te a -> shape te b ->
 shape te x /\ Store.acc x s=C.fit (Fuint 64) (orB (Store.acc a s) (Store.acc b s)).
Proof.
 move=> H A B. have [Ty V0]:=binary64 snap Bor _ _ _ (or_intror Logic.eq_refl) H A B.
 split;first exact Ty. rewrite V0. cbn [E.ebinop_op]. by rewrite maxnn subnn !zext0 T.fit_uint_low.
Qed.
Theorem left_source : Store.acc 8503%num s=[::false] ->
 exists ex wb, Store.acc 81222%num s=[::ex] /\ Store.acc 81396%num s=[::wb] /\
 Store.acc 8926%num s=low 64 (if ex then Store.acc 8417%num s else
 if wb then Store.acc 8425%num s else Store.acc 81355%num s).
Proof.
 move=> Kind. have [ex Ex]:=W.bit81210 snap. have [wb Wb]:=W.bit81384 snap.
 exists ex,wb. split;first exact Ex. split;first exact Wb.
 have Facts:V.frontier_facts te s (left_frontier false ex wb).
 { constructor;first exact (conj (W.t8503 snap) Kind).
   constructor;first exact (conj (W.t81210 snap) Ex).
   constructor;first exact (conj (W.t81384 snap) Wb). constructor. }
 have Eq:=equations snap _ left_ok.
 have [_ S0]:=selector_46144_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S1]:=selector_46142_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S2]:=selector_46141_value _ _ _ _ _ _ _ _ Facts Eq.
 have [T81342 M81342]:=mask _ _ _ _ n81342 (W.t81346 snap) S0.
 have [T81341 M81341]:=mask _ _ _ _ n81341 (W.t8417 snap) Ex.
 have [T81339 M81339]:=mask _ _ _ _ n81339 (W.t8425 snap) S1.
 have [T81337 M81337]:=mask _ _ _ _ n81337 (W.t81343 snap) S2.
 have [T81340 M81340]:=pair _ _ _ n81340 T81342 T81341.
 have [T81338 M81338]:=pair _ _ _ n81338 T81340 T81339.
 have [T81214 M81214]:=pair _ _ _ n81214 T81338 T81337.
 have Value : Store.acc 81226%num s=low 64 (if ex then Store.acc 8417%num s else
   if wb then Store.acc 8425%num s else Store.acc 81355%num s).
 { rewrite M81214 M81338 M81340 M81342 M81341 M81339 M81337. exact (operand_fitted_forward_mux ex wb _ _ _). }
 have [_ D]:=read snap _ _ n81208 Logic.eq_refl.
 have Ty:E.type_of_fexpr (ref 81226%num) te=Fuint 64:=T81214.
 rewrite Ty T.value_ref Value in D.
 by rewrite (path_value snap _ _ _ _ lhs) D -!T.fit_uint_low !T.fit_idempotent.
Qed.
Theorem right_source : Store.acc 8502%num s=[::false] ->
 exists ex wb, Store.acc 81221%num s=[::ex] /\ Store.acc 81345%num s=[::wb] /\
 Store.acc 8925%num s=low 64 (if ex then Store.acc 8417%num s else
 if wb then Store.acc 8425%num s else Store.acc 81305%num s).
Proof.
 move=> Kind. have [ex Ex]:=W.bit81209 snap. have [wb Wb]:=W.bit81333 snap.
 exists ex,wb. split;first exact Ex. split;first exact Wb.
 have Facts:V.frontier_facts te s (right_frontier false ex wb).
 { constructor;first exact (conj (W.t8502 snap) Kind).
   constructor;first exact (conj (W.t81209 snap) Ex).
   constructor;first exact (conj (W.t81333 snap) Wb). constructor. }
 have Eq:=equations snap _ right_ok.
 have [_ S0]:=selector_46093_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S1]:=selector_46092_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S2]:=selector_46091_value _ _ _ _ _ _ _ _ Facts Eq.
 have [T81292 M81292]:=mask _ _ _ _ n81292 (W.t8488 snap) S0.
 have [T81291 M81291]:=mask _ _ _ _ n81291 (W.t8417 snap) Ex.
 have [T81289 M81289]:=mask _ _ _ _ n81289 (W.t8425 snap) S1.
 have [T81287 M81287]:=mask _ _ _ _ n81287 (W.t81293 snap) S2.
 have [T81290 M81290]:=pair _ _ _ n81290 T81292 T81291.
 have [T81288 M81288]:=pair _ _ _ n81288 T81290 T81289.
 have [T81213 M81213]:=pair _ _ _ n81213 T81288 T81287.
 have Value : Store.acc 81225%num s=low 64 (if ex then Store.acc 8417%num s else
   if wb then Store.acc 8425%num s else Store.acc 81305%num s).
 { rewrite M81213 M81288 M81290 M81292 M81291 M81289 M81287. exact (operand_fitted_forward_mux ex wb _ _ _). }
 have [_ D]:=read snap _ _ n81207 Logic.eq_refl.
 have Ty:E.type_of_fexpr (ref 81225%num) te=Fuint 64:=T81213.
 rewrite Ty T.value_ref Value in D.
 by rewrite (path_value snap _ _ _ _ rhs) D -!T.fit_uint_low !T.fit_idempotent.
Qed.
End Actual.
Print Assumptions left_source.
Print Assumptions right_source.
End RFForwardMux.
