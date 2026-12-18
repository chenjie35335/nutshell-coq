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
From NutFixed Require Import RFPortForwardMux RFPortJointBits CommitPCContract.
Module RFJointPCIssue.
Import CSRRead RFForwardSelectors RFForwardMux RFJointBits.
Module PC:=CommitPCContract.CommitPCContract.
Lemma widths:check_type_targets [::8541%num] (Fuint 39) W.result.
Proof. vm_compute. reflexivity. Qed.
Lemma path:chain S.table S.base regs 39 8541%num 1291%num [::93927;102337].
Proof. vm_compute. reflexivity. Qed.
Lemma checks:hit 81402%num (ext 38 38 8541%num) &&
 hit 81401%num (ext 0 0 81402%num) &&
 hit 81400%num (gate (ref 81401%num) (num 25 (ones 25)) (num 25 (zeros 25))) &&
 hit 81358%num (bin Bcat (ref 81400%num) (ref 8541%num)).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem sign_value:
 Store.acc 81358%num s=PC.pc_sign_extension39 (Store.acc 8541%num s).
Proof.
 have /andP [/andP [/andP [A B] C1] D]:=checks.
 have E:=raw snap _ _ _ _ A.
 have K:=slice snap _ _ _ _ _ _ B E.
 have G:=extend snap _ _ _ _ _ C1 K.
 have Len:size (Store.acc 8541%num s)=39 by rewrite (path_value snap _ _ _ _ path) T.fit_uint_low size_low.
 have P:good te s 8541%num 39 (Store.acc 8541%num s):=conj (W.types snap _ _ widths 8541%num Logic.eq_refl) (conj Logic.eq_refl Len).
 have [_ [V W1]]:=cat2 snap _ _ _ _ _ _ _ D G P.
 have Bit h b:C.fit (Fuint 1) (extract h h b)=extract h h b.
 { apply T.fit_at_width. by rewrite size_extract subnn. }
 have Pad (b:bool):C.fit (Fuint 25) (if b then nseq 25 true else nseq 25 false)=(if b then nseq 25 true else nseq 25 false).
 { apply T.fit_at_width. by destruct b;rewrite size_nseq. }
 rewrite /PC.pc_sign_extension39 /PC.pc_sign_bit !Bit Pad V.
 symmetry. exact (T.fit_at_width _ _ W1).
Qed.
Definition controls st:=Store.acc 8503%num st=[::true] /\
 Store.acc 81222%num st=[::false] /\ Store.acc 81396%num st=[::false].
Theorem source :controls s -> Store.acc 8926%num s=PC.pc_sign_extension39 (Store.acc 8541%num s).
Proof.
 move=> [Kind [Ex Wb]].
 have Facts:V.frontier_facts te s (left_frontier true false false).
 { constructor;first exact (conj (W.t8503 snap) Kind).
   constructor;first exact (conj (W.t81210 snap) Ex).
   constructor;first exact (conj (W.t81384 snap) Wb). constructor. }
 have Eq:=equations snap _ left_ok.
 have [_ S0]:=selector_46144_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S1]:=selector_46142_value _ _ _ _ _ _ _ _ Facts Eq.
 have [_ S2]:=selector_46141_value _ _ _ _ _ _ _ _ Facts Eq.
 have [T81342 M81342]:=mask snap _ _ _ _ n81342 (W.t81346 snap) S0.
 have [T81341 M81341]:=mask snap _ _ _ _ n81341 (W.t8417 snap) Ex.
 have [T81339 M81339]:=mask snap _ _ _ _ n81339 (W.t8425 snap) S1.
 have [T81337 M81337]:=mask snap _ _ _ _ n81337 (W.t81343 snap) S2.
 have [T81340 M81340]:=pair snap _ _ _ n81340 T81342 T81341.
 have [T81338 M81338]:=pair snap _ _ _ n81338 T81340 T81339.
 have [T81214 M81214]:=pair snap _ _ _ n81214 T81338 T81337.
 have Value : Store.acc 81226%num s=low 64 (Store.acc 81358%num s).
 { rewrite M81214 M81338 M81340 M81342 M81341 M81339 M81337.
   change (C.fit (Fuint 64) (orB (C.fit (Fuint 64) (orB
    (C.fit (Fuint 64) (orB (low 64 (Store.acc 81358%num s)) (zeros 64))) (zeros 64))) (zeros 64))=low 64 (Store.acc 81358%num s)).
   by rewrite !T.fit_uint_low !(operand_or_zero_right _ _ (size_low _ _)) !(low_low _ (leqnn 64)). }
 have [_ D]:=read snap _ _ n81208 Logic.eq_refl.
 have Ty:E.type_of_fexpr (ref 81226%num) te=Fuint 64:=T81214.
 rewrite Ty T.value_ref Value in D.
 rewrite (path_value snap _ _ _ _ lhs) D -!T.fit_uint_low !T.fit_idempotent sign_value.
 apply T.fit_at_width. exact (PC.pc_sign_extension_width _).
Qed.
End Runtime.
Print Assumptions source.
End RFJointPCIssue.
