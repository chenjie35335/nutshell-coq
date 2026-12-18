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
From NutFixed Require Import RFPortForwardTypes RFPortForwardBank RFPortForwardOperands.
From NutFixed Require Import CheckerWiring RFPortForwardDependency RFPortJointHazardWords.
From NutFixed Require Import RFPortJointHazardPair.
From NutFixed Require Import RFPortJointHazardEnable RFPortJointNoAGates.
Module RFJointScoreClear.
Import CSRRead RFJointNoAGates.
Definition gates:=[::lo_module_0_stmt_16721;lo_module_0_stmt_16722;lo_module_0_stmt_16723;
 lo_module_0_stmt_16724;lo_module_0_stmt_16725;lo_module_0_stmt_16726].
Lemma valid:all (check_node dictionary) gates.
Proof. vm_compute;reflexivity. Qed.
Definition seed (a:bits) (b:bool):=[::(8427%num,(Fuint 5,a));(8419%num,(Fuint 5,a));
 (8429%num,(Fuint 1,[::b]));(81261%num,(Fuint 1,[::true]))].
Definition test b a:=(to_nat a==0) || V.check_value_target 81257%num [::false]
 (V.run_value_flow (seed a b) gates).
Lemma ok (b:bool):all (test b) (words 5).
Proof. destruct b;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs gates.
Theorem preserve {choices phase states state te} (snap:S.snapshot choices phase states state te):
 let s:=C.current_values state in 0<to_nat (Store.acc 8419%num s) ->
 to_nat (Store.acc 8427%num s)=to_nat (Store.acc 8419%num s) ->
 ~~is_zero (Store.acc 81261%num s)=true -> Store.acc 81257%num s=[::false].
Proof.
 move=> s N Eq Active.
 have W:size (Store.acc 8419%num s)=5:=RFJointHazardPair.bits snap true.
 have W0:size (Store.acc 8427%num s)=5:=RFJointHazardPair.bits snap false.
 have I:=from_nat_to_nat (Store.acc 8419%num s).
 have J:=from_nat_to_nat (Store.acc 8427%num s).
 rewrite W in I. rewrite W0 Eq I in J.
 have B:=RFJointHazardEnable.enabled snap false.
 have E:=RFJointHazardEnable.enabled snap true.
 change (Store.acc 81261%num s=[:: ~~is_zero (Store.acc 81261%num s)]) in E.
 rewrite Active in E.
 have Ty e:=RFForwardTypes.types snap _ _ (RFForwardDependency.witnesses false e).
 have TypeE e:TE.vtyp (RFForwardDependency.en e) te=Fuint 1
    by apply (Ty e);by rewrite !in_cons eqxx orTb !orbT.
 have F:V.frontier_facts te s (seed (Store.acc 8419%num s) (~~is_zero (Store.acc 8429%num s))).
 { constructor;first exact (conj (wire snap _ _ (RFForwardDependency.dest_ok false)) (Logic.eq_sym J)).
   constructor;first exact (conj (wire snap _ _ (RFForwardDependency.dest_ok true)) Logic.eq_refl).
   constructor;first exact (conj (TypeE false) B).
   constructor;first exact (conj (TypeE true) E). constructor. }
 have A:=allP (ok (~~is_zero (Store.acc 8429%num s))) _ (listed _ _ W).
 rewrite lt0n in N. rewrite /test (negbTE N) orFb in A.
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s F (equations snap _ valid) A).
Qed.
Print Assumptions preserve.
End RFJointScoreClear.
