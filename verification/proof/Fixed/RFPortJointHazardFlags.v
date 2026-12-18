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
From NutFixed Require Import RFPortJointNoAGates RFPortJointHazardEnable.
Module RFJointHazardFlags.
Import CSRRead RFForwardOperands RFForwardDependency RFJointNoAGates RFJointHazardEnable.
Definition gates (p:bool):=[::lo_module_0_stmt_16477;lo_module_0_stmt_16478;lo_module_0_stmt_16479]++
 (if p then [::lo_module_0_stmt_16498;lo_module_0_stmt_16499;lo_module_0_stmt_16503;lo_module_0_stmt_16504;lo_module_0_stmt_16505]
       else [::lo_module_0_stmt_16496;lo_module_0_stmt_16497;lo_module_0_stmt_16500;lo_module_0_stmt_16501;lo_module_0_stmt_16502]).
Lemma valid p:all (check_node dictionary) (gates p).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma t8415:check_wire S.table S.base 8415%num 3.
Proof. vm_compute;reflexivity. Qed.
Lemma p8415:chain S.table S.base regs 3 8415%num 8367%num [::94045;23203].
Proof. vm_compute;reflexivity. Qed.
Definition seeds p (unit:bits) (x y:bool):=
 [::(8415%num,(Fuint 3,unit));(dep p true,(Fuint 1,[::x]));(dep p false,(Fuint 1,[::y]))].
Definition fast unit:=(unit==from_nat 3 0)||(unit==from_nat 3 1).
Definition check p x y unit:=
 let table:=V.run_value_flow (seeds p unit x y) (gates p) in
 V.check_value_target (ex_flag p) [::x && fast unit] table &&
 V.check_value_target (wb_flag p) [::y && (fast unit || ~~x)] table.
Lemma outputs p x y:all (check p x y) (words 3).
Proof. destruct p,x,y;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs gates.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) p :
 let s:=C.current_values state in let u:=Store.acc 8367%num s in
 let x:=source p true s in let y:=source p false s in
 ex p s=x && fast u /\ wb p s=y && (fast u || ~~x).
Proof.
 move=> s u x y.
 have W:=w8367 snap.
 have Unit:Store.acc 8415%num s=u by rewrite /s (path_value snap _ _ _ _ p8415) (T.fit_at_width _ _ W).
 have Ty e:=RFForwardTypes.types snap _ _ (witnesses p e).
 have D e:TE.vtyp (dep p e) te=Fuint 1 by apply (Ty e);by rewrite !in_cons eqxx orTb !orbT.
 have F:V.frontier_facts te s (seeds p u x y).
 { constructor;first exact (conj (wire snap _ _ t8415) Unit).
   constructor;first exact (conj (D true) (formula snap p true)).
   constructor;first exact (conj (D false) (formula snap p false)). constructor. }
 have /andP [A B0]:=allP (outputs p x y) u (listed _ _ W).
 have M:=equations snap _ (valid p).
 have X:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s F M A.
 have Y:=V.checked_value_target_sound _ _ _ _ choices phase [::] te s F M B0.
 rewrite /ex /wb X Y. by case:(x && fast u);case:(y && (fast u || ~~x)).
Qed.
Print Assumptions actual.
End RFJointHazardFlags.
