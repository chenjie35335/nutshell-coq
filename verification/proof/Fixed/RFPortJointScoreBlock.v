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
From NutFixed Require Import RFPortJointNoAGates RFPortJointScoreShift RFPortJointBits.
Module RFJointScoreBlock.
Import CSRRead RFForwardOperands RFJointNoAGates RFForwardTypes.
Definition ready (r:bool):=if r then 81403%num else 81405%num.
Definition cone (r:bool):=if r then [::lo_module_0_stmt_16514;lo_module_0_stmt_16515;lo_module_0_stmt_16516]
 else [::lo_module_0_stmt_16509;lo_module_0_stmt_16510;lo_module_0_stmt_16511].
Definition pins r:=[::(RFJointScoreShift.index r,(Fuint 1,[::true]));
 (ex_flag r,(Fuint 1,[::false]));(wb_flag r,(Fuint 1,[::false]))].
Lemma checked r:all (check_node dictionary) (cone r).
Proof. destruct r;vm_compute;reflexivity. Qed.
Lemma stops r:V.check_value_target (ready r) [::false] (V.run_value_flow (pins r) (cone r)).
Proof. destruct r;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs cone.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma normalize id:TE.vtyp id te=Fuint 1 -> (exists b:bool,Store.acc id s=[::b]) ->
 ~~is_zero (Store.acc id s)=false -> TE.vtyp id te=Fuint 1 /\ Store.acc id s=[::false].
Proof. move=> Ty [b B]. by rewrite B;destruct b. Qed.
Theorem stop r : size (Store.acc 81183%num s)=32 ->
 nth false (Store.acc 81183%num s) (to_nat (Store.acc (RFForwardBank.src r) s))=true ->
 ex r s=false -> wb r s=false -> Store.acc (ready r) s=[::false].
Proof.
 move=> Width Busy Ex WB.
 have [X [Y _]]:=RFJointScoreShift.at_source snap r Width. rewrite Busy in Y.
 have E:TE.vtyp (ex_flag r) te=Fuint 1 /\ Store.acc (ex_flag r) s=[::false].
 { apply normalize;last exact Ex.
   - destruct r;[exact (t81209 snap)|exact (t81210 snap)].
   - destruct r;[exact (bit81209 snap)|exact (bit81210 snap)]. }
 have W:TE.vtyp (wb_flag r) te=Fuint 1 /\ Store.acc (wb_flag r) s=[::false].
 { apply normalize;last exact WB.
   - destruct r;[exact (t81333 snap)|exact (t81384 snap)].
   - destruct r;[exact (bit81333 snap)|exact (bit81384 snap)]. }
 have Facts:V.frontier_facts te s (pins r).
 { constructor;first exact (conj X Y). constructor;first exact E. constructor;first exact W. constructor. }
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ (checked r)) (stops r)).
Qed.
End Run.
Print Assumptions stop.
End RFJointScoreBlock.
