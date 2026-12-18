From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef RFPortJointFormat
 CSRPortPCBitsCompactDut CSRPortPCBitsCompactRef.
Module CSRPortPCCompactBits.
Import CSRRead RFJointImmediate RFJointFormatRef CSRPortPCBitsCompactRef.CSRPortPCBitsCompactRef
 CSRPortPCBitsCompactDut.CSRPortPCBitsCompactDut.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Inductive tag:=BEQZ|BNEZ|J|JAL.
Definition node v:VarOrder.T:=match v with BEQZ=>74884%num|BNEZ=>74886%num|J=>74888%num|JAL=>74890%num end.
Definition branch v:=match v with BEQZ|BNEZ=>true|_=>false end.
Definition offset v x b:=if branch v then term85525 x b else term85527 x b.
Lemma field s x b:term74884 s (low 32 b)=term85525 x b /\ term74888 s (low 32 b)=term85527 x b.
Proof.
 have Same:term85525 x (low 32 b)=term85525 x b /\ term85527 x (low 32 b)=term85527 x b
    by rewrite /term85525 /term85527 !RFJointFormat.project.
 rewrite -(proj1 Same) -(proj2 Same).
 have W:=size_low 32 b. move: W; generalize (low 32 b)=>t W.
 do 32 (destruct t as [|? t];first discriminate W).
 destruct t;[split;reflexivity|discriminate W].
Qed.
Theorem reference {choices phase states state te} (snap:S.snapshot choices phase states state te) v x b:
 let s:=C.current_values state in
 arm_at s 64 (node v) ->Store.acc 19145%num s=low 32 b ->
 Store.acc 52564%num s=offset v x b.
Proof.
 move=> s Pick Word. rewrite (chosen snap _ Pick).
 have [A [B [D E]]]:=CSRPortPCBitsCompactRef.CSRPortPCBitsCompactRef.values snap.
 have H:RFJointBits.good te s (node v) 64
   (if branch v then term74884 s (Store.acc 19145%num s) else term74888 s (Store.acc 19145%num s)).
 { destruct v;[exact A|exact B|exact D|exact E]. }
 have [_ [Eq W]]:=H. have [L R]:=field s x b.
 by rewrite Eq -T.fit_uint_low (T.fit_at_width _ _ W) Word L R.
Qed.
Print Assumptions reference.
End CSRPortPCCompactBits.
