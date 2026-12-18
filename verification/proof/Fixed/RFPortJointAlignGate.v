From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointFixedCone.
Module RFJointAlignGate.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma t80169:check_wire S.table S.base 80169%num 7.
Proof. vm_compute;reflexivity. Qed.
Lemma t80172:check_wire S.table S.base 80172%num 64.
Proof. vm_compute;reflexivity. Qed.
Definition nodes:=[::lo_module_0_stmt_18144;lo_module_0_stmt_18145;lo_module_0_stmt_18146;lo_module_0_stmt_18147;lo_module_0_stmt_18148;lo_module_0_stmt_18149;lo_module_0_stmt_18150;lo_module_0_stmt_18151;lo_module_0_stmt_18152;lo_module_0_stmt_18153;lo_module_0_stmt_18154;lo_module_0_stmt_18155;lo_module_0_stmt_18156;lo_module_0_stmt_18157;lo_module_0_stmt_18158;lo_module_0_stmt_18159;lo_module_0_stmt_18160;lo_module_0_stmt_18161].
Lemma checked:all (check_node dictionary) nodes.
Proof. vm_compute;reflexivity. Qed.
Definition seed (f a:bits):=[::(80169%num,(Fuint 7,f));(80172%num,(Fuint 64,a))].
Lemma ready f a:RFJointFixedCone.ready 80513%num (seed f a) nodes.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary nodes.
Definition result f a:=RFJointFixedCone.value 80513%num (seed f a) nodes.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in Store.acc 80513%num s=result (Store.acc 80169%num s) (Store.acc 80172%num s).
Proof.
 move=> s.
 have Fields:V.frontier_facts te s (seed (Store.acc 80169%num s) (Store.acc 80172%num s)).
 { constructor;first exact (conj (wire snap _ _ t80169) Logic.eq_refl).
   constructor;first exact (conj (wire snap _ _ t80172) Logic.eq_refl). constructor. }
 exact (RFJointFixedCone.sound _ _ _ choices phase [::] te s Fields (equations snap _ checked) (ready _ _)).
Qed.
Print Assumptions actual.
End RFJointAlignGate.
