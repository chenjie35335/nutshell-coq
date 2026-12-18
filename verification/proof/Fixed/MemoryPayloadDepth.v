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
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointEntry RFPortJointClockEX RFPortJointTokenQuietTypes.
From NutFixed Require Import RFPortJointWalkActiveTypes RFPortJointTokenExitFacts.
From NutFixed Require Import RFPortJointWalkBranch.
From NutFixed Require Import RFPortJointWalkActive TLBAddressPath TLBAddressBuilders MemoryPayloadLevel.
Module MemoryPayloadDepth.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointWalkActive ForwardNodes.CSRRead.
Local Notation bit := TLBAddressPath.bit.
Definition count s:=~~ bit s 5017%num && ~~ bit s 5042%num && bit s 5059%num && bit s 5093%num.
Lemma nz:hit 5116%num (bin (Bcomp Bneq) (ref 4296%num) (num 1 [::false])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section View.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma step a b:
 Store.acc 4296%num s=[::a;b] -> a||b ->
 count s -> in_walk (C.fit (Fuint 3) (Store.acc 4297%num s)) ->
 TLBAddressPath.advance s.
Proof.
 move=> L Positive Hit.
 have /andP[/andP[/andP[A B] D] E]:=Hit.
 have [_ N]:=read snap _ _ nz Logic.eq_refl.
 rewrite /bin LoExpressionFacts.value_binary T.value_ref T.value_literal in N.
 cbn [ref num LoFirrtl.type_of_fexpr] in N. rewrite (wire snap _ _ TLBAddressBuilders.t4296) L in N.
 have Flag:is_zero (Store.acc 5116%num s)=false.
 { rewrite N. move:Positive. by destruct a,b. }
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite (RFJointWalkActive.t5039 snap) (RFJointWalkActive.t5038 snap) in E4297.
 have [_ E5038]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5038)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5038. cbn [LoFirrtl.type_of_fexpr] in E5038.
 rewrite (RFJointWalkActive.t5057 snap) (RFJointWalkActive.t5056 snap) in E5038.
 have [_ E5056]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5056)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5056. cbn [LoFirrtl.type_of_fexpr] in E5056.
 rewrite (RFJointWalkActive.t5070 snap) (RFJointWalkActive.t5069 snap) in E5056.
 have [_ E5070]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5070)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5070. cbn [LoFirrtl.type_of_fexpr] in E5070.
 rewrite (RFJointWalkActive.t5099 snap) (RFJointWalkActive.t4298 snap) in E5070.
 have [_ E5099]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5099)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5099. cbn [LoFirrtl.type_of_fexpr] in E5099.
 rewrite (RFJointWalkActive.t5107 snap) in E5099.
 have [_ E5107]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5107)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5107. cbn [LoFirrtl.type_of_fexpr] in E5107.
 rewrite (RFJointWalkActive.t5115 snap) (RFJointWalkActive.t5114 snap) in E5107.
 have [_ E5115]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5115)) Logic.eq_refl.
 rewrite T.value_mux ?T.value_ref !T.value_literal in E5115. cbn [LoFirrtl.type_of_fexpr] in E5115.
 have [_ E5114]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5114)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5114. cbn [LoFirrtl.type_of_fexpr] in E5114.
 rewrite (RFJointWalkActive.t5126 snap) (RFJointWalkActive.t4298 snap) in E5114.
 have [_ E5126]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5126)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5126. cbn [LoFirrtl.type_of_fexpr] in E5126.
 rewrite (RFJointWalkActive.t5133 snap) in E5126.
 have [_ E5133]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5133)) Logic.eq_refl.
 rewrite T.value_mux ?T.value_ref !T.value_literal in E5133. cbn [LoFirrtl.type_of_fexpr] in E5133.
 rewrite E4297 E5038 E5056 E5070 E5099 E5107 E5115 E5114 E5126 E5133.
 rewrite /TLBAddressPath.bit in A B D E. rewrite negbK in A. rewrite negbK in B.
 rewrite A B (negbTE D) (negbTE E) Flag.
 unfold count in Hit. rewrite /TLBAddressPath.advance Hit.
 unfold in_walk. rewrite /TLBAddressPath.bit.
 case:(is_zero (Store.acc 5005%num s));last by case;discriminate.
 case:(is_zero (Store.acc 5109%num s));last by case:(is_zero (Store.acc 5167%num s));[move=>_; reflexivity|case;discriminate].
 by case:(is_zero (Store.acc 5132%num s));case:(is_zero (Store.acc 5134%num s));case;discriminate.
Qed.
End View.
Print Assumptions step.
End MemoryPayloadDepth.
