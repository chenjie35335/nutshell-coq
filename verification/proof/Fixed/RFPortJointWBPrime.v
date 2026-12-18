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
From NutFixed Require Import RFPortJointBits RFPortJointNoAGates.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
Module RFJointWBPrime.
Definition pos (hi:bool):=if hi then 85880%num else 85857%num.
Definition out (hi:bool):=if hi then 85761%num else 85759%num.
Definition h (hi:bool):=if hi then 9 else 4.
Definition l (hi:bool):=if hi then 7 else 2.
Definition src (hi:bool) s:=extract (h hi) (l hi) (Store.acc 83858%num s).
Definition seed hi (b:bits):=[::(pos hi,(Fuint 3,b))].
Definition body (hi:bool):=if hi then [::lo_module_0_stmt_11214;lo_module_0_stmt_11215;lo_module_0_stmt_11216;lo_module_0_stmt_11217;lo_module_0_stmt_11218;lo_module_0_stmt_11219;lo_module_0_stmt_11220;lo_module_0_stmt_11221;lo_module_0_stmt_11222;lo_module_0_stmt_11223;lo_module_0_stmt_11224;lo_module_0_stmt_11225;lo_module_0_stmt_11226;lo_module_0_stmt_11227;lo_module_0_stmt_11228;lo_module_0_stmt_11229;lo_module_0_stmt_11230;lo_module_0_stmt_11231;lo_module_0_stmt_11232;lo_module_0_stmt_11233;lo_module_0_stmt_11234;lo_module_0_stmt_11235;lo_module_0_stmt_11236;lo_module_0_stmt_11280] else [::lo_module_0_stmt_11238;lo_module_0_stmt_11239;lo_module_0_stmt_11240;lo_module_0_stmt_11241;lo_module_0_stmt_11242;lo_module_0_stmt_11243;lo_module_0_stmt_11244;lo_module_0_stmt_11245;lo_module_0_stmt_11246;lo_module_0_stmt_11247;lo_module_0_stmt_11248;lo_module_0_stmt_11249;lo_module_0_stmt_11250;lo_module_0_stmt_11251;lo_module_0_stmt_11252;lo_module_0_stmt_11253;lo_module_0_stmt_11254;lo_module_0_stmt_11255;lo_module_0_stmt_11256;lo_module_0_stmt_11257;lo_module_0_stmt_11258;lo_module_0_stmt_11259;lo_module_0_stmt_11260;lo_module_0_stmt_11282].
Lemma stages hi:all (check_node dictionary) (body hi).
Proof. destruct hi;vm_compute;reflexivity. Qed.
Lemma cut hi:hit (pos hi) (RFJointBits.ext (h hi) (l hi) 83858%num).
Proof. destruct hi;vm_compute;reflexivity. Qed.
Lemma tags hi:all (fun b=>V.check_value_target (out hi) (b++[::true]) (V.run_value_flow (seed hi b) (body hi))) (words 3).
Proof. destruct hi;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary body.
Theorem mapped {choices phase states state te} (snap:S.snapshot choices phase states state te) hi :
 let s:=C.current_values state in
 Store.acc (out hi) s=src hi s++[::true].
Proof.
 move=> s. have E:=RFJointBits.raw snap _ _ _ _ (cut hi).
 have W:h hi-l hi+1=3 by destruct hi.
 rewrite W in E. destruct E as [A [B Z]].
 have Facts:V.frontier_facts te s (seed hi (src hi s)).
 { constructor;first exact (conj A B). constructor. }
 have Done:=allP (tags hi) _ (listed _ _ Z).
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts (equations snap _ (stages hi)) Done).
Qed.
Print Assumptions mapped.
End RFJointWBPrime.
