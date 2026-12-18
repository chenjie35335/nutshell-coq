From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import CheckerRows ForwardNodes FixedCSRCommon.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require Import ValueFlowCertificates.
Module CSRIALign.
Import FixedCSRCommon.FixedCSRCommon CSRRead.

Module F := ValueFlowCertificates.ValueFlowCertificates.
Definition compressed s := lsb (extract 2 2 (Store.acc 20533%num s)).
Definition epc_bits := [::false;false] ++ ones 62.
Record path := Path { bitC:id; nodes:seq C.stmt }.
Definition row k := match k with
| RCI=>Path 20532%num [::lo_module_0_stmt_84521;lo_module_0_stmt_84522;lo_module_0_stmt_84523;lo_module_0_stmt_84524]
| RSI=>Path 22863%num [::lo_module_0_stmt_82536;lo_module_0_stmt_82537;lo_module_0_stmt_82538;lo_module_0_stmt_82539]
| RWI=>Path 25059%num [::lo_module_0_stmt_80519;lo_module_0_stmt_80520;lo_module_0_stmt_80521;lo_module_0_stmt_80522]
| RC=>Path 27230%num [::lo_module_0_stmt_78527;lo_module_0_stmt_78528;lo_module_0_stmt_78529;lo_module_0_stmt_78530]
| RS=>Path 29400%num [::lo_module_0_stmt_76536;lo_module_0_stmt_76537;lo_module_0_stmt_76538;lo_module_0_stmt_76539]
| RW=>Path 43913%num [::lo_module_0_stmt_60965;lo_module_0_stmt_60966;lo_module_0_stmt_60967;lo_module_0_stmt_60968]
end.
Definition align k:=match k with
 | RCI=>20526%num| RSI=>22858%num| RWI=>25054%num| RC=>27225%num| RS=>29395%num| RW=>43908%num end.
Definition mask k:=match k with
 | RCI=>20528%num| RSI=>22860%num| RWI=>25056%num| RC=>27227%num| RS=>29397%num| RW=>43910%num end.
Definition seed k (b:bool) := [::(bitC (row k),(Fuint 1,[::b]))].
Definition valid k b :=
 hit (bitC (row k)) (@Eprim_unop VarOrder.T (Uextr 2 2) (ref 20533%num)) &&
 (all (check_node dictionary) (nodes (row k)) &&
 (F.check_value_target (align k) [::~~ b] (F.run_value_flow (seed k b) (nodes (row k))) &&
  F.check_value_target (mask k) epc_bits (F.run_value_flow (seed k b) (nodes (row k))))).
Lemma valid_all k b : valid k b.
Proof. case:k; case:b; vm_compute; reflexivity. Qed.
Lemma single a : extract 2 2 a=[::lsb (extract 2 2 a)].
Proof.
 have Size:size (extract 2 2 a) = 1 by rewrite size_extract.
 by case: (extract 2 2 a) Size=>[|b [|y ys]].
Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table row.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual k :
 enabled s (align k)= ~~ compressed s /\
 Store.acc (mask k) s=epc_bits.
Proof.
 have [B /andP [H /andP [Align Mask]]]:=andP (valid_all k (compressed s)).
 have [Ty V]:=read snap _ _ B Logic.eq_refl.
 change (Store.acc (bitC (row k)) s=C.fit (Fuint 1) (extract 2 2 (Store.acc 20533%num s))) in V.
 rewrite single T.fit_at_width in V; last reflexivity.
 have Facts:F.frontier_facts te s (seed k (compressed s)).
 { constructor; last constructor. split; [exact Ty|exact V]. }
 have Eqns:=equations snap _ H.
 have L:=F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Align.
 have R:=F.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eqns Mask.
 split; last exact R. rewrite /enabled L. by case: (compressed s).
Qed.
End Runtime.
Print Assumptions actual.
End CSRIALign.
