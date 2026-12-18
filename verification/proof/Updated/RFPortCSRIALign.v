From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
From NutUpdated Require Import RFPortCSRColumns RFPortCSRPrefix RFPortCSRBinding.
From NutProof Require Import ValueFlowCertificates.
Module CSRIALign.
Import CSRRead CSRColumns.
Module X := CSRPrefix.
Module F := ValueFlowCertificates.ValueFlowCertificates.
Definition compressed s := lsb (extract 2 2 (Store.acc 20533%num s)).
Definition epc_bits := [::false;false] ++ ones 62.
Record path := Path { bitC:id; nodes:seq C.stmt }.
Definition row k := match k with
| RCI=>Path 20532%num [::lo_module_0_stmt_84503;lo_module_0_stmt_84504;lo_module_0_stmt_84505;lo_module_0_stmt_84506]
| RSI=>Path 22863%num [::lo_module_0_stmt_82518;lo_module_0_stmt_82519;lo_module_0_stmt_82520;lo_module_0_stmt_82521]
| RWI=>Path 25059%num [::lo_module_0_stmt_80501;lo_module_0_stmt_80502;lo_module_0_stmt_80503;lo_module_0_stmt_80504]
| RC=>Path 27230%num [::lo_module_0_stmt_78509;lo_module_0_stmt_78510;lo_module_0_stmt_78511;lo_module_0_stmt_78512]
| RS=>Path 29400%num [::lo_module_0_stmt_76518;lo_module_0_stmt_76519;lo_module_0_stmt_76520;lo_module_0_stmt_76521]
| RW=>Path 43913%num [::lo_module_0_stmt_60947;lo_module_0_stmt_60948;lo_module_0_stmt_60949;lo_module_0_stmt_60950]
end.
Definition seed k (b:bool) := [::(bitC (row k),(Fuint 1,[::b]))].
Definition valid k b :=
 hit (bitC (row k)) (@Eprim_unop VarOrder.T (Uextr 2 2) (ref 20533%num)) &&
 (all (check_node dictionary) (nodes (row k)) &&
 (F.check_value_target (X.ialign (X.row k)) [::~~ b] (F.run_value_flow (seed k b) (nodes (row k))) &&
  F.check_value_target (X.epcMask (X.row k)) epc_bits (F.run_value_flow (seed k b) (nodes (row k))))).
Lemma valid_all k b : valid k b.
Proof. case:k; case:b; vm_compute; reflexivity. Qed.
Lemma single a : extract 2 2 a=[::lsb (extract 2 2 a)].
Proof.
 have Size:size (extract 2 2 a) = 1 by rewrite size_extract.
 by case: (extract 2 2 a) Size=>[|b [|y ys]].
Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table X.row row.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem actual k :
 enabled s (X.ialign (X.row k))= ~~ compressed s /\
 Store.acc (X.epcMask (X.row k)) s=epc_bits.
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
