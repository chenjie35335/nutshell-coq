From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot FixedCSRAliases FixedCSRWriterBindings.
Module FixedCSRStateFrame.
Import FixedCSRWriterBindings.FixedCSRWriterBindings.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation paths := FixedCSRAliases.FixedCSRAliases.paths.
Definition wire f := match f with | MScratch=>(11506%num) | SScratch=>(11078%num) | PmpCfg0=>(11488%num) | PmpCfg1=>(11486%num) | PmpCfg2=>(11484%num) | PmpCfg3=>(11482%num) | PmpAddr0=>(11456%num) | PmpAddr1=>(11454%num) | PmpAddr2=>(11452%num) | PmpAddr3=>(11450%num) | STVec=>(11086%num) | SCounterEn=>(11084%num) end.
Definition register f := match f with | MScratch=>(11505%num) | SScratch=>(11077%num) | PmpCfg0=>(11487%num) | PmpCfg1=>(11485%num) | PmpCfg2=>(11483%num) | PmpCfg3=>(11481%num) | PmpAddr0=>(11455%num) | PmpAddr1=>(11453%num) | PmpAddr2=>(11451%num) | PmpAddr3=>(11449%num) | STVec=>(11085%num) | SCounterEn=>(11083%num) end.
Definition ordinal f := match f with | MScratch=>165 | SScratch=>8 | PmpCfg0=>98 | PmpCfg1=>97 | PmpCfg2=>96 | PmpCfg3=>95 | PmpAddr0=>82 | PmpAddr1=>81 | PmpAddr2=>80 | PmpAddr3=>79 | STVec=>12 | SCounterEn=>11 end.
Definition path k := FixedCSRAliases.FixedCSRAliases.Path (old k) (wire k) (register k) 64.
Lemma positions k : nth (path k) paths (ordinal k) = path k.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma bound k : ordinal k < size paths.
Proof. destruct k;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp FixedCSRAliases.FixedCSRAliases.paths.
Lemma member k : List.In (path k) paths.
Proof.
 have M:=nth_list_member _ (path k) paths (ordinal k) (bound k).
 by rewrite positions in M.
Qed.
Theorem current {choices phase states state te} (snap:snapshot choices phase states state te) k :
 let s:=C.current_values state in Store.acc (old k) s=low 64 (Store.acc (register k) s).
Proof. exact (FixedCSRAliases.FixedCSRAliases.current snap _ (member k)). Qed.
Print Assumptions current.
End FixedCSRStateFrame.
