From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutProof Require Import LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerSnapshot CSRPortData CSRPortSatpMode
 CSRPortSatpStep TLBExecution UpdatedStatic.
Module CSRPortSatpHistory.
Module R := LoFormalCircuit.LoFormalCircuit.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortSatpStep.CSRPortSatpStep
 CSRPortSatpMode.CSRPortSatpMode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma remainder choices xs :
 forall index start, saved start ->
 forall states, R.execute_samples choices index [::lo_module_0] (0%num) xs start = Some states ->
 saved states.
Proof.
 elim:xs=>[|i xs IH] index start D states Exec.
 - change (Some start=Some states) in Exec. injection Exec as E. by subst states.
 - cbn [R.execute_samples] in Exec.
   case Ev:(R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] start i false)=>[next|] in Exec; last discriminate.
   exact (IH index.+1 next (proj1 (step _ _ _ _ _ D Ev)) states Exec).
Qed.
Theorem current choices init start xs prev phase sample states st :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 ProtocolRun.execute choices start xs prev ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample false=Some states ->
 C.state_at [::] states=Some st ->
 valid_mode (Store.acc 76565%num (C.current_values st)).
Proof.
 move=> Init Exec Eval Root.
 have D:=remainder choices xs 0 start (initial _ _ _ Init) prev Exec.
 exact (proj2 (step _ _ _ _ _ D Eval) _ Root).
Qed.
Print Assumptions current.
End CSRPortSatpHistory.
