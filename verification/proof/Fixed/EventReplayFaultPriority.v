From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CSRZero
 CSRPortData CSRPortDecode CSRPortValuePolicy CSRPortValueIntent EventPortVector EventPortReferenceVector EventPortSources.
Module EventReplayFaultPriority.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortValueInstructions
 CSRPortValuePolicy.CSRPortValuePolicy EventPortVector.EventPortVector.
Definition positions:=[::63898;63899;63905;63906;63907;74879;74885;74891;74897;74898;74899].
Definition statements:=[::lo_module_0_stmt_63898;lo_module_0_stmt_63899;lo_module_0_stmt_63905;lo_module_0_stmt_63906;lo_module_0_stmt_63907;lo_module_0_stmt_74879;lo_module_0_stmt_74885;lo_module_0_stmt_74891;lo_module_0_stmt_74897;lo_module_0_stmt_74898;lo_module_0_stmt_74899].
Lemma listed : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending TE.vtyp S.base S.table.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof. rewrite -listed. apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
 move=> i InList. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounded InList). Qed.
Definition short s v:=zext 32 (C.fit (Fuint 32)
 (choose s v (zext 16 (C.fit (Fuint 16) (extract 15 0 (Store.acc 19145%num s))))
 (C.fit (Fuint 32) (extract 31 0 (Store.acc 19145%num s))))).
Definition value (machine:bool) y n:=match n with
 | 1=>short y (if machine then 41143%num else 31066%num)
 | 2=>if machine then zeros 64 else short y 31070%num
 | 3=>if machine then zeros 64 else short y 31062%num
 | 4=>Store.acc 13840%num y
 | 6=>Store.acc 13837%num y
 | _=>zeros 64 end.
Definition fault (machine:bool) s:=if machine then source_41130 s else source_30988 s.
Definition payload machine y:=value machine y (cause (EventPortSources.EventPortSources.physical y)).
Section Observation.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem selected machine:fault machine s=Some (Fault (payload machine s)).
Proof.
 have [T V]:=EventPortReferenceVector.EventPortReferenceVector.priority snap _ (EventPortSources.EventPortSources.actual_flags snap).
 have E41132:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 41132%num 19341%num 6 2 (from_nat 2 2) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_63898 ltac:(do 0 right;by left))) T.
 have E41135:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 41135%num 19341%num 6 1 (from_nat 1 1) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_63899 ltac:(do 1 right;by left))) T.
 have E41137:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 41137%num 19341%num 6 4 (from_nat 4 11) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_63905 ltac:(do 2 right;by left))) T.
 have E41139:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 41139%num 19341%num 6 3 (from_nat 3 6) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_63906 ltac:(do 3 right;by left))) T.
 have E41140:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 41140%num 19341%num 6 3 (from_nat 3 4) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_63907 ltac:(do 4 right;by left))) T.
 have E31048:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 31048%num 19341%num 6 2 (from_nat 2 2) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_74879 ltac:(do 5 right;by left))) T.
 have E31051:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 31051%num 19341%num 6 1 (from_nat 1 1) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_74885 ltac:(do 6 right;by left))) T.
 have E31054:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 31054%num 19341%num 6 2 (from_nat 2 3) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_74891 ltac:(do 7 right;by left))) T.
 have E31056:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 31056%num 19341%num 6 4 (from_nat 4 11) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_74897 ltac:(do 8 right;by left))) T.
 have E31058:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 31058%num 19341%num 6 3 (from_nat 3 6) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_74898 ltac:(do 9 right;by left))) T.
 have E31059:=CSRPortDecode.CSRPortDecode.left _ _ _ _ 31059%num 19341%num 6 3 (from_nat 3 4) (Bcomp Beq)
  (S.nodes snap _ _ (member lo_module_0_stmt_74899 ltac:(do 10 right;by left))) T.
 rewrite /fault /source_41130 /source_41131 /source_41133 /source_41136 /source_41138
 /source_30988 /source_31046 /source_31049 /source_31052 /source_31055 /source_31057 /branch /active
 E41132 E41135 E41137 E41139 E41140 E31048 E31051 E31054 E31056 E31058 E31059 V /payload.
 set m:=EventPortSources.EventPortSources.physical s.
 destruct machine;unfold cause;[split_priority m|split_priority m].
Qed.
End Observation.
Print Assumptions selected.
End EventReplayFaultPriority.
