From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortCandidate DUTAdd64Cone.
Module CSRPortLaunch.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero
 EventPortCommitRegisters.EventPortCommitRegisters EventPortCommit.EventPortCommit.
Definition positions := [::23068;23069;23070;23071;93019].
Definition statements := [::lo_module_0_stmt_23068;lo_module_0_stmt_23069;lo_module_0_stmt_23070;
 lo_module_0_stmt_23071;lo_module_0_stmt_93019].
Lemma check : CheckerWiring.select positions = statements /\
 all (fun i=>i<size lo_module_0_stmts) positions.
Proof. vm_compute. by split. Qed.
Lemma bits1 : all (fun id=>check_wire S.table S.base id 1)
 [::76426%num;76427%num;8409%num;8352%num;8918%num].
Proof. vm_compute. reflexivity. Qed.
Lemma unit3 : check_wire S.table S.base 8367%num 3.
Proof. vm_compute. reflexivity. Qed.
Lemma clean : ~~ KeyTrie.seen 8352%num regs.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(proj1 check). apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ (proj2 check) M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma actual : Store.acc 8367%num s = from_nat 3 3 ->
 Store.acc 8409%num s = [::true] -> Store.acc 8856%num s = [::true].
Proof.
 move=> Unit Valid.
 have /andP[A /andP[B /andP[D /andP[E /andP[G _]]]]]:=bits1.
 have [word [Ev Out]]:=S.connections snap _ _ (connection_pending _ _
   (member lo_module_0_stmt_93019 ltac:(do 4 right;by left)) clean).
 change (Some [::true] = Some word) in Ev.
 have Ready:Store.acc 8352%num s = [::true] by rewrite Out -(Some_inj Ev) (wire snap _ _ E).
 have [_ V1]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23068 ltac:(by left))) Logic.eq_refl.
 have [T2 V2]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23069 ltac:(right;by left))) Logic.eq_refl.
 have [_ V3]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23070 ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T4 V4]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_23071 ltac:(do 3 right;by left))) Logic.eq_refl.
 have [_ V5]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_23072 ltac:(do 8 right;by left))) Logic.eq_refl.
 have [_ V6]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93469 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V1.
 rewrite value_mux !value_ref value_literal in V2.
 rewrite value_binary value_ref value_literal in V3.
 rewrite value_mux !value_ref in V4.
 rewrite value_binary !value_ref in V5.
 rewrite value_binary !value_ref in V6.
 cbn [L.type_of_fexpr] in T2,T4,V1,V2,V3,V4,V5,V6.
 by rewrite V6 (path_value snap _ _ _ _ ex_valid) V5 V4 V3 V2 V1 T4 T2
   (wire snap _ _ unit3) (wire snap _ _ A) (wire snap _ _ B) (wire snap _ _ D)
   (wire snap _ _ E) (wire snap _ _ G) Unit Valid Ready.
Qed.
Lemma valid : is_zero (CSRPortCandidate.CSRPortCandidate.candidate s) = false ->
 Store.acc 7567%num s = [::true].
Proof.
 move=> Hit. have [Unit [Entry [Flush Op]]]:=CSRPortCandidate.CSRPortCandidate.decode snap Hit.
 have [_ X]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93463 ltac:(by left))) Logic.eq_refl.
 have [_ Y]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93595 ltac:(do 6 right;by left))) Logic.eq_refl.
 have Same:Store.acc 8350%num s = Store.acc 8920%num s by rewrite X Y.
 have Len:size (Store.acc 8920%num s) = 1.
 { have [T Eq]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (EventPortCommit.EventPortCommit.member lo_module_0_stmt_93463 ltac:(by left))) Logic.eq_refl.
   by rewrite Eq fit_uint_low size_low. }
 rewrite (path_value snap _ _ _ _ flush) Same (dut_fit_at_width _ _ Len) in Flush.
 by rewrite (proj2 (valid_mux snap)) Flush (actual Unit Entry).
Qed.
End Runtime.
Print Assumptions valid.
End CSRPortLaunch.
