From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import LoLegalPrefixState ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution
 CheckerSnapshot CheckerRows CheckerWiring PCPortRegisters.
Module CSRPortCursorBase.
Import ActualFlatEdgeView ActualRegisterLane ProtocolRun LoRunPrefixSamples.LoRunPrefixSamples CheckerRows.CheckerRows.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition positions := [::91716;91717;91718].
Definition nodes := select positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Definition input (b:bool) := [::(9943%num,(Fuint 1,[::b]))].
Lemma disabled b : VT.check_typed_value_target 10429%num (Fuint 1) [::false] (V.run_value_flow (input b) nodes).
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma enable_wire : check_wire S.table S.base 9943%num 1.
Proof. vm_compute. reflexivity. Qed.
Lemma master : chain S.table S.base regs 1 10444%num 2%num [::92073;92389;93048;94129;102334].
Proof. vm_compute. reflexivity. Qed.
Lemma enable : chain S.table S.base regs 1 9943%num 8990%num [::92390;93049].
Proof. vm_compute. reflexivity. Qed.
Lemma sync : chain S.table S.base regs 1 10430%num 10429%num [::92083].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Lemma no_sync {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 Store.acc 10430%num (C.current_values state)=[::false].
Proof.
 have Len : size (Store.acc 9943%num (C.current_values state))= 1.
 { by rewrite (path_value snap _ _ _ _ enable) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 case W:(Store.acc 9943%num (C.current_values state))=>[|b [|c tl]] in Len;try discriminate.
 have X : TE.vtyp 10429%num te=Fuint 1 /\ Store.acc 10429%num (C.current_values state)=[::false].
 { apply (VT.checked_typed_value_target_sound (input b) nodes 10429%num (Fuint 1) [::false]
   choices phase [::] te (C.current_values state)).
   - constructor;first exact (conj (wire snap _ _ enable_wire) W). constructor.
   - apply List.Forall_forall. move=> st Y. have Tag:=N.all_list_member _ _ _ _ tags Y.
     have Z:=member st Y. destruct st; try discriminate Tag. exact (S.nodes snap _ _ Z).
   - exact (disabled b). }
 by rewrite (path_value snap _ _ _ _ sync) (proj2 X).
Qed.
End CSRPortCursorBase.
