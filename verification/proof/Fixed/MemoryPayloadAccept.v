From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import TLBAddressQueueMemory TLBAddressQueuePorts TLBPairedQueue TLBWalkLink
 CheckerRows RFPortObservation RFPortStorage RFPortJointWindow RFPortJointZeroPath ForwardNodes TLBAddressQueue.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import CheckerWiring.
From NutFixed Require Import MemoryPayloadBus.
Module MemoryPayloadAccept.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MemoryPayloadBus.
Definition supply:=[::281%num;1375%num].
Definition locations:=[::99579;99568].
Definition driven n:=@Sfcnct VarOrder.T n (num 1 [::true]).
Lemma sites:CheckerWiring.select locations=map driven supply.
Proof. vm_compute;reflexivity. Qed.
Lemma fits:all (fun i=>i<size lo_module_0_stmts) locations.
Proof. vm_compute;reflexivity. Qed.
Lemma verified:all (fun i=>(~~KeyTrie.seen i CheckerWiring.regs) && check_wire S.table S.base i 1) supply.
Proof. vm_compute;reflexivity. Qed.
Definition pulse d a b:=hit d (bin Band (ref a) (ref b)) &&
 (check_wire S.table S.base a 1 && check_wire S.table S.base b 1).
Lemma checks:
 [&& pulse 3526%num 213%num 58%num, pulse 3480%num 281%num 19%num &
 pulse 3478%num 1375%num 41%num].
Proof. vm_compute;reflexivity. Qed.
Local Notation chain:=(CheckerWiring.chain S.table S.base CheckerWiring.regs 1).
Lemma ports:
 [&& chain 41%num 40%num [::102860], chain 19%num 7367%num [::102871;94771],
 chain 7399%num 277%num [::94734;102735],
 hit 7367%num (gate (bin (Bcomp Beq) (num 1 [::true]) (ref 7341%num)) (ref 7399%num) blank) &
 check_wire S.table S.base 7341%num 1].
Proof. vm_compute;reflexivity. Qed.
Lemma member7399:hit 7399%num (ref 278%num).
Proof. vm_compute;reflexivity. Qed.
Lemma wire278:check_wire S.table S.base 278%num 1.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition owner s:=~~is_zero (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 1) (Fuint 1)
 [::true] (Store.acc 7341%num s)).
Definition on b s:=match b with
 | Route=>lsb (Store.acc 213%num s) && lsb (Store.acc 58%num s)
 | First=>owner s && lsb (Store.acc 277%num s)
 | Second=>lsb (Store.acc 40%num s) end.
Lemma unit x:C.fit (Fuint 1) x=[::lsb x].
Proof. rewrite fit_uint_low. case:x=>[|b xs];first reflexivity. by rewrite low_cons low0. Qed.
Lemma active x y:C.fit (Fuint 1) (andB x y)=[::lsb x && lsb y].
Proof.
 rewrite unit. case:x=>[|a xs];case:y=>[|b ys];try reflexivity.
 all: by case:a.
Qed.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma ready n:List.In n supply -> Store.acc n s=[::true].
Proof.
 move=> M. have /andP[Clean T]:=N.all_list_member _ _ _ _ verified M.
 have Member:List.In (driven n) lo_module_0_stmts.
 { apply (selected_nth_member (@Sskip VarOrder.T) _ locations).
   - move=> i H. exact (N.all_list_member _ _ _ _ fits H).
   change (List.In (driven n) (CheckerWiring.select locations)).
   rewrite sites. exact (List.in_map driven _ _ M). }
 have [word [Ev Out]]:=S.connections snap _ _ (CheckerWiring.connection_pending _ _ Member Clean).
 change (Some [::true]=Some word) in Ev.
 by rewrite Out -(Some_inj Ev) (wire snap _ _ T).
Qed.
Lemma signal d a b:pulse d a b ->enabled s d=(lsb (Store.acc a s) && lsb (Store.acc b s)).
Proof.
 move=> /andP[Hit /andP[A B]].
 have [_ V]:=read snap _ _ Hit Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (wire snap _ _ A) (wire snap _ _ B) in V.
 change (Store.acc d s=C.fit (Fuint 1) (andB (zext 0 (Store.acc a s)) (zext 0 (Store.acc b s)))) in V.
 rewrite !zext0 active in V. rewrite /enabled V. by case:(_ && _).
Qed.
Lemma selected:Store.acc 19%num s=[::owner s && lsb (Store.acc 277%num s)].
Proof.
 have /andP[_ /andP[Top /andP[Data /andP[Gate T]]]]:=ports.
 have [_ V]:=read snap _ _ Gate Logic.eq_refl.
 have [Ty _]:=read snap _ _ member7399 Logic.eq_refl.
 cbn [ref LoFirrtl.type_of_fexpr] in Ty. rewrite (wire snap _ _ wire278) in Ty.
 rewrite /gate /bin /ref value_mux LoExpressionFacts.value_binary !value_ref !value_literal in V.
 cbn [blank num LoFirrtl.type_of_fexpr] in V. rewrite Ty (wire snap _ _ T) in V.
 rewrite (CheckerWiring.path_value snap _ _ _ _ Top) V (CheckerWiring.path_value snap _ _ _ _ Data) (unit (Store.acc 277%num s)).
 change (C.fit (Fuint 1) (C.fit (Fuint 1)
   (if owner s then zext 0 [::lsb (Store.acc 277%num s)] else zext 0 [::false]))=
   [::owner s && lsb (Store.acc 277%num s)]).
 by case:(owner s);case:(lsb _).
Qed.
Theorem gate_value b:enabled s (gate_id b)=on b s.
Proof.
 have /andP[A /andP[B D]]:=checks.
 destruct b;first exact (signal _ _ _ A).
 - cbn [gate_id on]. rewrite (signal _ _ _ B) (ready _ (or_introl Logic.eq_refl)) selected. reflexivity.
 cbn [gate_id on]. have /andP[P _]:=ports.
 rewrite (signal _ _ _ D) (ready _ (or_intror (or_introl Logic.eq_refl)))
   (CheckerWiring.path_value snap _ _ _ _ P) unit. reflexivity.
Qed.
End Run.
Print Assumptions gate_value.
End MemoryPayloadAccept.
