From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortJointZeroPath
 TLBAddressQueuePorts TLBAddressQueueMemory TLBPairedQueue TLBReadMuxGeneral TLBPTERead.
Module MemoryPayloadAccepted.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Notation key:= TLBAddressQueuePorts.TLBAddressQueuePorts.fire.
Definition route f a b c d e w v g h pos :=
 [&& hit (key f) (ref a), hit a (gate (ref b) (ref c) (ref d)),
  hit c (gate (ref e) blank (ref d)),hit d (bin Band (ref w) (ref v)),
  check_wire S.table S.base w 1,check_wire S.table S.base v 1,
  CheckerWiring.chain S.table S.base CheckerWiring.regs 1 v g [::pos] &
  hit g (bin Band (ref 9656%num) (ref h))].
Definition row f:=
 match f with
 |Level2=>route f 10775%num 10764%num 10777%num 10776%num 10118%num 10754%num 10123%num 10122%num 10664%num 92383
 |Level1=>route f 10846%num 10835%num 10848%num 10847%num 10127%num 10825%num 10132%num 10131%num 10669%num 92376
 |Level0=>route f 10917%num 10906%num 10919%num 10918%num 10136%num 10896%num 10141%num 10140%num 10674%num 92369
 end.
Lemma certified f:row f.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma path:CheckerWiring.chain S.table S.base CheckerWiring.regs 1 9656%num 4280%num
 [::92677;93335;93013;94193;102459;101711;99302;98517].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma off f a b c d e w v g h pos:
 route f a b c d e w v g h pos -> is_zero (Store.acc 9656%num s)=true ->
 is_zero (Store.acc (key f) s)=true.
Proof.
 move=> /andP[A /andP[B /andP[D /andP[E /andP[W /andP[V /andP[P G]]]]]]] Quiet.
 have Zero:is_zero (Store.acc v s)=true.
 { have [_ Eq]:=read snap _ _ G Logic.eq_refl.
   rewrite (CheckerWiring.path_value snap _ _ _ _ P) Eq /bin /ref LoExpressionFacts.value_binary value_ref.
   apply zero_fit. apply zero_fit. apply zero_band_left. exact Quiet. }
 have Low:is_zero (Store.acc d s)=true.
 { have [_ Eq]:=read snap _ _ E Logic.eq_refl.
   rewrite Eq /bin /ref LoExpressionFacts.value_binary !value_ref.
   apply zero_fit. cbn [LoFirrtl.type_of_fexpr].
   rewrite (wire snap _ _ W) (wire snap _ _ V).
   exact (zero_band_uint_right 1 1 _ _ Zero). }
 have Blank:is_zero (Store.acc c s)=true.
 { have [_ Eq]:=read snap _ _ D Logic.eq_refl.
   rewrite Eq. apply zero_fit. apply RFJointZeroPath.mux.
   - move=> _. reflexivity.
   - by rewrite value_ref. }
 exact (RFJointZeroPath.alias snap _ _ A
    (RFJointZeroPath.chain snap _ _ _ _ B (or_intror Blank) Low)).
Qed.
Theorem from_queue f:TLBPairedQueue.accepted f s ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected s=true.
Proof.
 move=> On. have [_ [_ [_ Link]]]:=PTECapture.captured snap.
 case Active:(TLBReadMuxGeneral.TLBReadMuxGeneral.selected s);first reflexivity.
 have Low:is_zero (Store.acc 9656%num s)=true.
 { rewrite (CheckerWiring.path_value snap _ _ _ _ path) Link Active. reflexivity. }
 have Zero:is_zero (Store.acc (key f) s)=true.
 { have Z:=certified f. destruct f;exact (off _ _ _ _ _ _ _ _ _ _ _ Z Low). }
 exact (False_rect _ ((negP On) Zero)).
Qed.
End Runtime.
Print Assumptions from_queue.
End MemoryPayloadAccepted.
