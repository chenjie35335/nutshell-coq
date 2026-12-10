From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTInstructionClassPriority DUTLSUExceptionCaptureFields DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0 ALUWritebackPipelineContracts ParameterizedRFTransitionCone.
Module DUTLSUClassNonzero.
Definition rows:seq(VarOrder.T*(bits*nat)):=[::(50663%num,(from_nat 3 0,4));(50665%num,(from_nat 3 0,4));(50667%num,(from_nat 3 0,4));(50669%num,(from_nat 3 0,4));(50671%num,(from_nat 3 0,4));(50673%num,(from_nat 3 0,4));(50675%num,(from_nat 3 0,4));(50677%num,(from_nat 3 0,4));(50679%num,(from_nat 3 0,4));(50681%num,(from_nat 3 0,5));(50683%num,(from_nat 3 0,5));(50685%num,(from_nat 3 0,5));(50687%num,(from_nat 3 0,5));(50689%num,(from_nat 3 0,5));(50691%num,(from_nat 3 0,5));(50693%num,(from_nat 3 0,5));(50695%num,(from_nat 3 0,5));(50697%num,(from_nat 3 0,5));(50699%num,(from_nat 3 0,5));(50701%num,(from_nat 3 0,6));(50703%num,(from_nat 3 0,6));(50705%num,(from_nat 3 0,7));(50707%num,(from_nat 3 0,4));(50709%num,(from_nat 3 0,1));(50711%num,(from_nat 3 0,1));(50713%num,(from_nat 3 0,1));(50715%num,(from_nat 3 0,1));(50717%num,(from_nat 3 0,1));(50719%num,(from_nat 3 0,1));(50721%num,(from_nat 3 1,4));(50723%num,(from_nat 3 1,4));(50725%num,(from_nat 3 1,4));(50727%num,(from_nat 3 1,4));(50729%num,(from_nat 3 1,4));(50731%num,(from_nat 3 1,2));(50733%num,(from_nat 3 1,2));(50735%num,(from_nat 3 1,2));(50737%num,(from_nat 3 0,4));(50739%num,(from_nat 3 0,4));(50741%num,(from_nat 3 0,4));(50743%num,(from_nat 3 0,4));(50745%num,(from_nat 3 0,5));(50747%num,(from_nat 3 0,5));(50749%num,(from_nat 3 0,5));(50751%num,(from_nat 3 0,5));(50753%num,(from_nat 3 0,5));(50755%num,(from_nat 3 1,4));(50757%num,(from_nat 3 1,4));(50759%num,(from_nat 3 1,2));(50761%num,(from_nat 3 3,4));(50763%num,(from_nat 3 2,5));(50765%num,(from_nat 3 2,5));(50767%num,(from_nat 3 2,5));(50769%num,(from_nat 3 2,5));(50771%num,(from_nat 3 2,5));(50773%num,(from_nat 3 2,5));(50775%num,(from_nat 3 2,5));(50777%num,(from_nat 3 2,5));(50779%num,(from_nat 3 2,5));(50781%num,(from_nat 3 2,5));(50783%num,(from_nat 3 2,5));(50785%num,(from_nat 3 2,5));(50787%num,(from_nat 3 2,5));(50789%num,(from_nat 3 3,0));(50791%num,(from_nat 3 0,4));(50793%num,(from_nat 3 1,4));(50795%num,(from_nat 3 1,4));(50797%num,(from_nat 3 1,2));(50799%num,(from_nat 3 1,2));(50801%num,(from_nat 3 0,4));(50803%num,(from_nat 3 0,4));(50805%num,(from_nat 3 0,4));(50807%num,(from_nat 3 0,4));(50809%num,(from_nat 3 0,4));(50811%num,(from_nat 3 0,4));(50813%num,(from_nat 3 0,4));(50815%num,(from_nat 3 0,4));(50817%num,(from_nat 3 0,4));(50819%num,(from_nat 3 0,5));(50821%num,(from_nat 3 0,5));(50823%num,(from_nat 3 0,5));(50825%num,(from_nat 3 0,5));(50827%num,(from_nat 3 0,5));(50829%num,(from_nat 3 0,5));(50831%num,(from_nat 3 0,7));(50833%num,(from_nat 3 0,1));(50835%num,(from_nat 3 0,1));(50837%num,(from_nat 3 0,4));(50839%num,(from_nat 3 1,4));(50841%num,(from_nat 3 1,4));(50843%num,(from_nat 3 0,4));(50845%num,(from_nat 3 0,5));(50847%num,(from_nat 3 3,4));(50849%num,(from_nat 3 0,4));(50851%num,(from_nat 3 0,5));(50853%num,(from_nat 3 1,2));(50855%num,(from_nat 3 1,2));(50857%num,(from_nat 3 3,4));(50859%num,(from_nat 3 3,4));(50861%num,(from_nat 3 3,4));(50863%num,(from_nat 3 4,2));(50865%num,(from_nat 3 0,4));(50867%num,(from_nat 3 3,4));(50869%num,(from_nat 3 4,5));(50871%num,(from_nat 3 1,4));(50873%num,(from_nat 3 1,4));(50875%num,(from_nat 3 1,15));(50877%num,(from_nat 3 1,15));(50879%num,(from_nat 3 1,5));(50881%num,(from_nat 3 1,5));(50883%num,(from_nat 3 1,5));(50885%num,(from_nat 3 1,5));(50887%num,(from_nat 3 1,5));(50889%num,(from_nat 3 1,5));(50891%num,(from_nat 3 1,5));(50893%num,(from_nat 3 1,5));(50895%num,(from_nat 3 1,5));(50897%num,(from_nat 3 3,4));(50899%num,(from_nat 3 3,4));(50901%num,(from_nat 3 3,4));(50903%num,(from_nat 3 3,4));(50905%num,(from_nat 3 3,4));(50907%num,(from_nat 3 3,4));(50908%num,(from_nat 3 4,1))].
Definition fu_priority (rows:seq(VarOrder.T*(bits*nat))) (store:Store.t):=foldr(fun row rest=>if is_zero(Store.acc row.1 store)then rest else row.2.1)(from_nat 3 3)rows.
Definition class_priority (rows:seq(VarOrder.T*(bits*nat))) (store:Store.t):=foldr(fun row rest=>if is_zero(Store.acc row.1 store)then rest else row.2.2)0 rows.
Lemma same_fu store:fu_priority rows store=DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655 store.
Proof. reflexivity. Qed.
Lemma same_class store:class_priority rows store=DUTInstructionClassPriority.DUTInstructionClassPriority.priority DUTInstructionClassPriority.DUTInstructionClassPriority.rows0 store.
Proof. reflexivity. Qed.
Lemma row_nonzero_certificate:all(fun row=>(row.2.1==from_nat 3 1)==>(row.2.2!=0))rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma row_bound_certificate:all(fun row=>row.2.2<16)rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma priority_nonzero rs store:all(fun row=>(row.2.1==from_nat 3 1)==>(row.2.2!=0))rs ->fu_priority rs store=from_nat 3 1 ->class_priority rs store!=0.
Proof.
 elim:rs=>[|row rs IH].
 - move=>_ Hit. discriminate Hit.
 - rewrite /fu_priority /class_priority /=. move/andP=>[Head Tail]Hit.
   case Branch:(is_zero(Store.acc row.1 store))in Hit |- *.
   + exact(IH Tail Hit).
   + apply(implyP Head). apply/eqP. exact Hit.
Qed.
Lemma priority_bound rs store:all(fun row=>row.2.2<16)rs ->class_priority rs store<16.
Proof.
 elim:rs=>[|row rs IH];first by move=>_.
 rewrite /class_priority /=. move/andP=>[Head Tail].
 case:(is_zero(Store.acc row.1 store));[exact(IH Tail)|exact Head].
Qed.
Theorem input_class_nonzero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 exists tag,tag<16 /\ tag!=0 /\ Store.acc 50658%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 4 tag.
Proof.
 move=>FU.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in FU.
 have[_[_ Actual]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view. rewrite Actual in FU.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 case Fault:(is_zero(Store.acc 50656%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in FU;last discriminate FU.
 rewrite -same_fu in FU.
 exists(class_priority rows(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 split;first exact(priority_bound rows _ row_bound_certificate).
 split;first exact(priority_nonzero rows _ row_nonzero_certificate FU).
 rewrite same_class. exact(DUTInstructionClassPriority.DUTInstructionClassPriority.actual_decoded_class_0 view).
Qed.
Theorem actual_inputs_clear_from_fu {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 forall field,field<16 ->Store.acc(CSRExceptionQueueWrite.CSRExceptionQueueWrite.input0_field field)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>FU. have[tag[Bound[Nonzero Class]]]:=input_class_nonzero view FU.
 exact(DUTLSUExceptionCaptureFields.DUTLSUExceptionCaptureFields.actual_decoded_inputs_clear view tag Bound Nonzero Class FU).
Qed.
Print Assumptions input_class_nonzero.
Print Assumptions actual_inputs_clear_from_fu.
End DUTLSUClassNonzero.
