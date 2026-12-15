From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCBGuardExclusion ReferenceCBPrimeTypes ReferenceRFStandardSourceLeaves ReferenceBitwiseImmediateI ReferenceInstructionNormalization ReferenceRFIndexedRead ReferenceImmediateMuxSemantics ImmediatePayloadNodeSemantics.
Module ReferenceCBPrimeSource.
Definition source op:VarOrder.T:=match op with ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26751%num|ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26697%num end.
Definition index_node op:VarOrder.T:=match op with ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>26753%num|ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>26699%num end.
Definition port op:=nth(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ReadPort 0%num[::]0%num)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports(match op with ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>5|ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>6 end).
Definition prime_index word:=cat(extract 9 7 word)(from_nat 2 1).
Lemma port_member op:List.In(port op)ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.ports.
Proof. apply ReferenceAddPathTypeMembers.type_source_nth_member. destruct op;reflexivity. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma active_instruction op:
 is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.selected_pattern(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.row op)view(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.ordinary_member op)ltac:(by rewrite ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard_identity).
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
Qed.
Lemma leaf_27549:Store.acc 27549%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27549%num 26731%num 9 7(300,95)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26731%num 26732%num 9 0(300,94)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26732%num 26733%num 12 0(300,93)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26733%num 14936%num 15 0(300,92)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 10 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 13 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 16 _ (erefl true)).
 reflexivity.
Qed.
Lemma leaf_27551:Store.acc 27551%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 27551%num 26785%num 9 7(300,99)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26785%num 26786%num 9 0(300,98)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26786%num 26787%num 12 0(300,97)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 26787%num 14936%num 15 0(300,96)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 10 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 13 _ (erefl true)).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 9 7 16 _ (erefl true)).
 reflexivity.
Qed.
Lemma base op:is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 27525%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active. destruct op.
 - have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,118)27525%num 23511%num 27527%num 27526%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 23511%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,117)27526%num 23665%num 27529%num 27528%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 23665%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,116)27528%num 23905%num 27531%num 27530%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 23905%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,115)27530%num 24204%num 27533%num 27532%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 24204%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,114)27532%num 25100%num 27535%num 27534%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 25100%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,113)27534%num 25246%num 27537%num 27536%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 25246%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,112)27536%num 25391%num 27539%num 27538%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 25391%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,111)27538%num 25536%num 27541%num 27540%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 25536%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,110)27540%num 25830%num 27543%num 27542%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 25830%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,109)27542%num 25944%num 27545%num 27544%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 25944%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,108)27544%num 26061%num 27547%num 27546%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 26061%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,107)27546%num 26682%num 27549%num 27548%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ view(erefl true)Active 26682%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,106)27548%num 26736%num 27551%num 27550%num(erefl _)(erefl true)(erefl true)(erefl true).
   rewrite Value Active leaf_27551. by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
 - have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,118)27525%num 23511%num 27527%num 27526%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 23511%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,117)27526%num 23665%num 27529%num 27528%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 23665%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,116)27528%num 23905%num 27531%num 27530%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 23905%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,115)27530%num 24204%num 27533%num 27532%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 24204%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,114)27532%num 25100%num 27535%num 27534%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 25100%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,113)27534%num 25246%num 27537%num 27536%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 25246%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,112)27536%num 25391%num 27539%num 27538%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 25391%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,111)27538%num 25536%num 27541%num 27540%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 25536%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,110)27540%num 25830%num 27543%num 27542%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 25830%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,109)27542%num 25944%num 27545%num 27544%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 25944%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,108)27544%num 26061%num 27547%num 27546%num(erefl _)(erefl true)(erefl true)(erefl true).
   have Zero:=ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.family_excludes ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ view(erefl true)Active 26061%num ltac:(apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in;reflexivity)(erefl true).
   rewrite Value Zero. clear Value Zero.
   have Value:=ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.mux3 view(300,107)27546%num 26682%num 27549%num 27548%num(erefl _)(erefl true)(erefl true)(erefl true).
   rewrite Value Active leaf_27549. by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Theorem actual_prime op:
 is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 24197%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 9 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=active_instruction op Active.
 rewrite(ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.reference_value view(300,120)24197%num 27524%num 3(erefl _)(erefl true)(ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.type3 view 27524%num(erefl true)))
 (ReferenceBitwiseImmediateI.ReferenceBitwiseImmediateI.enabled_value view(300,119)27524%num 27525%num 3(erefl _)(erefl true)(ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.type3 view 27525%num(erefl true))Valid)(base op Active).
 by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent (ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 9 7 _).
Qed.
Theorem actual_index op:
 is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(index_node op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=prime_index(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(match op with ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBEQZ=>(307,115)|ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.CBNEZ=>(308,37)end)(index_node op)(@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 2)[::true;false])(@Eref VarOrder.T 24197%num))ltac:(destruct op;reflexivity)ltac:(destruct op;reflexivity))Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite(ReferenceCBPrimeTypes.ReferenceCBPrimeTypes.type3 view 24197%num(erefl true))ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal(actual_prime op Active)in Value.
 change(Store.acc(index_node op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(prime_index(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Value.
 rewrite Value. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite /prime_index size_cat size_extract.
Qed.
Theorem actual_operand op:
 is_zero(Store.acc(ReferenceCBGuardExclusion.ReferenceCBGuardExclusion.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(source op)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)
 (Store.acc(ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.bank_identifier(to_nat(prime_index(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))))(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have Read:=ReferenceRFIndexedRead.ReferenceRFIndexedRead.actual_read(port op)view(port_member op).
 have Root:ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_root(port op)=source op by destruct op;reflexivity.
 have Index:ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.read_source(port op)=index_node op by destruct op;reflexivity.
 cbn zeta in Read. rewrite Root Index in Read.
 by rewrite(actual_index op Active)in Read.
Qed.
End Actual.
End ReferenceCBPrimeSource.
