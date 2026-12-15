From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require TypeFlowCertificates InvalidPayloadTypeLocality CSRReplayMemoryControlTypes CSRReplayTopoFrames.
Module CSRReplayFullTypeAgreement.
Definition agree_known full actual known := forall id, List.In id known -> TE.vtyp id actual = TE.vtyp id full.
Lemma ready_references full actual known body : agree_known full actual known -> LoCircuit.LoCircuit.ready body known = true ->
 LoFormalNodeEquations.LoFormalNodeEquations.agree_on (LoCircuit.LoCircuit.refs body)
 (fun id => TE.vtyp id actual) (fun id => TE.vtyp id full).
Proof.
 move=>Agree Ready id Member. apply Agree.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _
  (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Ready Member)).
Qed.
Lemma ready_expression_type full actual known body : agree_known full actual known -> LoCircuit.LoCircuit.ready body known = true ->
 LoFirrtl.type_of_fexpr body actual = LoFirrtl.type_of_fexpr body full.
Proof. move=>Agree Ready. exact (LoFormalNodeEquations.LoFormalNodeEquations.expression_type_locality body actual full (ready_references _ _ _ _ Agree Ready)). Qed.
Lemma ready_payload_types full actual known body : agree_known full actual known -> LoCircuit.LoCircuit.ready body known = true ->
 LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body actual = LoFormalExpr.LoFormalExpr.explicit_invalid_payload_types body full.
Proof. move=>Agree Ready. exact (InvalidPayloadTypeLocality.InvalidPayloadTypeLocality.explicit_payloads_local body actual full (ready_references _ _ _ _ Agree Ready)). Qed.
Lemma positive_lookup initial actual id typ : TypeFlowCertificates.type_table_agrees initial actual ->
 TE.find id initial = Some typ -> LoCircuit.LoCircuit.explicit typ = true -> TE.find id actual = Some typ.
Proof.
 move=>Agree Found Explicit. have Value:=Agree id typ Found. unfold TE.vtyp in Value.
 case Lookup:(TE.find id actual)=>[actual_typ|] in Value.
 - rewrite Lookup Value. reflexivity.
 - rewrite <- Value in Explicit. discriminate.
Qed.
Lemma initial_type_tables_same : CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types = CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Proof. unfold CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types. reflexivity. Qed.
Local Opaque CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types CSRReplayTopoFrames.CSRReplayTopoFrames.initial_types.
Lemma initial_agree_known full actual :
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types full ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types actual ->
 agree_known full actual CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known.
Proof.
 move=>Full Actual id Member.
 have [typ [Found Explicit]]:=CSRReplayTopoFrames.CSRReplayTopoFrames.initial_known_type id Member.
 rewrite initial_type_tables_same in Found.
 rewrite (Actual _ _ Found) (Full _ _ Found). reflexivity.
Qed.
Lemma add_node full actual known sink typ : agree_known full actual known -> typ = TE.vtyp sink full ->
 agree_known full (TE.add sink typ actual) (sink::known).
Proof.
 move=>Agree Typ id Member. case Same:(id == sink).
 - move/eqP:Same=>Equal. subst id. rewrite (TE.vtyp_add_eq (eqxx sink)). exact Typ.
 - have Different : id != sink by rewrite Same.
   rewrite (TE.vtyp_add_neq Different). apply Agree.
   destruct Member as [Equal|Member]; last exact Member. subst id. rewrite eqxx in Same. discriminate.
Qed.
Lemma extend_known full actual known produced : agree_known full actual known ->
 (forall id, List.In id produced -> TE.vtyp id actual = TE.vtyp id full) ->
 agree_known full actual (produced ++ known).
Proof. move=>Agree Produced id Member. apply List.in_app_or in Member. destruct Member as [New|Old]; [exact (Produced id New)|exact (Agree id Old)]. Qed.
Print Assumptions positive_lookup.
Print Assumptions initial_agree_known.
Print Assumptions add_node.
End CSRReplayFullTypeAgreement.
