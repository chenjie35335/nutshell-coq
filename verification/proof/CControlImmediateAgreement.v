From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require ReferenceCJImmediatePayload ReferenceCBEQZImmediatePayload DUTImmediatePayloadFormats ReferenceCBImmediate.
Module CControlImmediateAgreement.



Lemma jump_payload word:ReferenceCJImmediatePayload.ReferenceCJImmediatePayload.payload_39814 word=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j_payload word.
Proof. do 13 (destruct word as[|? word];first reflexivity). reflexivity. Qed.
Lemma branch_payload word:ReferenceCBEQZImmediatePayload.ReferenceCBEQZImmediatePayload.payload_39867 word=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_payload word.
Proof. do 13 (destruct word as[|? word];first reflexivity). reflexivity. Qed.
Lemma jump_offset word:sext 52(ReferenceCJImmediatePayload.ReferenceCJImmediatePayload.payload_39814 word)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j word.
Proof. by rewrite jump_payload. Qed.
Lemma branch_offset word:ReferenceCBImmediate.ReferenceCBImmediate.offset word=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b word.
Proof. by rewrite /ReferenceCBImmediate.ReferenceCBImmediate.offset branch_payload. Qed.
Print Assumptions jump_payload.
Print Assumptions branch_payload.
Print Assumptions jump_offset.
Print Assumptions branch_offset.
End CControlImmediateAgreement.
