From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CBasicImmediateLookup DUTImmediatePayloadFormats.
Module CRegisterControlImmediateLookup.

Local Opaque LoCircuit.LoCircuit.fit.
Lemma zero_lookup store :
 DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.decode false(Store.acc 3388%num store)= 16 ->
 DUTRawRegisterSource.DUTRawRegisterSource.is_compressed false store=true ->
 DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded false store=zeros 64.
Proof.
 move=>Tag Compressed.
 unfold DUTRawDecodedImmediate.DUTRawDecodedImmediate.decoded,DUTImmediateLookup.DUTImmediateLookup.value_49900. rewrite Compressed.
 unfold DUTImmediateLookup.DUTImmediateLookup.value_50010,
 DUTImmediateLookup.DUTImmediateLookup.value_50013,
 DUTImmediateLookup.DUTImmediateLookup.value_50014,
 DUTImmediateLookup.DUTImmediateLookup.value_50046,
 DUTImmediateLookup.DUTImmediateLookup.guard_50046,
 DUTImmediateLookup.DUTImmediateLookup.value_50015,
 DUTImmediateLookup.DUTImmediateLookup.value_50016,
 DUTImmediateLookup.DUTImmediateLookup.value_50048,
 DUTImmediateLookup.DUTImmediateLookup.guard_50048,
 DUTImmediateLookup.DUTImmediateLookup.value_50017,
 DUTImmediateLookup.DUTImmediateLookup.value_50018,
 DUTImmediateLookup.DUTImmediateLookup.value_50050,
 DUTImmediateLookup.DUTImmediateLookup.guard_50050,
 DUTImmediateLookup.DUTImmediateLookup.value_50019,
 DUTImmediateLookup.DUTImmediateLookup.value_50020,
 DUTImmediateLookup.DUTImmediateLookup.value_50052,
 DUTImmediateLookup.DUTImmediateLookup.guard_50052,
 DUTImmediateLookup.DUTImmediateLookup.value_50021,
 DUTImmediateLookup.DUTImmediateLookup.value_50022,
 DUTImmediateLookup.DUTImmediateLookup.value_50054,
 DUTImmediateLookup.DUTImmediateLookup.guard_50054,
 DUTImmediateLookup.DUTImmediateLookup.value_50023,
 DUTImmediateLookup.DUTImmediateLookup.value_50024,
 DUTImmediateLookup.DUTImmediateLookup.value_50056,
 DUTImmediateLookup.DUTImmediateLookup.guard_50056,
 DUTImmediateLookup.DUTImmediateLookup.value_50025,
 DUTImmediateLookup.DUTImmediateLookup.value_50026,
 DUTImmediateLookup.DUTImmediateLookup.value_50058,
 DUTImmediateLookup.DUTImmediateLookup.guard_50058,
 DUTImmediateLookup.DUTImmediateLookup.value_50027,
 DUTImmediateLookup.DUTImmediateLookup.value_50028,
 DUTImmediateLookup.DUTImmediateLookup.value_50060,
 DUTImmediateLookup.DUTImmediateLookup.guard_50060,
 DUTImmediateLookup.DUTImmediateLookup.value_50029,
 DUTImmediateLookup.DUTImmediateLookup.value_50030,
 DUTImmediateLookup.DUTImmediateLookup.value_50062,
 DUTImmediateLookup.DUTImmediateLookup.guard_50062,
 DUTImmediateLookup.DUTImmediateLookup.value_50031,
 DUTImmediateLookup.DUTImmediateLookup.value_50032,
 DUTImmediateLookup.DUTImmediateLookup.value_50064,
 DUTImmediateLookup.DUTImmediateLookup.guard_50064,
 DUTImmediateLookup.DUTImmediateLookup.value_50033,
 DUTImmediateLookup.DUTImmediateLookup.value_50034,
 DUTImmediateLookup.DUTImmediateLookup.value_50066,
 DUTImmediateLookup.DUTImmediateLookup.guard_50066,
 DUTImmediateLookup.DUTImmediateLookup.value_50035,
 DUTImmediateLookup.DUTImmediateLookup.value_50036,
 DUTImmediateLookup.DUTImmediateLookup.value_50068,
 DUTImmediateLookup.DUTImmediateLookup.guard_50068,
 DUTImmediateLookup.DUTImmediateLookup.value_50037,
 DUTImmediateLookup.DUTImmediateLookup.value_50038,
 DUTImmediateLookup.DUTImmediateLookup.value_50070,
 DUTImmediateLookup.DUTImmediateLookup.guard_50070,
 DUTImmediateLookup.DUTImmediateLookup.value_50039,
 DUTImmediateLookup.DUTImmediateLookup.value_50040,
 DUTImmediateLookup.DUTImmediateLookup.value_50072,
 DUTImmediateLookup.DUTImmediateLookup.guard_50072,
 DUTImmediateLookup.DUTImmediateLookup.value_50041,
 DUTImmediateLookup.DUTImmediateLookup.value_50042,
 DUTImmediateLookup.DUTImmediateLookup.value_50074,
 DUTImmediateLookup.DUTImmediateLookup.guard_50074,
 DUTImmediateLookup.DUTImmediateLookup.value_50043,
 DUTImmediateLookup.DUTImmediateLookup.value_50044,
 DUTImmediateLookup.DUTImmediateLookup.value_50076,
 DUTImmediateLookup.DUTImmediateLookup.guard_50076,
 DUTImmediateLookup.DUTImmediateLookup.value_50045,
 DUTImmediateLookup.DUTImmediateLookup.value_50077,
 DUTImmediateLookup.DUTImmediateLookup.guard_50077.
 rewrite Tag.
 reflexivity.
Qed.
Print Assumptions zero_lookup.
End CRegisterControlImmediateLookup.
