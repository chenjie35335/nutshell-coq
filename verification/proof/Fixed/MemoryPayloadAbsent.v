From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot RFPortObservation TLBAddressRunScope TLBAddressQueueMemory TLBPairedQueue TLBWalkLink
 TLBAddressFields TLBPageAddressShape TLBAddressSourceCore MemoryPayloadSelect MemoryPayloadVisible
 MemoryPayloadSource MemoryPayloadValid MemoryPayloadEnable.
From NutFixed Require Import MemoryPayloadReference TLBWalkSource TLBReadMuxGeneral TLBAddressCanonicalFields.
Module MemoryPayloadAbsent.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ProtocolRun ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 TLBAddressQueueMemory.TLBAddressQueueMemory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Local Notation check:=TLBAddressRunScope.check.
Local Notation ppn:=MemoryPayloadReference.page.
Local Notation pick:=MemoryPayloadReference.arm.
Local Notation slot:=MemoryPayloadReference.n.
Local Notation vpn:=TLBAddressFields.vpn_index.
Definition no_response l s:=TLBPairedQueue.empty l s && ~~TLBReadMuxGeneral.TLBReadMuxGeneral.selected s.
Definition blank l s:=
 ppn l s=zeros 44 /\
 match pick l s with Some a=>vpn (slot l) (Store.acc a s)=zeros 9|None=>False end.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem absent l past:
 enabled (check l) choices phase st -> no_response l s ->
 (TLBAddressRunScope.boundary l (s::past) s <->blank l s).
Proof.
 move=> On /andP[Empty Low].
 have [_ [a [g [Key [_ [_ Address]]]]]]:=MemoryPayloadReference.issuer snap l On.
 have P:size (ppn l s)=44 by destruct l;rewrite /MemoryPayloadReference.page /TLBWalkLink.page /TLBAddressFields.ppn size_extract.
 have J:size (vpn (slot l) (Store.acc a s))=9 by destruct l;rewrite /MemoryPayloadReference.n /TLBAddressFields.vpn_index size_extract.
 have Silent:TLBAddressRunScope.physical l (s::past)=TLBWalkSource.NoneYet.
 { change ((TLBWalkSource.issued l s past).1=TLBWalkSource.NoneYet).
   by rewrite /TLBWalkSource.issued Empty /TLBWalkSource.response (negbTE Low). }
 unfold TLBAddressRunScope.boundary,blank.
 rewrite Silent Key Address /MemoryPayloadReference.source /TLBAddressFields.ref_addr
   (TLBAddressCanonicalFields.TLBAddressCanonicalFields.page_address _ _ P J)
   (TLBAddressCanonicalFields.TLBAddressCanonicalFields.index_address _ _ P J).
 split;move=> [A B];exact (conj (Logic.eq_sym A) (Logic.eq_sym B)).
Qed.
End Runtime.
Print Assumptions absent.
End MemoryPayloadAbsent.
