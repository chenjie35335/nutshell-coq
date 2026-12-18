From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointField.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import RFPortJointWBMatch RFPortJointWBTable RFPortJointWBExtras RFPortJointSignatureExtras RFPortJointWBPriority CSRPortDecoderTable.
From NutFixed Require Import CSRPortPriority RFPortJointWBSkip CSRPortDecoderFault CSRPortDecoderOverride CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointWBKind RFPortJointSignatureBits RFPortJointWBEncoding.
From NutFixed Require Import RFPortJointCMKind RFPortJointCSKind RFPortJointCIKind RFPortJointPairKind
 RFPortJointRegisterKind RFPortJointImmediateTags RFPortJointJumpKind RFPortJointUOpKind
 RFPortLoadReference RFPortLoadISAName FixedCSRReadResult.
Module RFJointISACatalog.
Import RFJointSignature ReferenceLoads.
Definition loads:=[::LB;LH;LW;LD;LBU;LHU;LWU;CLD;CLDSP;CLW;CLWSP].
Definition forms:=[::RW;RS;RC;RWI;RSI;RCI].
Definition row_load isa:=ReferenceLoads.output (RFLoadISAName.correct_reference_op isa).
Definition row_csr:=FixedCSRReadResult.FixedCSRReadResult.gpr.
Definition load out:=List.find (fun i=>out==row_load i) loads.
Definition csr out:=List.find (fun k=>out==row_csr k) forms.
Definition covered out:=
 if out \in RFJointCMKind.outputs then true else
 if out \in RFJointCSKind.outputs then true else
 if out \in RFJointCIKind.outputs then true else
 if out \in RFJointPairKind.outputs then true else
 if out \in RFJointRegisterKind.outputs then true else
 if out \in RFJointImmediateTags.outputs then true else
 if out \in RFJointJumpKind.outputs then true else
 if out \in RFJointUOpKind.outputs then true else
 if load out is Some _ then true else if csr out is Some _ then true else false.
Definition checked k:= covered (sink k) || (gate k==56254%num).
Lemma table:all checked columns.
Proof. vm_compute;reflexivity. Qed.
Definition groups:=[::RFJointCMKind.outputs;RFJointCSKind.outputs;RFJointCIKind.outputs;
 RFJointPairKind.outputs;RFJointRegisterKind.outputs;RFJointImmediateTags.outputs;
 RFJointJumpKind.outputs;RFJointUOpKind.outputs;map row_load loads;map row_csr forms;[::56267%num]].
Lemma partition:uniq (flatten groups) /\
 size (flatten groups)=82 /\ size columns=82 /\
 map (@size VarOrder.T) groups=[::2;4;6;6;28;13;3;2;11;6;1] /\
 all (fun k=>sink k \in flatten groups) columns.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem live {choices phase states st te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states st te) k :
 List.In k columns -> is_zero (Store.acc (gate k) (C.current_values st))=false -> covered (sink k).
Proof.
 move=> Mem Valid.
 have /orP [Done|/eqP Flag]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ table Mem;first exact Done.
 rewrite Flag (RFJointSignatureExtras.disabled snap) in Valid. discriminate.
Qed.
Lemma loaded out isa:load out=Some isa -> out=row_load isa.
Proof. unfold load. move=> H. exact (eqP (proj2 (@List.find_some _ _ _ _ H))). Qed.
Lemma control out k:csr out=Some k -> out=row_csr k.
Proof. unfold csr. move=> H. exact (eqP (proj2 (@List.find_some _ _ _ _ H))). Qed.
Print Assumptions partition.
Print Assumptions live.
End RFJointISACatalog.
