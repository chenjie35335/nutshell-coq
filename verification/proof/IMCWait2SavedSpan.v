From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCWait2RequestAnchorSpan IBFWaitingPCRHold.
Module IMCWait2SavedSpan.
Lemma saved_span choices initial whole first current:
 IMCWait2RequestAnchorSpan.IMCWait2RequestAnchorSpan.span choices initial whole first current ->IBFWaitingPCRHold.IBFWaitingPCRHold.span choices initial whole first current.
Proof.
 move=>Span. induction Span as[current|first before after records Span IH Run Link State Clear].
 - exact(IBFWaitingPCRHold.IBFWaitingPCRHold.here choices initial whole current).
 - apply(IBFWaitingPCRHold.IBFWaitingPCRHold.step choices initial whole first before after records IH Run Link). left. exact State.
Qed.
End IMCWait2SavedSpan.
