From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require IMActualInstructionDispatch ReferenceRFStandardSourceGuards.
Module IMDispatchWellformed.

Definition valid(code:NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.dispatch):bool:=match code with
|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DBitwise f=>ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f
|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DBranch n=>n<6|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DStore n=>n<4|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DLoad n=>n<7|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DPC n=>n<3|NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.DSystem n=>n<2|_=>true end.
Lemma catalogue:List.Forall(fun item=>valid(snd item)=true)NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue.
Proof. unfold NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue;repeat(apply List.Forall_cons;[reflexivity|]);constructor. Qed.
Theorem entry row code:List.In(row,code)NutProof.IMActualInstructionDispatch.IMActualInstructionDispatch.catalogue ->valid code=true.
Proof. exact(proj1(List.Forall_forall _ _)catalogue(row,code)). Qed.
End IMDispatchWellformed.
