From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From NutProof Require IMActualInstructionDispatch ReferenceRFStandardSourceGuards.
Module IMDispatchWellformed.
Module X:=IMActualInstructionDispatch.IMActualInstructionDispatch.
Definition valid(code:X.dispatch):bool:=match code with
|X.DBitwise f=>ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f
|X.DBranch n=>n<6|X.DStore n=>n<4|X.DLoad n=>n<7|X.DPC n=>n<3|X.DSystem n=>n<2|_=>true end.
Lemma catalogue:List.Forall(fun item=>valid(snd item)=true)X.catalogue.
Proof. unfold X.catalogue;repeat(apply List.Forall_cons;[reflexivity|]);constructor. Qed.
Theorem entry row code:List.In(row,code)X.catalogue ->valid code=true.
Proof. exact(proj1(List.Forall_forall _ _)catalogue(row,code)). Qed.
End IMDispatchWellformed.
