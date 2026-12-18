From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO CSRPortPCIBFPulse
 CSRPortPCIBFMuxState CSRPortPCIBFSaved CSRPortPCIBFOffset CSRPortPCChoice.
Module CSRPortPCIBFPhase.
Import CheckerRows.CheckerRows CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFMode.CSRPortPCIBFMode
 CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFMuxState.CSRPortPCIBFMuxState
 CSRPortPCIBFSaved.CSRPortPCIBFSaved CSRPortPCIBFOffset.CSRPortPCIBFOffset CSRPortPCChoice.CSRPortPCChoice.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition ordinary s m:=if jumping s then Jump else if special s then Wait
 else if more s then Extra else if finish s then Idle else m.
Definition evolve m s:=match m with
 | Idle | Extra=>ordinary s m
 | Wait=>if fire s then Extra else Wait
 | Jump=>if fire s then Idle else Jump
 end.
Definition tag m s:=match m with
 | Idle | Extra=>if more s then advance s else Store.acc 86760%num s
 | Wait=>if fire s then [::false;true;false] else Store.acc 86760%num s
 | Jump=>Store.acc 86760%num s
 end.
Definition save m s:=match m with
 | Idle | Extra=>if jumping s || special s then Store.acc 86767%num s else Store.acc 86756%num s
 | _=>Store.acc 86756%num s
 end.
Definition save_target m s:=match m with
 | Idle | Extra=>if jumping s then Store.acc 81779%num s else Store.acc 86754%num s
 | _=>Store.acc 86754%num s
 end.
Lemma truth (b:bool) (p q:bits): (if is_zero [::b] then q else p)=(if b then p else q).
Proof. by case:b. Qed.
Lemma operation m s:Store.acc 86762%num s=code m -> Store.acc 86802%num s=[::true] ->
 pins m s ->signals s ->
 rhs86761 s=code (evolve m s) /\ updated s=tag m s /\ rhs86755 s=save m s /\ rhs86753 s=save_target m s.
Proof.
 move=> M En [I0 [I1 [I2 I3]]] [A [B [D [E [G [H [J [K [W Z]]]]]]]]].
 rewrite /rhs86761 /updated /rhs86755 /rhs86753 /pick.
 rewrite M En I0 I1 I2 I3 A B D E G H J K W Z !truth.
 split.
 - unfold evolve,ordinary. destruct m.
   + case:(jumping s);case:(special s);case:(more s);case:(finish s);reflexivity.
   + case:(jumping s);case:(special s);case:(more s);case:(finish s);reflexivity.
   + case:(fire s);reflexivity.
   + case:(fire s);reflexivity.
 split;first by unfold tag;destruct m.
 split;last by unfold save_target;destruct m.
 unfold save. destruct m;try reflexivity;case:(jumping s);case:(special s);reflexivity.
Qed.
Print Assumptions operation.
End CSRPortPCIBFPhase.
