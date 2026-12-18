From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import CSRPortFaultWiring CSRPortFaultMath CSRPortTrapPulse.
Module CSRPortFaultSilent.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortFaultWiring.CSRPortFaultWiring CSRPortFaultMath.CSRPortFaultMath CSRPortTrapPulse.CSRPortTrapPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem normal : active s 75994%num=true -> active s 77895%num=false ->
 active s 78833%num=false /\ active s 78813%num=false.
Proof.
 move=> Valid. rewrite (pulse snap) Valid andbT. move=> H.
 have Q78466:quiet (Store.acc 78466%num s).
 { change (sync s=false). move:H. by case:(sync s). }
 rewrite (n78466 snap) in Q78466.
 have [Q78493 Q78492]:=quiet_merge _ _ (l78493 snap) (l78492 snap) Q78466.
 rewrite (n78493 snap) in Q78493.
 have [Q78509 Q78508]:=quiet_pack 8 _ _ (l78509 snap) (l78508 snap) Q78493.
 rewrite (n78509 snap) in Q78509.
 have [Q78511 Q78510]:=quiet_pack 4 _ _ (l78511 snap) (l78510 snap) Q78509.
 rewrite (n78511 snap) in Q78511.
 have [Q78513 Q78512]:=quiet_pack 2 _ _ (l78513 snap) (l78512 snap) Q78511.
 rewrite (n78513 snap) in Q78513.
 have [Q78417 Q78416]:=quiet_pack 1 _ _ (l78417 snap) (l78416 snap) Q78513.
 rewrite (n78417 snap) in Q78417.
 have Q78342:=CSRPortFaultMath.CSRPortFaultMath.drop _ (l78342 snap) Q78417.
 rewrite (n78512 snap) in Q78512.
 have [Q78419 Q78418]:=quiet_pack 1 _ _ (l78419 snap) (l78418 snap) Q78512.
 rewrite (n78419 snap) in Q78419.
 have Q78344:=CSRPortFaultMath.CSRPortFaultMath.drop _ (l78344 snap) Q78419.
 rewrite (n78492 snap) in Q78492.
 have [Q78495 Q78494]:=quiet_pack 8 _ _ (l78495 snap) (l78494 snap) Q78492.
 rewrite (n78495 snap) in Q78495.
 have [Q78497 Q78496]:=quiet_pack 4 _ _ (l78497 snap) (l78496 snap) Q78495.
 rewrite (n78497 snap) in Q78497.
 have [Q78499 Q78498]:=quiet_pack 2 _ _ (l78499 snap) (l78498 snap) Q78497.
 rewrite (n78498 snap) in Q78498.
 have [Q76014 Q76015]:=quiet_pack 1 _ _ (l76014 snap) (l76015 snap) Q78498.
 rewrite (n78494 snap) in Q78494.
 have [Q78503 Q78502]:=quiet_pack 4 _ _ (l78503 snap) (l78502 snap) Q78494.
 rewrite (n78503 snap) in Q78503.
 have [Q78505 Q78504]:=quiet_pack 2 _ _ (l78505 snap) (l78504 snap) Q78503.
 rewrite (n78505 snap) in Q78505.
 have [Q76020 Q76022]:=quiet_pack 1 _ _ (l76020 snap) (l76022 snap) Q78505.
 rewrite (n78504 snap) in Q78504.
 have [Q76023 Q76025]:=quiet_pack 1 _ _ (l76023 snap) (l76025 snap) Q78504.
 have Z78342:=CSRPortFaultMath.CSRPortFaultMath.clear _ (l78342 snap) Q78342.
 have Z78344:=CSRPortFaultMath.CSRPortFaultMath.clear _ (l78344 snap) Q78344.
 have Z76015:=CSRPortFaultMath.CSRPortFaultMath.clear _ (l76015 snap) Q76015.
 have Z76022:=CSRPortFaultMath.CSRPortFaultMath.clear _ (l76022 snap) Q76022.
 have Z76025:=CSRPortFaultMath.CSRPortFaultMath.clear _ (l76025 snap) Q76025.
 rewrite /active (n78833 snap) (n78868 snap) (n78345 snap) (n78869 snap)
  (n78813 snap) (n78340 snap) (n78338 snap)
  Z78342 Z78344 Z76015 Z76022 Z76025 (masked _ (l76041 snap)).
 split;reflexivity.
Qed.
End Run.
Print Assumptions normal.
End CSRPortFaultSilent.
