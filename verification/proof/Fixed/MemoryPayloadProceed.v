From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
From NutFixed Require Import MemoryDataAddressReference MemoryDataAddress MemoryDataAddressRoute.
From NutFixed Require Import ForwardNodes MemoryPayloadAddress.
From NutFixed Require Import MemoryPayloadBlend.
From NutFixed Require Import MemoryPayloadPhysical MemoryPayloadDestination.
From NutFixed Require Import MemoryPayloadRepack.
From NutFixed Require Import MemoryPayloadCandidate.
From NutFixed Require Import MemoryPayloadHeight MemoryPayloadFlags MemoryPayloadOctet.
From NutFixed Require Import MemoryPayloadLeaves.
Module MemoryPayloadProceed.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.CSRRead MemoryDataAddressReference.MemoryDataAddressReference MemoryPayloadBlend
 MemoryPayloadDestination MemoryPayloadCandidate MemoryPayloadPhysical MemoryPayloadFlags MemoryPayloadOctet
 MemoryPayloadLeaves.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Definition steps s (last:bool):=
 let first:=through (Store.acc 11608%num s) in
 if last then first && through (Store.acc 11607%num s) else first.
Definition control (last:bool) r:=off r (if last then 162%num else 166%num).
Definition controls last:=map (control last) (st++ld).
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem branch_value r last:List.In r (st++ld) ->
 enabled s (control last r)=steps s last.
Proof.
 move=> In.
 have /andP[A /andP[B D]]:=N.all_list_member _ _ _ _ MemoryPayloadLeaves.table In.
 have [_ VA]:=ForwardNodes.CSRRead.read snap _ _ A Logic.eq_refl.
 have Top:enabled s (off r 178%num)=true by rewrite /enabled VA.
 have Mid:=branch snap _ _ _ _ _ _ _ B.
 have Last:=branch snap _ _ _ _ _ _ _ D.
 have /andP[_ /andP[Y Z]]:=N.all_list_member _ _ _ _ MemoryPayloadFlags.table In.
 have [BY FY]:=decoded snap _ _ _ _ _ _ Y.
 have [BZ FZ]:=decoded snap _ _ _ _ _ _ Z.
 have [_ [Q1 Q0]]:=MemoryPayloadOctet.actual snap r In.
 rewrite /steps /control. case:last.
 - by rewrite Last /advance Mid /advance Top BY FY BZ FZ Q1 Q0 /through.
 by rewrite Mid /advance Top BZ FZ Q0 /through.
Qed.
Lemma cover last id rows:id \in map (control last) rows ->
 exists r,control last r=id /\ List.In r rows.
Proof.
 elim:rows=>[|q qs IH];first by [].
 cbn [map]. rewrite in_cons. move/orP=>[/eqP Eq|Rest].
 - exists q. split;first exact (Logic.eq_sym Eq). by left.
 have [k [E In]]:=IH Rest. exists k. split;first exact E. by right.
Qed.
Theorem blocked last:steps s last=false ->
 forall id,id \in controls last ->is_zero (Store.acc id s)=true.
Proof.
 move=> E id In.
 have [r [Key K]]:=cover last id (st++ld) In.
 rewrite -Key. have F:=branch_value r last K.
 rewrite E /enabled in F. by case:(is_zero _) in F |- *.
Qed.
End Runtime.
Print Assumptions blocked.
End MemoryPayloadProceed.
