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
From NutFixed Require Import RFPortJointPC PCPortReference CommitPCContract.
Module CSRPortPCResolved.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition pc:=CommitPCContract.CommitPCContract.pc_sign_extension39.
Definition head w:=pc (Store.acc 8319%num w).
(* The WBU pnpc input 8915 is invalidated. Use the live EX input. *)
Definition prediction (past:seq Store.t):=if past is x::_ then Store.acc 8406%num x else zeros 39.
Definition next w past:=pc (if is_zero (Store.acc 8559%num w) then prediction past else Store.acc 8561%num w).
Definition control u w past:=
 if is_zero (Store.acc 19315%num u) then
   if is_zero (Store.acc 19530%num u) then C.fit (Fuint 64) (Store.acc 19528%num u)=next w past
   else PCPortReference.PCPortReference.sequential (head w) u=next w past
 else C.fit (Fuint 64) (Store.acc 19314%num u)=next w past.
Fixpoint expected (xs:seq Store.t):option bits:=
 if xs is u::prior then
   if is_zero (Store.acc 10444%num u) then
      if is_zero (Store.acc 11610%num u) then expected prior
      else if prior is w::past then Some (next w past) else None
   else Some PCPortReference.PCPortReference.boot
 else None.
Definition follow (prior:seq Store.t):=
 if prior is w::_ then expected prior=Some (head w) else False.
Fixpoint earlier (xs:seq Store.t):Prop :=
 if xs is u::prior then
   if is_zero (Store.acc 10444%num u) then earlier prior /\
     (is_zero (Store.acc 11610%num u)=false ->
       follow prior /\ if prior is w::past then control u w past else False)
   else True
 else True.
Definition ordered prior:=earlier prior /\ follow prior.
Lemma pc_fit x:C.fit (Fuint 64) (pc x)=pc x.
Proof.
 unfold pc,CommitPCContract.CommitPCContract.pc_sign_extension39.
 exact (fit_idempotent _ _).
Qed.
Lemma stable xs:option_map (C.fit (Fuint 64)) (expected xs)=expected xs.
Proof.
 elim:xs=>[|u prior IH];first reflexivity. cbn [expected].
 case:(is_zero (Store.acc 10444%num u));last reflexivity.
 case:(is_zero (Store.acc 11610%num u));first exact IH.
 case:prior IH=>[|w past] _;first reflexivity.
 change (Some (C.fit (Fuint 64) (next w past))=Some (next w past)). by rewrite /next pc_fit.
Qed.
Theorem cursor xs:earlier xs -> RFJointPC.cursor xs=expected xs.
Proof.
 elim:xs=>[|u prior IH];first reflexivity.
 cbn [earlier RFJointPC.cursor expected].
 case:(is_zero (Store.acc 10444%num u));last by [].
 move=> [Past Local]. rewrite (IH Past).
 case Live:(is_zero (Store.acc 11610%num u)).
 - unfold PCPortReference.PCPortReference.retire. rewrite Live. exact (stable prior).
 have [Order Step]:=Local Live. destruct prior as [|w past];first contradiction.
 unfold follow in Order. rewrite Order.
 change (Some (PCPortReference.PCPortReference.retire (head w) u)=Some (next w past)).
 unfold PCPortReference.PCPortReference.retire. rewrite Live. unfold control in Step.
 case:(is_zero (Store.acc 19315%num u)) in Step |- *;
  [case:(is_zero (Store.acc 19530%num u)) in Step |- *|]; by rewrite Step.
Qed.
Print Assumptions cursor.
End CSRPortPCResolved.
