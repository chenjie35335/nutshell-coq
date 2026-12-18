From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutFixed Require Import CSRPortData CSRPortALU CSRPortOpcode CSRPortIRQPolicy CSRPortIRQSlot
 CSRPortWritePolicy CSRPortIRQRoute CSRPortSatpMode CSRPortLegalBits CSRPortTargetEnable.
Module CSRPortIRQSource.
Import CSRPortData.CSRPortData CSRPortALU.CSRPortALU CSRPortIRQPolicy CSRPortIRQSlot.CSRPortIRQSlot
 CSRPortSatpMode.CSRPortSatpMode CSRPortLegalBits.CSRPortLegalBits.
Definition condition x y f :=
 forall b n k, target b y=Some (n,k) ->
 let old:=Store.acc (register b) x in let req:=CSRPortOpcode.CSRPortOpcode.drive f y in
 let cmd:=Access k req in
 if requests_write f y then
   permitted_source old cmd /\
   (n=384 -> data req <> norm old -> valid_mode (data req))
 else no_change old cmd.
Lemma translation b y k : target b y=Some (384,k) -> b=Translation.
Proof.
 destruct b;cbv beta iota zeta delta [target];
  repeat match goal with |- context[CSRPortWritePolicy.CSRPortWritePolicy.hit ?t ?n] =>
      case:(CSRPortWritePolicy.CSRPortWritePolicy.hit t n) end;try discriminate;reflexivity.
Qed.
Theorem recover x y f :
 valid_mode (Store.acc 76565%num x) -> condition x y f ->
 forall b n k, target b y=Some (n,k) ->
 CSRPortTargetEnable.CSRPortTargetEnable.writable_mode x f y n /\
 let old:=Store.acc (register b) x in let cmd:=Access k (CSRPortOpcode.CSRPortOpcode.drive f y) in
 if requests_write f y then permitted_source old cmd else no_change old cmd.
Proof.
 move=> Valid Rule b n k Target.
 have Safe:=Rule b n k Target.
 split.
 - move=> Sat. subst n. have B:=translation b y k Target. subst b.
   pose req:=CSRPortOpcode.CSRPortOpcode.drive f y.
   pose old:=Store.acc 76565%num x.
   change (valid_mode (data req)).
   case Request:(requests_write f y) in Safe.
   + have [_ Guard]:=Safe. case E:(data req==norm old).
     * rewrite (eqP E). exact (normal _ Valid).
     * apply (Guard Logic.eq_refl). move=> Eq. change (data req=norm old) in Eq.
       by rewrite Eq eqxx in E.
   + have Silent:unchanged (norm old) req:=proj1 Safe.
     rewrite (unchanged_data old req Silent). exact (normal _ Valid).
 - case Request:(requests_write f y) in Safe |- *;[exact (proj1 Safe)|exact Safe].
Qed.
Print Assumptions recover.
End CSRPortIRQSource.
