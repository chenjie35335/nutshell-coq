From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution
 CSRPortIFUCacheStateRegister CSRPortIFUCacheStateBits CSRPortIFUCacheStateCone CSRPortIFUCacheStep.
From NutFixed Require Import CheckerWiring CSRPortIFUTags CSRPortIFUTagStep CSRPortIFUCacheRequestOrigin CSRPortIFUCacheResponseState.
From NutFixed Require Import CSRPortIFUTagHistory.
From NutFixed Require Import CSRPortIFURenew CSRPortIFUValidCell CSRPortIFUControl CSRPortIFUClean CSRPortPCFIFO.
From NutFixed Require Import CSRPortIFURelayPath.
Module CSRPortIFUGap.
Import ActualFlatEdgeView ActualRegisterLane CSRPortIFUCacheRequestOrigin.CSRPortIFUCacheRequestOrigin
 CSRPortIFURelayPath.CSRPortIFURelayPath CSRPortIFUControl.CSRPortIFUControl CSRPortPCFIFO.CSRPortPCFIFO.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Section Prefix.
Variables (choices:F.invalid_choices) (start:C.circuit_state).
Definition sent (xs:seq C.sample) (tag:bits) :=
 exists pref i rest before after (v:edge_view choices (F.Cycle (size pref)) before i after),
 xs=pref++i::rest /\ ProtocolRun.execute choices start pref before /\
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before i false=Some after /\
 clear (lane_store v)=false /\ issued (lane_store v)=true /\ tag=feed (lane_store v).
Lemma extend xs tag sample:sent xs tag ->sent (rcons xs sample) tag.
Proof.
 move=> [p [i [suffix [prev [after [v [Eq Facts]]]]]]].
 exists p,i,(rcons suffix sample),prev,after,v. split;last exact Facts.
 by rewrite Eq rcons_cat.
Qed.
Definition crossing (scope:seq C.sample) :=
 exists pref i j suffix before after final
 (v:edge_view choices (F.Cycle (size pref)) before i after)
 (w:edge_view choices (F.Cycle (size (rcons pref i))) after j final),
 scope=pref++i::j::suffix /\ ProtocolRun.execute choices start pref before /\
 R.eval_module choices (F.Cycle (size pref)) 1 [::lo_module_0] 0%num [::] before i false=Some after /\
 R.eval_module choices (F.Cycle (size (rcons pref i))) 1 [::lo_module_0] 0%num [::] after j false=Some final /\
 is_zero (Store.acc 205%num (lane_store v))=true /\
 clear (lane_store v)=false /\ clear (lane_store w)=false /\
 lsb (Store.acc 5709%num (lane_store v))=true /\
 is_zero (Store.acc 5865%num (lane_store v))=true /\
 is_zero (Store.acc 5851%num (lane_store v))=false /\ translated (lane_store w).
Lemma longer scope sample:crossing scope ->crossing (rcons scope sample).
Proof.
 move=> [p [i [j [rest [a [b [c [v [w [Eq Facts]]]]]]]]]].
 exists p,i,j,(rcons rest sample),a,b,c,v,w. split;last exact Facts.
 by rewrite Eq rcons_cat.
Qed.
Theorem relay xs tag: path choices start xs tag ->
 forall before sample final (w:edge_view choices (F.Cycle (size xs)) before sample final),
 ProtocolRun.execute choices start xs before ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before sample false=Some final ->
 clear (lane_store w)=false -> translated (lane_store w) -> sent xs tag \/ crossing (rcons xs sample).
Proof.
 move=> P.
 induction P as [p i s0 s1 v Tr Ev Warm Clear M Live Hit|p i s0 s1 v word P IH Tr Ev Warm Clear Old Keep Avoid];
   move=> before j final w Prev Step Clean Mode.
 - left. exists p,i,[::],s0,s1,v. split;first by rewrite cats1.
   exact (conj Tr (conj Ev (conj Clear (conj Hit Logic.eq_refl)))).
 - case Select:(is_zero (Store.acc 5851%num (lane_store v))).
   + have Off:is_zero (Store.acc 5860%num (lane_store v))=true.
     { case Hit:(is_zero (Store.acc 5860%num (lane_store v)));first reflexivity.
       exfalso. exact (Avoid Hit Select). }
     rewrite /forward Off.
     have [Ok|Gap]:=IH _ _ _ v Tr Ev Clear Select;last exact (or_intror (longer _ _ Gap)).
     left. exact (extend _ _ _ Ok).
   + right.
     have [mid [Earlier Link]]:=ProtocolRun.split_last _ _ _ _ _ Prev.
     unfold ProtocolRun.execute in Tr,Earlier. rewrite Tr in Earlier. injection Earlier as Eq. subst mid.
     rewrite Ev in Link. injection Link as Eq. subst before.
     exists p,i,j,[::],s0,s1,final,v,w. split;first by rewrite -!cats1 -catA.
     exact (conj Tr (conj Ev (conj Step (conj Warm (conj Clear (conj Clean
       (conj Old (conj Keep (conj Select Mode))))))))).
Qed.
End Prefix.
Print Assumptions relay.
End CSRPortIFUGap.
