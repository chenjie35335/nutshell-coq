From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 RFPortJointSignature RFPortJointSignatureMask RFPortJointWBMatch RFPortLoadHistoryPattern
 CSRPortPriority CSRPortDecoderPaths CSRPortDecoderTable CSRPortDecoderFault
 CSRPortQueueRead CSRPortQueuePush CSRPortDecoderOverride CSRPortInverseOverride CSRPortInverseTable
 MemoryLaneDecode MemoryDataSizes MemoryWidthReference.
Module MemoryWidthMatch.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderTable.CSRPortDecoderTable
 CSRPortDecoderFault.CSRPortDecoderFault CSRPortDecoderOverride.CSRPortDecoderOverride.
Import RFJointSignature RFJointSignatureMask MemoryDataSizes.MemoryDataSizes.
Definition lanes k:=match k with
 | Byte=>[::false;false] | Half=>[::true;false]
 | Word=>[::false;true] | Double=>[::true;true] end.
Definition mask64 k:=zext 32 (padded (pattern_bits k)).
Definition key k:=zext 32 (padded (literal k)).
Definition width_at p k:=
 match RFLoadPattern.evaluate (mask64 k) (key k) (bottom p Function) (program p Function) with
 | Some op=>Some (low 2 op,nth false (low 7 op) 3)
 | None=>None end.
Definition verifies p (load:bool) r:=
 (decode r \in MemoryLaneDecode.access) &&
 all (fun k=>(gate k!=decode r) || (width_at p k==Some (lanes (kind_of r),~~load))) MemoryLaneDecode.relevant.
Lemma cert p load:all (verifies p load) (MemoryWidthReference.opcode load).
Proof. destruct p,load;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp
 MemoryLaneDecode.access MemoryLaneDecode.relevant program bottom.
Lemma chosen xs s kind:
 selected xs s=Some kind ->
 exists r,List.In r xs /\ is_zero (Store.acc (decode r) s)=false /\ kind_of r=kind.
Proof.
 elim:xs=>[|r tail IH];first discriminate.
 cbn [selected]. case On:(is_zero (Store.acc (decode r) s)).
 - move=> E. have [j [In Rest]]:=IH E. exists j. split;[by right|exact Rest].
 move=> E. exists r. split;first by left. exact (conj On (Some_inj E)).
Qed.
Lemma function_root p:CSRPortPriority.CSRPortPriority.root (bottom p Function) (program p Function)=fbase p.
Proof. exact (CSRPortInverseTable.CSRPortInverseTable.function_at p). Qed.
Section Source.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem base p load {c ph ss st t} (ref_snap:S.snapshot c ph ss st t) kind:
 selected (MemoryWidthReference.opcode load) (C.current_values st)=Some kind ->
 Store.acc 19145%num (C.current_values st)=low 32 (Store.acc (src p) s) ->
 (low 2 (Store.acc (fbase p) s),nth false (low 7 (Store.acc (fbase p) s)) 3)=(lanes kind,~~load).
Proof.
 move=> D Word. have [r [In [On Kind]]]:=chosen _ _ _ D.
 have /andP[A Good]:=N.all_list_member _ _ _ _ (cert p load) In.
 have [k [Member [Eq Match]]]:=MemoryLaneDecode.decoded ref_snap (decode r) ltac:(rewrite mem_cat A;reflexivity) On.
 have V:=N.all_list_member _ _ _ _ Good Member.
 rewrite Eq eqxx /= in V. move/eqP:V=>V.
 unfold width_at in V.
 case R:(RFLoadPattern.evaluate (mask64 k) (key k) (bottom p Function) (program p Function))=>[bits|] in V;last discriminate.
 have /andP[/eqP W _]:=N.all_list_member _ _ _ _ (proj1 (proj2 MemoryLaneDecode.certificate)) Member.
 rewrite Word in Match.
 have M:key k=low 64 (andB (Store.acc (src p) s) (mask64 k)):=RFJointWBMatch.lift _ _ _ W (eqP Match).
 have Len:size (mask64 k)=64 by rewrite /mask64 size_zext W.
 have E:CSRPortPriority.CSRPortPriority.equations choices phase s te (src p) (bottom p Function) (program p Function).
 { move=> d e I. exact (S.nodes snap _ _ (CSRPortDecoderTable.CSRPortDecoderTable.member _ _ _ I)). }
 have Sel:=RFLoadPattern.priority _ Len choices phase _ te (src p) (bottom p Function)
   (wire snap _ _ (wires p)) (program p Function) _ _ E M R.
 rewrite function_root in Sel. rewrite Sel -Kind. exact (Some_inj V).
Qed.
(* The same control tree used for no-atom exclusion also fixes both
   exception overrides when the selected functional unit is the LSU. *)
Import CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderOverride.CSRPortDecoderOverride.
Lemma lsu p:
 C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 1 ->
 C.fit (Fuint 7) (decoded Op p s)=low 7 (Store.acc (fbase p) s).
Proof.
 move=> OpUnit.
 have TK : TE.vtyp (kbase p) te = Fuint 4 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TU : TE.vtyp (ubase p) te = Fuint 3 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TF : TE.vtyp (fbase p) te = Fuint 7 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have TA : TE.vtyp (alt p) te = Fuint 7 by destruct p;apply (CSRPortDecoderPaths.CSRPortDecoderPaths.widths snap);reflexivity.
 have [T0 E0] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (kind p) (@Emux VarOrder.T (ref (kctl p)) zero (ref (kbase p)))) ltac:(by left))) Logic.eq_refl.
 have [T1 E1] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (unit p) (@Emux VarOrder.T (ref (uctl p)) (@Econst VarOrder.T (Fuint 2) [::true;true]) (ref (ubase p)))) ltac:(do 1 right;by left))) Logic.eq_refl.
 have [T2 E2] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (tmp p) (@Emux VarOrder.T (ref (fctl p)) zero (ref (fbase p)))) ltac:(do 2 right;by left))) Logic.eq_refl.
 have [T3 E3] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (alu p) (@Eprim_binop VarOrder.T (Bcomp Beq) (ref (unit p)) zero)) ltac:(do 3 right;by left))) Logic.eq_refl.
 have [T4 E4] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member p (@Snode VarOrder.T (function p) (@Emux VarOrder.T (ref (alu p)) (ref (alt p)) (ref (tmp p)))) ltac:(do 4 right;by left))) Logic.eq_refl.
 unfold ref,zero in E0,E2,E3. unfold ref in E1,E4.
 rewrite value_mux !value_ref value_literal in E0.
 rewrite value_mux !value_ref value_literal in E1.
 rewrite value_mux !value_ref value_literal in E2.
 rewrite value_binary value_ref value_literal in E3.
 rewrite value_mux !value_ref in E4.
 cbn [L.type_of_fexpr ref zero] in T1,T2,E0,E1,E2,E3,E4.
 rewrite TU in T1,E1. rewrite TF in T2,E2. rewrite TK in E0.
 rewrite T1 in E3. rewrite TA T2 in E4.
 change (Store.acc (unit p) s = C.fit (Fuint 3)
  (if ~~is_zero (Store.acc (uctl p) s) then [::true;true;false] else zext 0 (Store.acc (ubase p) s))) in E1.
 change (Store.acc (kind p) s = C.fit (Fuint 4)
  (if ~~is_zero (Store.acc (kctl p) s) then zeros 4 else zext 0 (Store.acc (kbase p) s))) in E0.
 change (Store.acc (tmp p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (fctl p) s) then zeros 7 else zext 0 (Store.acc (fbase p) s))) in E2.
 change (Store.acc (function p) s = C.fit (Fuint 7)
  (if ~~is_zero (Store.acc (alu p) s) then zext 0 (Store.acc (alt p) s) else zext 0 (Store.acc (tmp p) s))) in E4.
 have Unit:Store.acc (unit p) s = from_nat 3 1.
 { rewrite (unit_value snap) in OpUnit.
   change (C.fit (Fuint 3) (C.fit (Fuint 3) (Store.acc (unit p) s)) = from_nat 3 1) in OpUnit.
   rewrite E1 !fitted_twice in OpUnit. exact (Logic.eq_trans E1 OpUnit). }
 rewrite Unit in E3. change (Store.acc (alu p) s = [::false]) in E3.

 have Sync:is_zero (Store.acc (uctl p) s)=true.
 { case Guard:(is_zero (Store.acc (uctl p) s));first reflexivity.
   rewrite E1 Guard in Unit. discriminate Unit. }
 have Normal:is_zero (Store.acc (fctl p) s)=true.
 { change (is_zero (Store.acc (CSRPortDecoderFault.CSRPortDecoderFault.fflag p) s)=true).
   rewrite -(CSRPortInverseOverride.CSRPortInverseOverride.twins snap p). exact Sync. }
 rewrite (function_value snap) E4 E3 E2 Normal.
 change ((C.fit (Fuint 7) (C.fit (Fuint 7) (C.fit (Fuint 7)
  (zext 0 (C.fit (Fuint 7) (zext 0 (Store.acc (fbase p) s)))))))=low 7 (Store.acc (fbase p) s)).
 by rewrite !zext0 !fit_idempotent fit_uint_low.
Qed.
Theorem matches p load {c ph ss st t} (ref_snap:S.snapshot c ph ss st t) kind:
 selected (MemoryWidthReference.opcode load) (C.current_values st)=Some kind ->
 Store.acc 19145%num (C.current_values st)=low 32 (Store.acc (src p) s) ->
 C.fit (Fuint 3) (decoded FunctionalUnit p s)=from_nat 3 1 ->
 low 2 (C.fit (Fuint 7) (decoded Op p s))=lanes kind /\
 nth false (C.fit (Fuint 7) (decoded Op p s)) 3= ~~load.
Proof.
 move=> D Word Unit. rewrite (lsu p Unit) (low_low _ (Logic.eq_refl true:2<=7)).
 have K:=base p load ref_snap _ D Word. split;[exact (f_equal fst K)|exact (f_equal snd K)].
Qed.
End Source.
Print Assumptions matches.
End MemoryWidthMatch.
