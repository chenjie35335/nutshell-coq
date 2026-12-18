From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring
 TLBExecution ActualEdgeSnapshot ForwardNodes RFPortJointZeroPath
 TLBAddressQueuePorts TLBAddressQueueMemory TLBPairedQueue TLBReadMuxGeneral TLBPTERead.
From NutFixed Require Import MemoryPayloadKeep MemoryPayloadOccupancy.
Module MemoryPayloadPull.
Import TLBAddressQueueMemory.TLBAddressQueueMemory
 CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero
 MemoryPayloadKeep MemoryPayloadOccupancy.
Local Notation path:= (CheckerWiring.chain S.table S.base CheckerWiring.regs 1).
Definition request l:=match l with Level0=>13834%num|Level1=>13831%num|Level2=>13828%num end.
Definition route l b m e g h p q a z:=
 [&& path (reset l) 2%num [::p;92389;93048;94129;102334],
 hit (deq l) (ref (fed l)), hit (fed l) (gate (ref b) blank (ref m)),
 hit m (bin Band (ref e) (ref z)),
 path e g [::q], hit g (bin Bor (ref h) (ref 10663%num)),
 check_wire S.table S.base h 1 & path h (request l) a].
Definition row l:=match l with
|Level0=>route l 10906%num 10916%num 10136%num 10135%num 10100%num 92368 92373 [::90179;88497] 10894%num
|Level1=>route l 10835%num 10845%num 10127%num 10126%num 10097%num 92375 92380 [::90182;88500] 10823%num
|Level2=>route l 10764%num 10774%num 10118%num 10117%num 10094%num 92382 92387 [::90185;88503] 10752%num end.
Lemma checked l:row l.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma common:
 [&& hit 10663%num (bin Band (ref 9943%num) (ref 10709%num)),
 hit 10709%num (bin Bor (ref 9942%num) (ref 10710%num)),
 hit 10710%num (bin (Bcomp Beq) (ref 9959%num) blank),
 hit 9959%num (bin Band (ref 9943%num) (num 1 [::true])),
 check_wire S.table S.base 9943%num 1,check_wire S.table S.base 9942%num 1,
 path 9943%num 8990%num [::92390;93049] & path 9942%num 9063%num [::92391;93322]].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Local Notation cold:=RFJointZeroPath.cold.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma flush:
 TE.vtyp 10663%num te=Fuint 1 /\
 (cold s 8990%num \/ cold s 9063%num -> Store.acc 10663%num s=[::false]).
Proof.
 have /andP[A /andP[B /andP[D /andP[E /andP[U /andP[V /andP[P Q]]]]]]]:=common.
 have [TA VA]:=read snap _ _ A Logic.eq_refl.
 have [TB VB]:=read snap _ _ B Logic.eq_refl.
 have [TD VD]:=read snap _ _ D Logic.eq_refl.
 have [TE VE]:=read snap _ _ E Logic.eq_refl.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in VA.
 rewrite /bin /ref LoExpressionFacts.value_binary !value_ref in VB.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VD.
 rewrite /bin /ref LoExpressionFacts.value_binary value_ref value_literal in VE.
 cbn [bin ref blank num LoFirrtl.type_of_fexpr] in TA,TB,TD,TE,VA,VB,VD,VE.
 rewrite (wire snap _ _ U) in TE VE TA VA. rewrite TE in TD VD.
 rewrite (wire snap _ _ V) TD in TB VB. rewrite TB in TA VA.
 split;first exact TA.
 have [x X]:=MemoryPayloadKeep.bit (Store.acc 9943%num s)
   ltac:(by rewrite (CheckerWiring.path_value snap _ _ _ _ P) fit_uint_low size_low).
 have [y Y]:=MemoryPayloadKeep.bit (Store.acc 9942%num s)
   ltac:(by rewrite (CheckerWiring.path_value snap _ _ _ _ Q) fit_uint_low size_low).
 rewrite VA VB VD VE X Y.
 case=>H.
 - have L:cold s 9943%num by rewrite /RFJointZeroPath.cold (CheckerWiring.path_value snap _ _ _ _ P);exact (zero_fit _ _ H).
   unfold RFJointZeroPath.cold in L. rewrite X in L. by destruct x,y.
 have L:cold s 9942%num by rewrite /RFJointZeroPath.cold (CheckerWiring.path_value snap _ _ _ _ Q);exact (zero_fit _ _ H).
 unfold RFJointZeroPath.cold in L. rewrite Y in L. by destruct x,y.
Qed.
Lemma quiet l b m e g h p q a z:route l b m e g h p q a z ->
 cold s 2%num ->cold s (request l) -> (cold s 8990%num \/ cold s 9063%num) ->
 removed l s=false.
Proof.
 move=> /andP[R /andP[A /andP[B /andP[D /andP[P /andP[G /andP[W Q]]]]]]] Low Off Idle.
 have Reset:cold s (reset l).
 { rewrite /RFJointZeroPath.cold (CheckerWiring.path_value snap _ _ _ _ R). exact (zero_fit _ _ Low). }
 have [Ty Zero]:=flush.
 have L:Store.acc h s=[::false].
 { rewrite (CheckerWiring.path_value snap _ _ _ _ Q). apply idle_bit;first by rewrite fit_uint_low size_low.
   exact (zero_fit _ _ Off). }
 have M:cold s m.
 { have [_ Eq]:=read snap _ _ D Logic.eq_refl.
   rewrite /RFJointZeroPath.cold Eq /bin /ref LoExpressionFacts.value_binary value_ref.
   apply zero_fit. apply zero_band_left.
   have [_ Val]:=read snap _ _ G Logic.eq_refl.
   rewrite (CheckerWiring.path_value snap _ _ _ _ P) Val /bin /ref LoExpressionFacts.value_binary !value_ref.
   cbn [LoFirrtl.type_of_fexpr]. by rewrite (wire snap _ _ W) Ty L (Zero Idle). }
 have F:cold s (fed l).
 { have [_ Eq]:=read snap _ _ B Logic.eq_refl.
   rewrite /RFJointZeroPath.cold Eq. apply zero_fit. apply RFJointZeroPath.mux;first by [].
   move=> _. by rewrite value_ref. }
 have Out:=RFJointZeroPath.alias snap _ _ A F.
 unfold RFJointZeroPath.cold in Reset,Out. by rewrite /removed Reset Out.
Qed.
Theorem cause l:removed l s ->
 ~~is_zero (Store.acc 2%num s) || ~~is_zero (Store.acc (request l) s) ||
 (~~is_zero (Store.acc 8990%num s) && ~~is_zero (Store.acc 9063%num s)).
Proof.
 move=> On. apply/negPn/negP. rewrite !negb_or negb_and !negbK.
 move=> /andP[/andP[Low Off] /orP Idle].
 have E:=checked l. destruct l;have Bad:=quiet _ _ _ _ _ _ _ _ _ _ E Low Off Idle;by rewrite Bad in On.
Qed.
End Runtime.
Print Assumptions cause.
End MemoryPayloadPull.
