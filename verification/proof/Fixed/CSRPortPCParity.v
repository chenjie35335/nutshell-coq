From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortModeTime CSRPortParity PCPortCursor PCPortReference PCPortRegisters RFPortJointPC.
Module CSRPortPCParity.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortModeTime.CSRPortModeTime PCPortReference.PCPortReference
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition transfers s:=
 active s 11610%num=true ->
 (active s 19315%num=false -> active s 19530%num=false -> lsb (Store.acc 19528%num s)=false) /\
 (active s 19315%num=true -> lsb (Store.acc 19314%num s)=false).
Definition source (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=transfers y.
Definition result_bit (_:C.circuit_state) (_:seq C.sample) (_ _ _:C.circuit_state) (_ y:Store.t):=
 lsb (Store.acc 11601%num y)=false.
Lemma fit a:lsb (C.fit (Fuint 64) a)=lsb a.
Proof. rewrite fit_uint_low. case:a=>[|x xs];[by rewrite low_nil|by rewrite low_cons]. Qed.
Lemma sequential_bit a y : lsb a=false -> lsb (sequential a y)=false.
Proof.
 move=> Even. have E:lsb (C.fit (Fuint 64) a)=lsb (inc y) by rewrite fit Even /inc;case:(is_zero _).
 have Z:=CSRPortParity.CSRPortParity.even _ _ E. rewrite -(@low_as_extract 1 _ Logic.eq_refl) in Z.
 change (low 1 (sequential a y)=[::false]) in Z.
 move:Z. case:(sequential a y)=>[|[|] l];try reflexivity. by rewrite low_cons.
Qed.
Lemma step_bit a s:Store.acc 10430%num s=[::false] -> lsb a=false ->
 transfers s -> lsb (step a s)=false.
Proof.
 move=> No Even T. rewrite /step No. case:(is_zero (Store.acc 10444%num s));last reflexivity.
 change (lsb (retire a s)=false). unfold retire.
 case On:(is_zero (Store.acc 11610%num s));first by rewrite fit.
 have [Branch Fault]:=T ltac:(by rewrite /active On).
 case Raised:(is_zero (Store.acc 19315%num s));last (rewrite fit;apply Fault;by rewrite /active Raised).
 case Jump:(is_zero (Store.acc 19530%num s));last exact (sequential_bit _ _ Even).
 rewrite fit. apply Branch;by rewrite /active ?Raised ?Jump.
Qed.
Lemma pass {choices p q older i a j b}
 (v:edge_view choices p older i a) (w:edge_view choices q a j b) :
 lsb (Store.acc 11601%num (lane_store v))=false -> transfers (lane_store v) ->
 lsb (Store.acc 11601%num (lane_store w))=false.
Proof.
 have Carry: Store.acc 11601%num (lane_store w)=Store.acc 11601%num (C.next_registers (view_state v)):=
   PCPortRegisters.PCPortRegisters.carry w PCPortRegisters.PCPortRegisters.Arch _ (view_root v).
 rewrite Carry (next v). exact (step_bit _ _ (PCPortCursor.PCPortCursor.no_sync (PCPortRegisters.PCPortRegisters.snap v))).
Qed.
Theorem walk choices inputs result : generated_lo_run choices inputs=Some result ->
 windows choices inputs source -> windows choices inputs result_bit.
Proof.
 move=> Run Targets start xs. elim/last_ind: xs=>[|xs h IH].
 - move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   change (Some start=Some older) in Trace. have Eq:=Some_inj Trace. subst older.
   have [Idle _]:=startup v w u _ Init EX Mid.
   have Hi:=proj2 (sampled v [::] _ Run Split EX).
   have Reset:is_zero (Store.acc 10444%num (lane_store v))=false:=negbTE Hi.
   apply (pass w u).
   + have Carry: Store.acc 11601%num (lane_store w)=Store.acc 11601%num (C.next_registers (view_state v)):=
       PCPortRegisters.PCPortRegisters.carry w PCPortRegisters.PCPortRegisters.Arch _ (view_root v).
     by rewrite Carry (next v) /step Reset.
   move=> On. by rewrite Idle in On.
 - rewrite !size_rcons.
   move=> i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
   unfold ProtocolRun.execute in Trace. rewrite -cats1 R.execute_samples_append add0n in Trace.
   case Pre:(R.execute_samples choices 0 [::lo_module_0] 0%num xs start)=>[before|] in Trace;last discriminate.
   cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before h false)=>[next|] in Trace;last discriminate.
   change (Some next=Some older) in Trace. have Eq:=Some_inj Trace. subst next.
   have [p _]:=successful_edge_view _ _ _ _ _ Ev.
   have Was:samples inputs=cat xs (h::i0::i1::i2::rest).
   { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
   have Bit:=IH h i0 i1 (i2::rest) before older s0 s1 p v w Init Was Pre Ev EX Mid.
   have X:=Targets _ _ _ _ _ _ _ _ _ _ p v w Init Was Pre Ev EX Mid.
   exact (pass w u Bit X).
Qed.
Lemma current {choices p older i a} (u:edge_view choices p older i a):
 lsb (Store.acc 11601%num (lane_store u))=false -> lsb (Store.acc 19147%num (lane_store u))=false.
Proof.
 unfold lane_store. by rewrite (path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ RFJointPC.ref_path) fit.
Qed.
Print Assumptions walk.
Print Assumptions current.
End CSRPortPCParity.
