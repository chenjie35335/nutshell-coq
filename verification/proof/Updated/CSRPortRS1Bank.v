From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortZeroRead CSRPortRS1 RFPortReference.
Module CSRPortRS1Bank.
Import CheckerRows.CheckerRows RFPortReference.ReferenceLayout.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp lanes.
Definition bank (values:nat -> bits) s :=
 forall e, List.In e lanes -> low 64 (Store.acc (state_reg e) s) = values (index e).
Definition select (values:nat -> bits) x :=
 if to_nat x == 0 then zeros 64 else values (to_nat x).
Lemma entry_at i : 0 < i -> i < 32 -> exists e, List.In e lanes /\ index e = i.
Proof.
 move=> Pos Bound. have Mem:i \in iota 1 31 by rewrite mem_iota;apply/andP;split;[exact Pos|exact Bound].
 rewrite -indices in Mem.
 have Incl:List.In i (map index lanes).
 { move:Mem. generalize (map index lanes). elim=> [|a xs IH] //=.
   rewrite inE. case/orP=>[/eqP ->|H];[by left|right;exact (IH H)]. }
 apply List.in_map_iff in Incl. have [e [E H]]:=Incl. exists e. exact (conj H E).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem indexed (values:nat -> bits) :
 bank values s ->
 Store.acc 11599%num s = zeros 64 ->
 size (Store.acc 26367%num s) = 5 ->
 Store.acc 30773%num s = select values (Store.acc 26367%num s).
Proof.
 move=> Prior X0 W.
 have Enc:=from_nat_to_nat (Store.acc 26367%num s). rewrite W in Enc.
 have Bound:=to_nat_bounded (Store.acc 26367%num s). rewrite W in Bound.
 rewrite /select. case Zero:(to_nat (Store.acc 26367%num s)==0).
 - rewrite (eqP Zero) in Enc. exact (CSRPortZeroRead.CSRPortZeroRead.zero snap X0 (Logic.eq_sym Enc)).
 - have Pos:0 < to_nat (Store.acc 26367%num s) by rewrite lt0n Zero.
   have [e [Member Id]]:=entry_at _ Pos Bound.
   have Addr:Store.acc 26367%num s = from_nat 5 (index e) by rewrite Id.
   by rewrite (CSRPortRS1.CSRPortRS1.read snap e Member Addr) (Prior e Member) Id.
Qed.
End Runtime.
Print Assumptions indexed.
End CSRPortRS1Bank.
