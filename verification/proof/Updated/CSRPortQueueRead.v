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
From NutUpdated Require Import PCPortQueue.
Module CSRPortQueueRead.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 PCPortQueue.PCPortQueue.
Inductive field := Instruction | Op | FunctionalUnit | Immediate | SrcKind | RfSrc.
Definition bits_of z := match z with Instruction=>64 | Op=>7 | FunctionalUnit=>3 | Immediate=>64 | SrcKind=>1 | RfSrc=>5 end.
Definition output z := match z with Instruction=>8978%num | Op=>8936%num | FunctionalUnit=>8937%num | Immediate=>8488%num | SrcKind=>8502%num | RfSrc=>8498%num end.
Definition alias_node z := match z with Instruction=>1293%num | Op=>1209%num | FunctionalUnit=>1211%num | Immediate=>1185%num | SrcKind=>1213%num | RfSrc=>1205%num end.
Definition route z := match z with Instruction=>[::16828;93908;102318] | Op=>[::16870;93950;102360] | FunctionalUnit=>[::16869;93949;102359] | Immediate=>[::93962;102372] | SrcKind=>[::93948;102358] | RfSrc=>[::93952;102362] end.
Definition positions z := match z with Instruction=>[::101314;101315;101316;101317;102201] | Op=>[::101146;101147;101148;101149;102159] | FunctionalUnit=>[::101150;101151;101152;101153;102160] | Immediate=>[::101098;101099;101100;101101;102147] | SrcKind=>[::101154;101155;101156;101157;102161] | RfSrc=>[::101138;101139;101140;101141;102157] end.
Definition regA z := match z with Instruction=>974%num | Op=>848%num | FunctionalUnit=>851%num | Immediate=>812%num | SrcKind=>854%num | RfSrc=>842%num end.
Definition regB z := match z with Instruction=>809%num | Op=>683%num | FunctionalUnit=>686%num | Immediate=>647%num | SrcKind=>689%num | RfSrc=>677%num end.
Definition regD z := match z with Instruction=>644%num | Op=>518%num | FunctionalUnit=>521%num | Immediate=>482%num | SrcKind=>524%num | RfSrc=>512%num end.
Definition regE z := match z with Instruction=>479%num | Op=>353%num | FunctionalUnit=>356%num | Immediate=>317%num | SrcKind=>359%num | RfSrc=>347%num end.
Definition base_node z := match z with Instruction=>2056%num | Op=>2182%num | FunctionalUnit=>2179%num | Immediate=>2218%num | SrcKind=>2176%num | RfSrc=>2188%num end.
Definition second z := match z with Instruction=>2055%num | Op=>2181%num | FunctionalUnit=>2178%num | Immediate=>2217%num | SrcKind=>2175%num | RfSrc=>2187%num end.
Definition third z := match z with Instruction=>2054%num | Op=>2180%num | FunctionalUnit=>2177%num | Immediate=>2216%num | SrcKind=>2174%num | RfSrc=>2186%num end.
Definition fourth z := match z with Instruction=>1466%num | Op=>1508%num | FunctionalUnit=>1507%num | Immediate=>1520%num | SrcKind=>1506%num | RfSrc=>1510%num end.
Definition lane z f := match f with A=>regA z|B=>regB z|D=>regD z|E=>regE z end.
Definition select_node out f l r := @Snode VarOrder.T out
 (@Emux VarOrder.T (cond f 312%num) (ref l) (ref r)).
Definition statements z :=
 [:: @Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 312%num) (ref (regA z)));
  select_node (second z) B (regB z) (base_node z);
  select_node (third z) D (regD z) (second z);
  select_node (fourth z) E (regE z) (third z);
  @Snode VarOrder.T (alias_node z) (ref (fourth z))].
Lemma locations z : CheckerWiring.select (positions z) = statements z.
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma bounds z : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma path z : chain S.table S.base CheckerWiring.regs (bits_of z) (output z) (alias_node z) (route z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma widths z f : check_wire S.table S.base (lane z f) (bits_of z).
Proof. destruct z,f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member z st : List.In st (statements z) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations z). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions z)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds z) M).
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma select_field z d k l r :
 List.In (select_node d k l r) (statements z) ->
 TE.vtyp l te = Fuint (bits_of z) -> TE.vtyp r te = Fuint (bits_of z) ->
 TE.vtyp d te = Fuint (bits_of z) /\
 Store.acc d s = C.fit (Fuint (bits_of z)) (if is_zero (C.value (cond k 312%num) s te) then Store.acc r s else Store.acc l s).
Proof.
 move=> M X Y. unfold select_node,ref in M. have [T V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ _ M)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr ref] in T,V.
 rewrite X Y in T,V. split; first by rewrite T maxnn.
 rewrite V ?Nat.max_id ?maxnn ?subnn ?zext0. by case:(is_zero _).
Qed.
Lemma joint f : Store.acc 312%num s = index f -> forall z,
 Store.acc (output z) s = C.fit (Fuint (bits_of z)) (Store.acc (lane z f) s).
Proof.
 move=> Pos z. have /andP[_ /andP[X _]]:=PCPortQueue.PCPortQueue.wires.
 have [T [word [Eval Eq]]] := S.nodes snap _ _ (member z
   (@Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 312%num) (ref (regA z)))) ltac:(by left)).
 have TA : TE.vtyp (regA z) te = Fuint (bits_of z) := wire snap _ _ (widths z A).
 cbn [L.type_of_fexpr ref] in T,Eq. rewrite TA in T,Eq.
 have [U J] := select_field z (second z) B (regB z) (base_node z) ltac:(right;by left) (wire snap _ _ (widths z B)) T.
 have [V K] := select_field z (third z) D (regD z) (second z) ltac:(do 2 right;by left) (wire snap _ _ (widths z D)) U.
 have [W M] := select_field z (fourth z) E (regE z) (third z) ltac:(do 3 right;by left) (wire snap _ _ (widths z E)) V.
 have [_ H] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member z
   (@Snode VarOrder.T (alias_node z) (ref (fourth z))) ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_ref in H. cbn [L.type_of_fexpr ref] in H. rewrite W in H.
 rewrite (path_value snap _ _ _ _ (path z)) H M K J !(equal_slot _ _ f (wire snap _ _ X) Pos).
 destruct f.
 - cbn [F.formal_value F.formal_value_at L.type_of_fexpr ref cond] in Eval.
   rewrite Pos (wire snap _ _ X) in Eval.
   change (Some (Store.acc (regA z) s)=Some word) in Eval.
   rewrite Eq -(Some_inj Eval). cbn [index lane]. by rewrite !fitted_twice.
 all: cbn [index lane]; by rewrite !fitted_twice.
Qed.
End Snapshot.
Print Assumptions joint.
End CSRPortQueueRead.
