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
From NutProof Require Import LoLegalPrefixState.
From NutUpdated Require Import TLBCanonical.
Module CSRPortFrontendGate.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma valid_wire : check_wire S.table S.base 81429%num 1 && check_wire S.table S.base 1343%num 1.
Proof. vm_compute;reflexivity. Qed.
Lemma reset_type : S.lookup 81428%num S.table = Some true.
Proof. vm_compute;reflexivity. Qed.
Lemma nodes : CheckerWiring.select [::15656;15657] = [::lo_module_0_stmt_15656;lo_module_0_stmt_15657].
Proof. vm_compute;reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) [::15656;15657].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module S.V.complete_types.
Lemma member st : List.In st [::lo_module_0_stmt_15656;lo_module_0_stmt_15657] -> List.In st lo_module_0_stmts.
Proof.
 rewrite -nodes. apply (selected_nth_member (@Sskip VarOrder.T) _ [::15656;15657]).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Lemma canonical : TE.vtyp 81429%num S.canonical = Fuint 1.
Proof.
 have /andP[/andP[/eqP Absent /eqP Ty] _]:=valid_wire.
 unfold S.table in Absent. have [Frame _]:=S.scan_absent 81429%num lo_module_0_stmts (S.M.empty bool) Absent.
 unfold S.canonical. by rewrite (X0TypeEnvironment.complete_types_frame _ _ Frame).
Qed.
Lemma reset {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 Store.acc 1343%num (C.current_values state) = [::false] ->
 Store.acc 81428%num (C.current_values state) = [::true].
Proof.
 move=> Clear. have /andP[_ /andP[/eqP Absent /eqP Ty]]:=valid_wire.
 have ResetType:=Logic.eq_trans (S.frame snap _ Absent) Ty.
 have [T A]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_15656 ltac:(by left))) Logic.eq_refl.
 have [_ B]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member lo_module_0_stmt_15657 ltac:(right;by left))) Logic.eq_refl.
 cbn [L.type_of_fexpr] in T. rewrite ResetType in T.
 change (Store.acc 81952%num (C.current_values state) =
    C.fit (L.type_of_fexpr (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 1343%num)) te)
      (C.value (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T 1343%num)) (C.current_values state) te)) in A.
 change (Store.acc 81952%num (C.current_values state) = C.fit (Fuint (sizeof_fgtyp (TE.vtyp 1343%num te))) (Store.acc 1343%num (C.current_values state))) in A. rewrite ResetType Clear in A.
 rewrite value_binary value_ref value_literal in B. cbn [L.type_of_fexpr] in B.
 rewrite T A in B. exact B.
Qed.
Lemma enabled choices phase state :
 Store.acc 81429%num (C.current_values state)=[::true] ->
 Store.acc 81428%num (C.current_values state)=[::true] ->
 P.expr_true choices phase [::] (F.PropertyEnable 90) lo_module_0_ports lo_module_0_stmts lo_assume_90_enable state.
Proof.
 move=> Valid Reset.
 have V:=canonical. have G:=S.predicate_type _ reset_type.
 unfold P.expr_true. fold S.base S.canonical. split.
 - change (L.type_of_fexpr lo_assume_90_enable S.canonical=Fuint 1).
   cbv beta iota zeta delta [lo_assume_90_enable L.type_of_fexpr]. rewrite V G. reflexivity.
 - rewrite (F.invalid_free_value lo_assume_90_enable choices phase [::] (F.PropertyEnable 90)
      (C.current_values state) S.canonical Logic.eq_refl).
   unfold lo_assume_90_enable. rewrite !value_binary.
   cbv beta iota zeta delta [L.type_of_fexpr]. rewrite V G.
   change (Some (L.ebinop_op Band (Fuint 1) (Fuint 1)
     (L.ebinop_op Band (Fuint 1) (Fuint 1)
       (L.ebinop_op Band (Fuint 1) (Fuint 1) [::true] (Store.acc 81429%num (C.current_values state)))
       (Store.acc 81428%num (C.current_values state))) [::true])=Some [::true]).
   rewrite Valid Reset. reflexivity.
Qed.
Theorem predicate choices inputs initial prefix suffix states phase state te
 (snap:S.snapshot choices phase states state te) :
 ProtocolRun.initial_run choices inputs initial -> lo_assumptions_along choices inputs ->
 samples inputs = cat prefix suffix -> 0 < size prefix ->
 ProtocolRun.execute choices initial prefix states ->
 Store.acc 81429%num (C.current_values state)=[::true] ->
 Store.acc 1343%num (C.current_values state)=[::false] ->
 Store.acc 81427%num (C.current_values state)=[::true].
Proof.
 move=> Init Along Whole Pos Execute Valid Reset.
 have Count:size (samples inputs) = R.input_count inputs by rewrite /samples size_map size_iota.
 have Bound:size prefix <= R.input_count inputs by rewrite -Count Whole mathcomp.ssreflect.seq.size_cat leq_addr.
 have Take:take (size prefix) (samples inputs)=prefix.
 { rewrite Whole. apply take_size_cat. reflexivity. }
 have Run:ProtocolRun.execute choices initial (take (size prefix) (samples inputs)) states by rewrite Take.
 have Holds:=LoLegalPrefixState.LoLegalPrefixState.assumptions_at_actual_prefix choices (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts inputs (lo_all_assumptions choices) initial (size prefix) states
   nutcore_top_lookup Along Init Pos Bound Run.
 have Local:=P.all_instances_at_root _ _ _ _ _ _ _ _ _ _ _ Holds nutcore_top_lookup (S.root snap).
 have [_ Value]:=Local (enabled choices _ state Valid (reset snap Reset)).
 change (Some (Store.acc 81427%num (C.current_values state))=Some [::true]) in Value.
 exact (Some_inj Value).
Qed.
Print Assumptions predicate.
End CSRPortFrontendGate.
