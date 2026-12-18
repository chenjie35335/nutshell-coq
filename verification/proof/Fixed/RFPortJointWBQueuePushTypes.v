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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
Module RFPortJointWBQueuePushTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (2909%num); (3343%num); (839%num); (674%num); (509%num); (344%num); (2907%num);
 (3342%num); (836%num); (671%num); (506%num); (341%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_101770; lo_module_0_stmt_101990; lo_module_0_stmt_100619; lo_module_0_stmt_99887; lo_module_0_stmt_100122; lo_module_0_stmt_100123; lo_module_0_stmt_100352;
 lo_module_0_stmt_100620; lo_module_0_stmt_100849; lo_module_0_stmt_101071; lo_module_0_stmt_101825; lo_module_0_stmt_102045; lo_module_0_stmt_100124; lo_module_0_stmt_100353;
 lo_module_0_stmt_100621; lo_module_0_stmt_100850; lo_module_0_stmt_101072; lo_module_0_stmt_101880; lo_module_0_stmt_102100; lo_module_0_stmt_100125; lo_module_0_stmt_100354;
 lo_module_0_stmt_100622; lo_module_0_stmt_100851; lo_module_0_stmt_101073; lo_module_0_stmt_101935; lo_module_0_stmt_102155; lo_module_0_stmt_100126; lo_module_0_stmt_100355;
 lo_module_0_stmt_100623; lo_module_0_stmt_100852; lo_module_0_stmt_101074; lo_module_0_stmt_101771; lo_module_0_stmt_101991; lo_module_0_stmt_100624; lo_module_0_stmt_99888;
 lo_module_0_stmt_100127; lo_module_0_stmt_100128; lo_module_0_stmt_100356; lo_module_0_stmt_100625; lo_module_0_stmt_100853; lo_module_0_stmt_101075; lo_module_0_stmt_101826;
 lo_module_0_stmt_102046; lo_module_0_stmt_100129; lo_module_0_stmt_100357; lo_module_0_stmt_100626; lo_module_0_stmt_100854; lo_module_0_stmt_101076; lo_module_0_stmt_101881;
 lo_module_0_stmt_102101; lo_module_0_stmt_100130; lo_module_0_stmt_100358; lo_module_0_stmt_100627; lo_module_0_stmt_100855; lo_module_0_stmt_101077; lo_module_0_stmt_101936;
 lo_module_0_stmt_102156; lo_module_0_stmt_100131; lo_module_0_stmt_100359; lo_module_0_stmt_100628; lo_module_0_stmt_100856; lo_module_0_stmt_101078].
Definition positions : seq nat := [::
 101770; 101990; 100619; 99887; 100122; 100123; 100352;
 100620; 100849; 101071; 101825; 102045; 100124; 100353;
 100621; 100850; 101072; 101880; 102100; 100125; 100354;
 100622; 100851; 101073; 101935; 102155; 100126; 100355;
 100623; 100852; 101074; 101771; 101991; 100624; 99888;
 100127; 100128; 100356; 100625; 100853; 101075; 101826;
 102046; 100129; 100357; 100626; 100854; 101076; 101881;
 102101; 100130; 100358; 100627; 100855; 101077; 101936;
 102156; 100131; 100359; 100628; 100856; 101078].
Definition required : seq (VarOrder.T * nat) := [::
 ((838%num),1); ((837%num),1); ((2265%num),1); ((2528%num),1); ((2908%num),1); ((2527%num),1); ((3041%num),1);
 ((3241%num),1); ((3242%num),1); ((3343%num),1); ((2909%num),1); ((839%num),1); ((673%num),1); ((672%num),1);
 ((2264%num),1); ((2526%num),1); ((2525%num),1); ((3040%num),1); ((674%num),1); ((508%num),1); ((507%num),1);
 ((2263%num),1); ((2524%num),1); ((2523%num),1); ((3039%num),1); ((509%num),1); ((343%num),1); ((342%num),1);
 ((2262%num),1); ((2522%num),1); ((2521%num),1); ((3038%num),1); ((344%num),1); ((835%num),5); ((834%num),5);
 ((2261%num),5); ((2520%num),5); ((2906%num),5); ((2519%num),5); ((3037%num),5); ((3239%num),5); ((3240%num),5);
 ((3342%num),5); ((2907%num),5); ((836%num),5); ((670%num),5); ((669%num),5); ((2260%num),5); ((2518%num),5);
 ((2517%num),5); ((3036%num),5); ((671%num),5); ((505%num),5); ((504%num),5); ((2259%num),5); ((2516%num),5);
 ((2515%num),5); ((3035%num),5); ((506%num),5); ((340%num),5); ((339%num),5); ((2258%num),5); ((2514%num),5);
 ((2513%num),5); ((3034%num),5); ((341%num),5)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
End RFPortJointWBQueuePushTypes.
