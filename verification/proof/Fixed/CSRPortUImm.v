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
Module CSRPortUImmTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334;
 lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352; lo_module_0_stmt_28357;
 lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392;
 lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426;
 lo_module_0_stmt_28434; lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484;
 lo_module_0_stmt_28492; lo_module_0_stmt_28500; lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524;
 lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533; lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540;
 lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548; lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563;
 lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588; lo_module_0_stmt_28593; lo_module_0_stmt_28598;
 lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28612;
 lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623;
 lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633;
 lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641;
 lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648;
 lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655;
 lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662;
 lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669;
 lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676;
 lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683;
 lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690;
 lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697;
 lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704;
 lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711;
 lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718;
 lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724; lo_module_0_stmt_28725;
 lo_module_0_stmt_28726].
Definition positions : seq nat := [::
 28322; 28324; 28326; 28328; 28330; 28332; 28334;
 28336; 28338; 28340; 28342; 28347; 28352; 28357;
 28362; 28367; 28372; 28377; 28382; 28387; 28392;
 28397; 28402; 28407; 28411; 28415; 28420; 28426;
 28434; 28442; 28446; 28457; 28466; 28480; 28484;
 28492; 28500; 28504; 28509; 28514; 28519; 28524;
 28529; 28531; 28533; 28535; 28537; 28538; 28540;
 28542; 28544; 28546; 28548; 28553; 28558; 28563;
 28568; 28573; 28578; 28583; 28588; 28593; 28598;
 28600; 28602; 28604; 28606; 28608; 28610; 28612;
 28614; 28616; 28617; 28618; 28619; 28621; 28623;
 28625; 28627; 28629; 28630; 28631; 28632; 28633;
 28634; 28635; 28637; 28638; 28639; 28640; 28641;
 28642; 28643; 28644; 28645; 28646; 28647; 28648;
 28649; 28650; 28651; 28652; 28653; 28654; 28655;
 28656; 28657; 28658; 28659; 28660; 28661; 28662;
 28663; 28664; 28665; 28666; 28667; 28668; 28669;
 28670; 28671; 28672; 28673; 28674; 28675; 28676;
 28677; 28678; 28679; 28680; 28681; 28682; 28683;
 28684; 28685; 28686; 28687; 28688; 28689; 28690;
 28691; 28692; 28693; 28694; 28695; 28696; 28697;
 28698; 28699; 28700; 28701; 28702; 28703; 28704;
 28705; 28706; 28707; 28708; 28709; 28710; 28711;
 28712; 28713; 28714; 28715; 28716; 28717; 28718;
 28719; 28720; 28721; 28722; 28723; 28724; 28725;
 28726].
Definition required : seq (VarOrder.T * nat) := [::
 ((73775%num),5); ((73776%num),5); ((73777%num),5); ((73778%num),5); ((73779%num),5); ((73780%num),5); ((73781%num),5);
 ((73782%num),5); ((73783%num),5); ((73784%num),5); ((73785%num),5); ((73786%num),5); ((73787%num),5); ((73788%num),5);
 ((73789%num),5); ((73790%num),5)].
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

End CSRPortUImmTypes.
From NutFixed Require Import CSRPortOwnerFlow CSRPortReferenceAddress DUTAdd64Cone.
Module CSRPortUImm.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData.
Module Width := CSRPortUImmTypes.
Module Flow := CSRPortOwnerFlow.CSRPortOwnerFlow.
Definition positions : seq nat := [::28726;28725;28724;28723;28322;28722;28324;28721;28326;28720;28328;28719;28330;28718;28332;28717;28334;28333;28331;28329;28327;28325;28323;28321].
Definition statements : seq C.stmt := [::lo_module_0_stmt_28726;lo_module_0_stmt_28725;lo_module_0_stmt_28724;lo_module_0_stmt_28723;lo_module_0_stmt_28322;lo_module_0_stmt_28722;lo_module_0_stmt_28324;lo_module_0_stmt_28721;lo_module_0_stmt_28326;lo_module_0_stmt_28720;lo_module_0_stmt_28328;lo_module_0_stmt_28719;lo_module_0_stmt_28330;lo_module_0_stmt_28718;lo_module_0_stmt_28332;lo_module_0_stmt_28717;lo_module_0_stmt_28334;lo_module_0_stmt_28333;lo_module_0_stmt_28331;lo_module_0_stmt_28329;lo_module_0_stmt_28327;lo_module_0_stmt_28325;lo_module_0_stmt_28323;lo_module_0_stmt_28321].
Lemma locations : CheckerWiring.select positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Addr := CSRPortReferenceAddress.CSRPortReferenceAddress.
Module Decode := CSRPortDecode.CSRPortDecode.
Lemma pick choices phase te s v c x y :
 N.final_node_equation choices phase [::] te s v (@Emux VarOrder.T (Eref c) (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint 5 -> TE.vtyp y te = Fuint 5 ->
 Store.acc v s = C.fit (Fuint 5) (if active s c then Store.acc x s else Store.acc y s).
Proof.
 move=> E X Y. have [_ V] := node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in V. rewrite X Y in V.
 change (Store.acc v s = C.fit (Fuint 5) (if active s c then zext 0 (Store.acc x s) else zext 0 (Store.acc y s))) in V.
 by rewrite !zext0 in V.
Qed.
Lemma slice word : extract 19 15 (extract 19 0 word) = extract 19 15 word.
Proof. rewrite Flow.bottom /extract. by rewrite low_low. Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma actual : active s 11610%num = true -> Addr.decoded s = true ->
 Store.acc 26367%num s = Decode.immediate (Store.acc 19145%num s).
Proof.
 move=> Live Dec.
 have T73763 := Width.widths snap (73775%num) 5 Logic.eq_refl.
 have T73764 := Width.widths snap (73776%num) 5 Logic.eq_refl.
 have T73765 := Width.widths snap (73777%num) 5 Logic.eq_refl.
 have T73766 := Width.widths snap (73778%num) 5 Logic.eq_refl.
 have T73767 := Width.widths snap (73779%num) 5 Logic.eq_refl.
 have T73768 := Width.widths snap (73780%num) 5 Logic.eq_refl.
 have T73769 := Width.widths snap (73781%num) 5 Logic.eq_refl.
 have T73770 := Width.widths snap (73782%num) 5 Logic.eq_refl.
 have T73771 := Width.widths snap (73783%num) 5 Logic.eq_refl.
 have T73772 := Width.widths snap (73784%num) 5 Logic.eq_refl.
 have T73773 := Width.widths snap (73785%num) 5 Logic.eq_refl.
 have T73774 := Width.widths snap (73786%num) 5 Logic.eq_refl.
 have T73775 := Width.widths snap (73787%num) 5 Logic.eq_refl.
 have T73776 := Width.widths snap (73788%num) 5 Logic.eq_refl.
 have T73777 := Width.widths snap (73789%num) 5 Logic.eq_refl.
 have T73778 := Width.widths snap (73790%num) 5 Logic.eq_refl.
 have E26367 := S.nodes snap _ _ (member lo_module_0_stmt_28726 ltac:(by left)).
 have E73763 := S.nodes snap _ _ (member lo_module_0_stmt_28725 ltac:(do 1 right;by left)).
 have E73764 := S.nodes snap _ _ (member lo_module_0_stmt_28724 ltac:(do 2 right;by left)).
 have E73765 := S.nodes snap _ _ (member lo_module_0_stmt_28723 ltac:(do 3 right;by left)).
 have E73766 := S.nodes snap _ _ (member lo_module_0_stmt_28322 ltac:(do 4 right;by left)).
 have E73767 := S.nodes snap _ _ (member lo_module_0_stmt_28722 ltac:(do 5 right;by left)).
 have E73768 := S.nodes snap _ _ (member lo_module_0_stmt_28324 ltac:(do 6 right;by left)).
 have E73769 := S.nodes snap _ _ (member lo_module_0_stmt_28721 ltac:(do 7 right;by left)).
 have E73770 := S.nodes snap _ _ (member lo_module_0_stmt_28326 ltac:(do 8 right;by left)).
 have E73771 := S.nodes snap _ _ (member lo_module_0_stmt_28720 ltac:(do 9 right;by left)).
 have E73772 := S.nodes snap _ _ (member lo_module_0_stmt_28328 ltac:(do 10 right;by left)).
 have E73773 := S.nodes snap _ _ (member lo_module_0_stmt_28719 ltac:(do 11 right;by left)).
 have E73774 := S.nodes snap _ _ (member lo_module_0_stmt_28330 ltac:(do 12 right;by left)).
 have E73775 := S.nodes snap _ _ (member lo_module_0_stmt_28718 ltac:(do 13 right;by left)).
 have E73776 := S.nodes snap _ _ (member lo_module_0_stmt_28332 ltac:(do 14 right;by left)).
 have E73777 := S.nodes snap _ _ (member lo_module_0_stmt_28717 ltac:(do 15 right;by left)).
 have E73778 := S.nodes snap _ _ (member lo_module_0_stmt_28334 ltac:(do 16 right;by left)).
 have E65718 := S.nodes snap _ _ (member lo_module_0_stmt_28333 ltac:(do 17 right;by left)).
 have E65719 := S.nodes snap _ _ (member lo_module_0_stmt_28331 ltac:(do 18 right;by left)).
 have E65720 := S.nodes snap _ _ (member lo_module_0_stmt_28329 ltac:(do 19 right;by left)).
 have E65721 := S.nodes snap _ _ (member lo_module_0_stmt_28327 ltac:(do 20 right;by left)).
 have E65722 := S.nodes snap _ _ (member lo_module_0_stmt_28325 ltac:(do 21 right;by left)).
 have E65723 := S.nodes snap _ _ (member lo_module_0_stmt_28323 ltac:(do 22 right;by left)).
 have E65724 := S.nodes snap _ _ (member lo_module_0_stmt_28321 ltac:(do 23 right;by left)).
 have Z73764 := pick _ _ _ _ _ _ _ _ E73764 T73766 T73765.
 have Z73765 := pick _ _ _ _ _ _ _ _ E73765 T73768 T73767.
 have Z73766 := Flow.slice _ _ _ _ _ _ _ _ E73766.
 have Z73767 := pick _ _ _ _ _ _ _ _ E73767 T73770 T73769.
 have Z73768 := Flow.slice _ _ _ _ _ _ _ _ E73768.
 have Z73769 := pick _ _ _ _ _ _ _ _ E73769 T73772 T73771.
 have Z73770 := Flow.slice _ _ _ _ _ _ _ _ E73770.
 have Z73771 := pick _ _ _ _ _ _ _ _ E73771 T73774 T73773.
 have Z73772 := Flow.slice _ _ _ _ _ _ _ _ E73772.
 have Z73773 := pick _ _ _ _ _ _ _ _ E73773 T73776 T73775.
 have Z73774 := Flow.slice _ _ _ _ _ _ _ _ E73774.
 have Z73775 := pick _ _ _ _ _ _ _ _ E73775 T73778 T73777.
 have Z73776 := Flow.slice _ _ _ _ _ _ _ _ E73776.
 have Z73778 := Flow.slice _ _ _ _ _ _ _ _ E73778.
 have Z65718 := Flow.slice _ _ _ _ _ _ _ _ E65718.
 have Z65719 := Flow.slice _ _ _ _ _ _ _ _ E65719.
 have Z65720 := Flow.slice _ _ _ _ _ _ _ _ E65720.
 have Z65721 := Flow.slice _ _ _ _ _ _ _ _ E65721.
 have Z65722 := Flow.slice _ _ _ _ _ _ _ _ E65722.
 have Z65723 := Flow.slice _ _ _ _ _ _ _ _ E65723.
 have Z65724 := Flow.slice _ _ _ _ _ _ _ _ E65724.
 have [_ G] := node_legacy _ _ _ _ _ _ _ E73763 Logic.eq_refl.
 rewrite value_mux !value_ref in G. cbn [L.type_of_fexpr] in G. rewrite T73764 in G.
 unfold active in Live. rewrite Live in G.
 change (Store.acc 73775%num s = C.fit (Fuint 5) (zext 0 (Store.acc 73776%num s))) in G.
 rewrite zext0 in G.
 rewrite (Flow.link _ _ _ _ _ _ _ E26367 T73763) G fitted_twice.
 rewrite Z73764 Z73765 Z73767 Z73769 Z73771 Z73773 Z73775.
 rewrite Z73766 Z73768 Z73770 Z73772 Z73774 Z73776 Z73778.
 rewrite Z65724 Z65723 Z65722 Z65721 Z65720 Z65719 Z65718 slice.
 move: Dec. rewrite /Addr.decoded /Decode.immediate.
 case:(active s (19546%num)); first by move=> _; rewrite !fitted_twice.
 case:(active s (19553%num)); first by move=> _; rewrite !fitted_twice.
 case:(active s (21887%num)); first by move=> _; rewrite !fitted_twice.
 case:(active s (24051%num)); first by move=> _; rewrite !fitted_twice.
 case:(active s (26247%num)); first by move=> _; rewrite !fitted_twice.
 case:(active s (28418%num)); first by move=> _; rewrite !fitted_twice.
 case:(active s (30588%num)); first by move=> _; rewrite !fitted_twice.
 discriminate.
Qed.
End Snapshot.
Lemma projection word : Decode.immediate (C.fit (Fuint 32) (extract 31 0 word)) = Decode.immediate word.
Proof. rewrite /Decode.immediate (dut_fit_uint_low 32 _) Flow.bottom /extract. by rewrite (low_low _ (leqnn 32)) (low_low _ (Logic.eq_refl true : 20<=32)). Qed.
Print Assumptions actual.
End CSRPortUImm.
