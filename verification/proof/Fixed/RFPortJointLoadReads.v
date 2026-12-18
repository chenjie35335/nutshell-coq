From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCRegisterCapture CSRTypePath.
Import PCRegisterCapture.PCRegisterCapture.
From NutFixed Require Import CSRPortZeroRead CSRPortRS1 CSRPortRS1Bank RFPortReference DUTAdd64Cone ForwardNodes.
Module RFLoadReadWidths.
Import CheckerRows.CheckerRows.
Module T:=CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26317; lo_module_0_stmt_26322; lo_module_0_stmt_26328; lo_module_0_stmt_26332; lo_module_0_stmt_26337; lo_module_0_stmt_26342; lo_module_0_stmt_26347; lo_module_0_stmt_26352; lo_module_0_stmt_26358; lo_module_0_stmt_26365; lo_module_0_stmt_26372; lo_module_0_stmt_26378; lo_module_0_stmt_26384; lo_module_0_stmt_26390; lo_module_0_stmt_26396; lo_module_0_stmt_26397; lo_module_0_stmt_26398; lo_module_0_stmt_26399; lo_module_0_stmt_26400; lo_module_0_stmt_26401; lo_module_0_stmt_26402; lo_module_0_stmt_26403; lo_module_0_stmt_26404; lo_module_0_stmt_26405; lo_module_0_stmt_26406; lo_module_0_stmt_26407; lo_module_0_stmt_26408; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_27839].
Definition positions : seq nat := [::26317; 26322; 26328; 26332; 26337; 26342; 26347; 26352; 26358; 26365; 26372; 26378; 26384; 26390; 26396; 26397; 26398; 26399; 26400; 26401; 26402; 26403; 26404; 26405; 26406; 26407; 26408; 26409; 26410; 26411; 26412; 26413; 27839].
Definition required : seq (VarOrder.T * nat) := [::(56717%num,5)].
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
End RFLoadReadWidths.
Module RFJointLoadReads.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFPortReference.ReferenceLayout.
Import CSRPortZeroRead.CSRPortZeroRead CSRPortRS1.CSRPortRS1.
Module B:=CSRPortRS1Bank.CSRPortRS1Bank.
Module X:=RFLoadReadWidths.
Module G:=ForwardNodes.ForwardNodes.
Record column:=Col { output:VarOrder.T; addr:VarOrder.T; bottom:VarOrder.T; body:fexpr VarOrder.T; rows:seq row }.
Definition columns := [::
Col 74416%num 56717%num 74447%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (56156%num))) [::Row 74416%num 19224%num [::true;true;true;true;true];Row 74417%num 19226%num [::false;true;true;true;true];Row 74418%num 19228%num [::true;false;true;true;true];Row 74419%num 19230%num [::false;false;true;true;true];Row 74420%num 19232%num [::true;true;false;true;true];Row 74421%num 19234%num [::false;true;false;true;true];Row 74422%num 19236%num [::true;false;false;true;true];Row 74423%num 19238%num [::false;false;false;true;true];Row 74424%num 19240%num [::true;true;true;false;true];Row 74425%num 19242%num [::false;true;true;false;true];Row 74426%num 19244%num [::true;false;true;false;true];Row 74427%num 19246%num [::false;false;true;false;true];Row 74428%num 19248%num [::true;true;false;false;true];Row 74429%num 19250%num [::false;true;false;false;true];Row 74430%num 19252%num [::true;false;false;false;true];Row 74431%num 19254%num [::false;false;false;false;true];Row 74432%num 19256%num [::true;true;true;true];Row 74433%num 19258%num [::false;true;true;true];Row 74434%num 19260%num [::true;false;true;true];Row 74435%num 19262%num [::false;false;true;true];Row 74436%num 19264%num [::true;true;false;true];Row 74437%num 19266%num [::false;true;false;true];Row 74438%num 19268%num [::true;false;false;true];Row 74439%num 19270%num [::false;false;false;true];Row 74440%num 19272%num [::true;true;true];Row 74441%num 19274%num [::false;true;true];Row 74442%num 19276%num [::true;false;true];Row 74443%num 19278%num [::false;false;true];Row 74444%num 19280%num [::true;true];Row 74445%num 19282%num [::false;true];Row 74446%num 19284%num [::true]]].
Section View.
Variable c:column.
Definition cmp x := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (size x)) x) (ref (addr c)).
Definition last_row := @Evalidif VarOrder.T (cmp [::false]) (ref 19286%num).
Definition out (xs:seq row) := if xs is r::_ then dest r else (bottom c).
Definition branch r tail := @Emux VarOrder.T (cmp (label r)) (ref (input r)) (ref (out tail)).
Fixpoint net (xs:seq row) : seq C.stmt :=
 if xs is r::tail then @Snode VarOrder.T (dest r) (branch r tail)::net tail
 else [::@Snode VarOrder.T (bottom c) last_row].
Definition route e:=(pick (rows c) (from_nat 5 (index e)) == Some (hold e)).
Definition test := ((addr c,5) \in X.required) && G.check_node G.dictionary (@Snode VarOrder.T (addr c) (body c)) &&
 (out (rows c)==output c) && all (G.check_node G.dictionary) (net (rows c)) &&
 all (fun r=> ((input r,64) \in required) && misses r) (rows c) &&
 (pick (rows c) (zeros 5)==Some 19286%num) && all route lanes.
End View.
Lemma checked_all : all test columns.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp G.dictionary columns.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Variable c:column.
Hypothesis known:List.In c columns.
Local Notation s:=(C.current_values state).
Local Notation operand:=(Store.acc (addr c) s).
Lemma ok:test c.
Proof. exact (N.all_list_member _ _ _ _ checked_all known). Qed.
Lemma select_value v : pick (rows c) operand=Some v ->
 Store.acc (output c) s=C.fit (Fuint 64) (Store.acc v s).
Proof.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW _] /eqP Out] Listed] Valid] _] _]:=ok.
 have Incl st:List.In st (net c (rows c))->List.In st lo_module_0_stmts.
 { move=>H. exact (G.find_member _ (N.all_list_member _ _ _ _ Listed H)). }
 have Src:=widths snap 19286%num 64 Logic.eq_refl.
 have Idx:=X.widths snap (addr c) 5 TW.
 have loop xs : (forall st,List.In st (net c xs) -> List.In st lo_module_0_stmts) ->
    all (fun r=> ((input r,64) \in required) && misses r) xs ->
    TE.vtyp (out c xs) te = Fuint 64 /\
    (pick xs operand=Some v -> Store.acc (out c xs) s = C.fit (Fuint 64) (Store.acc v s)).
 { elim:xs=>[|r tail IH] Members Good.
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T (bottom c) (last_row c)) ltac:(by left)).
     cbn [L.type_of_fexpr last_row ref] in Ty,Eq. rewrite Src in Ty,Eq.
     split;first exact Ty. cbn [pick out]. case Index:(operand==zeros 5); last discriminate.
     move=> Pick. have Z:=eqP Index. rewrite -(Some_inj Pick).
     cbn [F.formal_value F.formal_value_at L.type_of_fexpr last_row ref cmp] in Eval.
     rewrite Z Idx in Eval. change (Some (Store.acc 19286%num s)=Some word) in Eval.
     by rewrite Eq -(Some_inj Eval).
   - have /andP[/andP[Known _] Rest]:=Good.
     have [T Z]:=IH ltac:(move=>st M;apply Members;right;exact M) Rest.
     have W:=widths snap (input r) 64 Known.
     have [Ty E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Members
       (@Snode VarOrder.T (dest r) (branch c r tail)) ltac:(by left))) Logic.eq_refl.
     unfold branch,cmp,ref in E. rewrite value_mux value_binary !value_ref value_literal in E.
     cbn [L.type_of_fexpr branch ref] in Ty,E. rewrite T W in Ty,E.
     rewrite Idx in E. split;first exact Ty.
     cbn [pick out]. case M:(matched_label r operand).
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite -(Some_inj H). exact E.
     + unfold matched_label in M. rewrite M Nat.max_id subnn zext0 in E.
       move=> H. rewrite (Z H) in E.
       change (Store.acc (dest r) s = C.fit (Fuint 64) (C.fit (Fuint 64) (Store.acc v s))) in E.
       by rewrite fitted_twice in E. }
 rewrite -Out. exact (proj2 (loop (rows c) Incl Valid)).
Qed.
Theorem read values : B.bank values s -> Store.acc 11599%num s=zeros 64 ->
 Store.acc (output c) s=B.select values operand.
Proof.
 move=> Prior Zero.
 have /andP[/andP[/andP[/andP[/andP[/andP[TW Node] _] _] _] /eqP Z] Routes]:=ok.
 have Idx:=X.widths snap (addr c) 5 TW.
 have [Ty [w [_ Eq]]]:=S.nodes snap _ _ (G.find_member _ Node).
 have W:size operand=5 by rewrite Eq -Ty Idx fit_uint_low size_low.
 have Enc:=from_nat_to_nat operand. rewrite W in Enc.
 have Bound:=to_nat_bounded operand. rewrite W in Bound.
 rewrite /B.select. case E:(to_nat operand==0).
 - rewrite (eqP E) in Enc. have H:operand=zeros 5:=Logic.eq_sym Enc.
   have Y:=select_value 19286%num ltac:(by rewrite H).
   rewrite Y (path_value snap _ _ _ _ CSRPortZeroRead.CSRPortZeroRead.route) Zero. reflexivity.
 - have Pos:0<to_nat operand by rewrite lt0n E.
   have [e [Member Id]]:=B.entry_at _ Pos Bound.
   have Addr:operand=from_nat 5 (index e) by rewrite Id.
   have /eqP Route:=N.all_list_member _ _ _ _ Routes Member.
   have /andP[_ Link]:=N.all_list_member _ _ _ _ checked Member.
   have Y:=select_value (hold e) ltac:(by rewrite Addr).
   by rewrite Y (path_value snap _ _ _ _ Link) fitted_twice dut_fit_uint_low (Prior e Member) Id.
Qed.
End Runtime.
Print Assumptions read.
End RFJointLoadReads.
