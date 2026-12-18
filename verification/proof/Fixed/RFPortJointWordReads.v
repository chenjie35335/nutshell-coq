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
Module RFWordReadWidths.
Import CheckerRows.CheckerRows.
Module T:=CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26317; lo_module_0_stmt_26322; lo_module_0_stmt_26328; lo_module_0_stmt_26332; lo_module_0_stmt_26337; lo_module_0_stmt_26342; lo_module_0_stmt_26347; lo_module_0_stmt_26352; lo_module_0_stmt_26358; lo_module_0_stmt_26365; lo_module_0_stmt_26372; lo_module_0_stmt_26378; lo_module_0_stmt_26384; lo_module_0_stmt_26390; lo_module_0_stmt_26396; lo_module_0_stmt_26397; lo_module_0_stmt_26398; lo_module_0_stmt_26399; lo_module_0_stmt_26400; lo_module_0_stmt_26401; lo_module_0_stmt_26402; lo_module_0_stmt_26403; lo_module_0_stmt_26404; lo_module_0_stmt_26405; lo_module_0_stmt_26406; lo_module_0_stmt_26407; lo_module_0_stmt_26408; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412; lo_module_0_stmt_26413; lo_module_0_stmt_47512; lo_module_0_stmt_47516; lo_module_0_stmt_47179; lo_module_0_stmt_47517; lo_module_0_stmt_47518; lo_module_0_stmt_47519; lo_module_0_stmt_47520; lo_module_0_stmt_47521; lo_module_0_stmt_47522; lo_module_0_stmt_47523; lo_module_0_stmt_47524; lo_module_0_stmt_47525; lo_module_0_stmt_47526; lo_module_0_stmt_47527; lo_module_0_stmt_47528; lo_module_0_stmt_47529; lo_module_0_stmt_47530; lo_module_0_stmt_47531; lo_module_0_stmt_47532; lo_module_0_stmt_52235; lo_module_0_stmt_52423; lo_module_0_stmt_47707; lo_module_0_stmt_47710; lo_module_0_stmt_47713; lo_module_0_stmt_47716; lo_module_0_stmt_47719; lo_module_0_stmt_47722; lo_module_0_stmt_47725; lo_module_0_stmt_47703; lo_module_0_stmt_47726; lo_module_0_stmt_47727; lo_module_0_stmt_47728; lo_module_0_stmt_47729; lo_module_0_stmt_47730; lo_module_0_stmt_47731; lo_module_0_stmt_47732; lo_module_0_stmt_47733; lo_module_0_stmt_47734; lo_module_0_stmt_47735; lo_module_0_stmt_52270; lo_module_0_stmt_52458].
Definition positions : seq nat := [::26317; 26322; 26328; 26332; 26337; 26342; 26347; 26352; 26358; 26365; 26372; 26378; 26384; 26390; 26396; 26397; 26398; 26399; 26400; 26401; 26402; 26403; 26404; 26405; 26406; 26407; 26408; 26409; 26410; 26411; 26412; 26413; 47512; 47516; 47179; 47517; 47518; 47519; 47520; 47521; 47522; 47523; 47524; 47525; 47526; 47527; 47528; 47529; 47530; 47531; 47532; 52235; 52423; 47707; 47710; 47713; 47716; 47719; 47722; 47725; 47703; 47726; 47727; 47728; 47729; 47730; 47731; 47732; 47733; 47734; 47735; 52270; 52458].
Definition required : seq (VarOrder.T * nat) := [::(52326%num,5); (52132%num,5); (52323%num,5); (52129%num,5)].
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
End RFWordReadWidths.
Module RFJointWordReads.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone RFPortReference.ReferenceLayout.
Import CSRPortZeroRead.CSRPortZeroRead CSRPortRS1.CSRPortRS1.
Module B:=CSRPortRS1Bank.CSRPortRS1Bank.
Module X:=RFWordReadWidths.
Module G:=ForwardNodes.ForwardNodes.
Record column:=Col { output:VarOrder.T; addr:VarOrder.T; bottom:VarOrder.T; body:fexpr VarOrder.T; rows:seq row }.
Definition columns := [::
Col 52410%num 52326%num 52441%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (52249%num))) [::Row 52410%num 19224%num [::true;true;true;true;true];Row 52411%num 19226%num [::false;true;true;true;true];Row 52412%num 19228%num [::true;false;true;true;true];Row 52413%num 19230%num [::false;false;true;true;true];Row 52414%num 19232%num [::true;true;false;true;true];Row 52415%num 19234%num [::false;true;false;true;true];Row 52416%num 19236%num [::true;false;false;true;true];Row 52417%num 19238%num [::false;false;false;true;true];Row 52418%num 19240%num [::true;true;true;false;true];Row 52419%num 19242%num [::false;true;true;false;true];Row 52420%num 19244%num [::true;false;true;false;true];Row 52421%num 19246%num [::false;false;true;false;true];Row 52422%num 19248%num [::true;true;false;false;true];Row 52423%num 19250%num [::false;true;false;false;true];Row 52424%num 19252%num [::true;false;false;false;true];Row 52425%num 19254%num [::false;false;false;false;true];Row 52426%num 19256%num [::true;true;true;true];Row 52427%num 19258%num [::false;true;true;true];Row 52428%num 19260%num [::true;false;true;true];Row 52429%num 19262%num [::false;false;true;true];Row 52430%num 19264%num [::true;true;false;true];Row 52431%num 19266%num [::false;true;false;true];Row 52432%num 19268%num [::true;false;false;true];Row 52433%num 19270%num [::false;false;false;true];Row 52434%num 19272%num [::true;true;true];Row 52435%num 19274%num [::false;true;true];Row 52436%num 19276%num [::true;false;true];Row 52437%num 19278%num [::false;false;true];Row 52438%num 19280%num [::true;true];Row 52439%num 19282%num [::false;true];Row 52440%num 19284%num [::true]];
Col 52217%num 52132%num 52248%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (52249%num))) [::Row 52217%num 19224%num [::true;true;true;true;true];Row 52218%num 19226%num [::false;true;true;true;true];Row 52219%num 19228%num [::true;false;true;true;true];Row 52220%num 19230%num [::false;false;true;true;true];Row 52221%num 19232%num [::true;true;false;true;true];Row 52222%num 19234%num [::false;true;false;true;true];Row 52223%num 19236%num [::true;false;false;true;true];Row 52224%num 19238%num [::false;false;false;true;true];Row 52225%num 19240%num [::true;true;true;false;true];Row 52226%num 19242%num [::false;true;true;false;true];Row 52227%num 19244%num [::true;false;true;false;true];Row 52228%num 19246%num [::false;false;true;false;true];Row 52229%num 19248%num [::true;true;false;false;true];Row 52230%num 19250%num [::false;true;false;false;true];Row 52231%num 19252%num [::true;false;false;false;true];Row 52232%num 19254%num [::false;false;false;false;true];Row 52233%num 19256%num [::true;true;true;true];Row 52234%num 19258%num [::false;true;true;true];Row 52235%num 19260%num [::true;false;true;true];Row 52236%num 19262%num [::false;false;true;true];Row 52237%num 19264%num [::true;true;false;true];Row 52238%num 19266%num [::false;true;false;true];Row 52239%num 19268%num [::true;false;false;true];Row 52240%num 19270%num [::false;false;false;true];Row 52241%num 19272%num [::true;true;true];Row 52242%num 19274%num [::false;true;true];Row 52243%num 19276%num [::true;false;true];Row 52244%num 19278%num [::false;false;true];Row 52245%num 19280%num [::true;true];Row 52246%num 19282%num [::false;true];Row 52247%num 19284%num [::true]];
Col 52377%num 52323%num 52408%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (52215%num))) [::Row 52377%num 19224%num [::true;true;true;true;true];Row 52378%num 19226%num [::false;true;true;true;true];Row 52379%num 19228%num [::true;false;true;true;true];Row 52380%num 19230%num [::false;false;true;true;true];Row 52381%num 19232%num [::true;true;false;true;true];Row 52382%num 19234%num [::false;true;false;true;true];Row 52383%num 19236%num [::true;false;false;true;true];Row 52384%num 19238%num [::false;false;false;true;true];Row 52385%num 19240%num [::true;true;true;false;true];Row 52386%num 19242%num [::false;true;true;false;true];Row 52387%num 19244%num [::true;false;true;false;true];Row 52388%num 19246%num [::false;false;true;false;true];Row 52389%num 19248%num [::true;true;false;false;true];Row 52390%num 19250%num [::false;true;false;false;true];Row 52391%num 19252%num [::true;false;false;false;true];Row 52392%num 19254%num [::false;false;false;false;true];Row 52393%num 19256%num [::true;true;true;true];Row 52394%num 19258%num [::false;true;true;true];Row 52395%num 19260%num [::true;false;true;true];Row 52396%num 19262%num [::false;false;true;true];Row 52397%num 19264%num [::true;true;false;true];Row 52398%num 19266%num [::false;true;false;true];Row 52399%num 19268%num [::true;false;false;true];Row 52400%num 19270%num [::false;false;false;true];Row 52401%num 19272%num [::true;true;true];Row 52402%num 19274%num [::false;true;true];Row 52403%num 19276%num [::true;false;true];Row 52404%num 19278%num [::false;false;true];Row 52405%num 19280%num [::true;true];Row 52406%num 19282%num [::false;true];Row 52407%num 19284%num [::true]];
Col 52183%num 52129%num 52214%num (@Eprim_binop VarOrder.T Bcat (@Econst VarOrder.T (Fuint 2) [:: true; false]) (@Eref VarOrder.T (52215%num))) [::Row 52183%num 19224%num [::true;true;true;true;true];Row 52184%num 19226%num [::false;true;true;true;true];Row 52185%num 19228%num [::true;false;true;true;true];Row 52186%num 19230%num [::false;false;true;true;true];Row 52187%num 19232%num [::true;true;false;true;true];Row 52188%num 19234%num [::false;true;false;true;true];Row 52189%num 19236%num [::true;false;false;true;true];Row 52190%num 19238%num [::false;false;false;true;true];Row 52191%num 19240%num [::true;true;true;false;true];Row 52192%num 19242%num [::false;true;true;false;true];Row 52193%num 19244%num [::true;false;true;false;true];Row 52194%num 19246%num [::false;false;true;false;true];Row 52195%num 19248%num [::true;true;false;false;true];Row 52196%num 19250%num [::false;true;false;false;true];Row 52197%num 19252%num [::true;false;false;false;true];Row 52198%num 19254%num [::false;false;false;false;true];Row 52199%num 19256%num [::true;true;true;true];Row 52200%num 19258%num [::false;true;true;true];Row 52201%num 19260%num [::true;false;true;true];Row 52202%num 19262%num [::false;false;true;true];Row 52203%num 19264%num [::true;true;false;true];Row 52204%num 19266%num [::false;true;false;true];Row 52205%num 19268%num [::true;false;false;true];Row 52206%num 19270%num [::false;false;false;true];Row 52207%num 19272%num [::true;true;true];Row 52208%num 19274%num [::false;true;true];Row 52209%num 19276%num [::true;false;true];Row 52210%num 19278%num [::false;false;true];Row 52211%num 19280%num [::true;true];Row 52212%num 19282%num [::false;true];Row 52213%num 19284%num [::true]]].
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
End RFJointWordReads.
