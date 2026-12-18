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
Module RFPortZeroRead2.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::11538%num; 11540%num; 11542%num; 11544%num; 11546%num; 11548%num; 11550%num; 11552%num; 11554%num; 11556%num; 11558%num; 11560%num; 11562%num; 11564%num; 11566%num; 11568%num; 11570%num; 11572%num; 11574%num; 11576%num; 11578%num; 11580%num; 11582%num; 11584%num; 11586%num; 11588%num; 11590%num; 11592%num; 11594%num; 11596%num; 11598%num; 11600%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_26446; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442; lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_32352; lo_module_0_stmt_32353; lo_module_0_stmt_32354; lo_module_0_stmt_32355; lo_module_0_stmt_32356; lo_module_0_stmt_32357; lo_module_0_stmt_32358; lo_module_0_stmt_32359; lo_module_0_stmt_32360; lo_module_0_stmt_32361; lo_module_0_stmt_32362; lo_module_0_stmt_32363; lo_module_0_stmt_32364; lo_module_0_stmt_32368; lo_module_0_stmt_32370; lo_module_0_stmt_32372; lo_module_0_stmt_32374; lo_module_0_stmt_32376; lo_module_0_stmt_32378; lo_module_0_stmt_32382; lo_module_0_stmt_32383; lo_module_0_stmt_32384; lo_module_0_stmt_32385; lo_module_0_stmt_32386; lo_module_0_stmt_32387; lo_module_0_stmt_32388; lo_module_0_stmt_32389; lo_module_0_stmt_32390; lo_module_0_stmt_32391; lo_module_0_stmt_32392; lo_module_0_stmt_32393; lo_module_0_stmt_32394; lo_module_0_stmt_32395; lo_module_0_stmt_32396; lo_module_0_stmt_32397; lo_module_0_stmt_32398; lo_module_0_stmt_32399; lo_module_0_stmt_32400; lo_module_0_stmt_32401; lo_module_0_stmt_32402; lo_module_0_stmt_32403; lo_module_0_stmt_32404; lo_module_0_stmt_32405; lo_module_0_stmt_32406; lo_module_0_stmt_32407; lo_module_0_stmt_32408; lo_module_0_stmt_32409; lo_module_0_stmt_32410; lo_module_0_stmt_32411; lo_module_0_stmt_32412; lo_module_0_stmt_32413; lo_module_0_stmt_32414; lo_module_0_stmt_32415; lo_module_0_stmt_32416; lo_module_0_stmt_32417; lo_module_0_stmt_32418; lo_module_0_stmt_32419; lo_module_0_stmt_32420; lo_module_0_stmt_32421; lo_module_0_stmt_32422; lo_module_0_stmt_32423; lo_module_0_stmt_32424; lo_module_0_stmt_32425; lo_module_0_stmt_32426; lo_module_0_stmt_32427; lo_module_0_stmt_32428; lo_module_0_stmt_32429; lo_module_0_stmt_32430; lo_module_0_stmt_32431; lo_module_0_stmt_32432; lo_module_0_stmt_32433; lo_module_0_stmt_32434; lo_module_0_stmt_32435; lo_module_0_stmt_32436; lo_module_0_stmt_32437; lo_module_0_stmt_32438; lo_module_0_stmt_32439; lo_module_0_stmt_32440; lo_module_0_stmt_32441; lo_module_0_stmt_32442; lo_module_0_stmt_32443; lo_module_0_stmt_32444; lo_module_0_stmt_32445; lo_module_0_stmt_32446; lo_module_0_stmt_32447; lo_module_0_stmt_32448; lo_module_0_stmt_32449; lo_module_0_stmt_32450; lo_module_0_stmt_32451; lo_module_0_stmt_32452; lo_module_0_stmt_32453; lo_module_0_stmt_32454].
Definition positions : seq nat := [::26446; 26415; 26416; 26417; 26418; 26419; 26420; 26421; 26422; 26423; 26424; 26425; 26426; 26427; 26428; 26429; 26430; 26431; 26432; 26433; 26434; 26435; 26436; 26437; 26438; 26439; 26440; 26441; 26442; 26443; 26444; 26445; 32352; 32353; 32354; 32355; 32356; 32357; 32358; 32359; 32360; 32361; 32362; 32363; 32364; 32368; 32370; 32372; 32374; 32376; 32378; 32382; 32383; 32384; 32385; 32386; 32387; 32388; 32389; 32390; 32391; 32392; 32393; 32394; 32395; 32396; 32397; 32398; 32399; 32400; 32401; 32402; 32403; 32404; 32405; 32406; 32407; 32408; 32409; 32410; 32411; 32412; 32413; 32414; 32415; 32416; 32417; 32418; 32419; 32420; 32421; 32422; 32423; 32424; 32425; 32426; 32427; 32428; 32429; 32430; 32431; 32432; 32433; 32434; 32435; 32436; 32437; 32438; 32439; 32440; 32441; 32442; 32443; 32444; 32445; 32446; 32447; 32448; 32449; 32450; 32451; 32452; 32453; 32454].
Definition required : seq (VarOrder.T * nat) := [::
 ((19286%num),64); ((19224%num),64); ((19226%num),64); ((19228%num),64); ((19230%num),64); ((19232%num),64); ((19234%num),64);
 ((19236%num),64); ((19238%num),64); ((19240%num),64); ((19242%num),64); ((19244%num),64); ((19246%num),64); ((19248%num),64);
 ((19250%num),64); ((19252%num),64); ((19254%num),64); ((19256%num),64); ((19258%num),64); ((19260%num),64); ((19262%num),64);
 ((19264%num),64); ((19266%num),64); ((19268%num),64); ((19270%num),64); ((19272%num),64); ((19274%num),64); ((19276%num),64);
 ((19278%num),64); ((19280%num),64); ((19282%num),64); ((19284%num),64); ((50496%num),5)].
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
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Transparent required.
Record row := Row {dest:VarOrder.T; input:VarOrder.T; label:bits}.
Definition selectors := [::
 Row (50550%num) (19224%num) [:: true; true; true; true; true];
 Row (70442%num) (19226%num) [:: false; true; true; true; true];
 Row (70443%num) (19228%num) [:: true; false; true; true; true];
 Row (70444%num) (19230%num) [:: false; false; true; true; true];
 Row (70445%num) (19232%num) [:: true; true; false; true; true];
 Row (70446%num) (19234%num) [:: false; true; false; true; true];
 Row (70447%num) (19236%num) [:: true; false; false; true; true];
 Row (70448%num) (19238%num) [:: false; false; false; true; true];
 Row (70449%num) (19240%num) [:: true; true; true; false; true];
 Row (70450%num) (19242%num) [:: false; true; true; false; true];
 Row (70451%num) (19244%num) [:: true; false; true; false; true];
 Row (70452%num) (19246%num) [:: false; false; true; false; true];
 Row (70453%num) (19248%num) [:: true; true; false; false; true];
 Row (70454%num) (19250%num) [:: false; true; false; false; true];
 Row (70455%num) (19252%num) [:: true; false; false; false; true];
 Row (70456%num) (19254%num) [:: false; false; false; false; true];
 Row (70457%num) (19256%num) [:: true; true; true; true];
 Row (70458%num) (19258%num) [:: false; true; true; true];
 Row (70459%num) (19260%num) [:: true; false; true; true];
 Row (70460%num) (19262%num) [:: false; false; true; true];
 Row (70461%num) (19264%num) [:: true; true; false; true];
 Row (70462%num) (19266%num) [:: false; true; false; true];
 Row (70463%num) (19268%num) [:: true; false; false; true];
 Row (70464%num) (19270%num) [:: false; false; false; true];
 Row (70465%num) (19272%num) [:: true; true; true];
 Row (70466%num) (19274%num) [:: false; true; true];
 Row (70467%num) (19276%num) [:: true; false; true];
 Row (70468%num) (19278%num) [:: false; false; true];
 Row (70469%num) (19280%num) [:: true; true];
 Row (70470%num) (19282%num) [:: false; true];
 Row (70471%num) (19284%num) [:: true]].
Definition ref i := @Eref VarOrder.T i.
Definition choose x := @Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint (size x)) x) (ref 50496%num).
Definition base := @Evalidif VarOrder.T (choose [::false]) (ref 19286%num).
Definition top (xs:seq row) := if xs is r::_ then dest r else 70472%num.
Definition select_row r tail := @Emux VarOrder.T (choose (label r)) (ref (input r)) (ref (top tail)).
Fixpoint circuit (xs:seq row) : seq C.stmt :=
 if xs is r::tail then @Snode VarOrder.T (dest r) (select_row r tail)::circuit tail
 else [::@Snode VarOrder.T 70472%num base].
Definition nodes := [::32486;32485;32484;32483;32482;32481;32480;32479;32478;32477;32476;32475;32474;32473;32472;32471;32470;32469;32468;32467;32466;32465;32464;32463;32462;32461;32460;32459;32458;32457;32456;32455].
Lemma located : CheckerWiring.select nodes = circuit selectors.
Proof. vm_compute. reflexivity. Qed.
Lemma in_bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma route : chain S.table S.base CheckerWiring.regs 64 19286%num 11599%num [::26446;91028].
Proof. vm_compute. reflexivity. Qed.
Definition misses r := is_zero (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint (size (label r))) (Fuint 5)
 (zext (size (label r)-size (label r)) (label r)) (zeros 5)).
Lemma valid : all (fun r=> ((input r,64) \in required) && misses r) selectors.
Proof. vm_compute. reflexivity. Qed.
Lemma incl st : List.In st (circuit selectors) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -located. apply (selected_nth_member (@Sskip VarOrder.T) _ nodes).
 move=> i M. exact (N.all_list_member _ _ _ _ in_bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma zero : Store.acc 11599%num s = zeros 64 -> Store.acc 50496%num s = zeros 5 ->
 Store.acc 50550%num s = zeros 64.
Proof.
 move=> Zero Index.
 have V:=path_value snap _ _ _ _ route. rewrite Zero in V.
 have Src:=widths snap 19286%num 64 Logic.eq_refl.
 have Idx:=widths snap 50496%num 5 Logic.eq_refl.
 have loop xs : (forall st,List.In st (circuit xs) -> List.In st lo_module_0_stmts) ->
    all (fun r=> ((input r,64) \in required) && misses r) xs ->
    TE.vtyp (top xs) te = Fuint 64 /\ Store.acc (top xs) s = zeros 64.
 { elim:xs=>[|r tail IH] Members Good.
   - have [Ty [word [Eval Eq]]]:=S.nodes snap _ _ (Members (@Snode VarOrder.T 70472%num base) ltac:(by left)).
     cbn [L.type_of_fexpr base ref] in Ty,Eq. rewrite Src in Ty,Eq.
     cbn [F.formal_value F.formal_value_at L.type_of_fexpr base ref choose] in Eval.
     rewrite Index Idx in Eval. change (Some (Store.acc 19286%num s)=Some word) in Eval.
     split;first exact Ty. cbn [top]. by rewrite Eq -(Some_inj Eval) V.
   - have /andP[/andP[Known Miss] Rest]:=Good.
     have [T Z]:=IH ltac:(move=>st M;apply Members;right;exact M) Rest.
     have W:=widths snap (input r) 64 Known.
     have [Ty E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (Members
       (@Snode VarOrder.T (dest r) (select_row r tail)) ltac:(by left))) Logic.eq_refl.
     unfold select_row,choose,ref in E. rewrite value_mux value_binary !value_ref value_literal in E.
     cbn [L.type_of_fexpr select_row ref] in Ty,E. rewrite T W in Ty,E.
     rewrite Index Idx Z in E. unfold misses in Miss. rewrite Miss in E.
     split;[exact Ty|exact E]. }
 exact (proj2 (loop selectors incl valid)).
Qed.
End Runtime.
Print Assumptions zero.
End RFPortZeroRead2.
