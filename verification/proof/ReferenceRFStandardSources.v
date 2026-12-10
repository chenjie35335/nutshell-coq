From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceRFStandardSourceLeaves ReferenceRFStandardSourceGuards ReferenceRFIndexedReadBindings ReferenceRFBitwiseInstruction ReferenceRFBitwiseBindings ReferenceMemoryInstructionView DUTRawRegisterIndexSemantics.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceRFStandardSources.
Record branch := Branch { sink:VarOrder.T;control:VarOrder.T;leaf:VarOrder.T;next:option VarOrder.T;field_hi:nat;field_lo:nat;position:nat*nat }.
Definition rows0 : seq branch := [::Branch (40182%num) (15269%num) (40184%num) (Some (40183%num)) 19 15 (190,45);Branch (40183%num) (15276%num) (40186%num) (Some (40185%num)) 19 15 (190,44);Branch (40185%num) (16207%num) (40188%num) (Some (40187%num)) 19 15 (190,43);Branch (40187%num) (17133%num) (40190%num) (Some (40189%num)) 19 15 (190,42);Branch (40189%num) (18066%num) (40192%num) (Some (40191%num)) 19 15 (190,41);Branch (40191%num) (18992%num) (40194%num) (Some (40193%num)) 19 15 (190,40);Branch (40193%num) (19917%num) (40196%num) (Some (40195%num)) 19 15 (190,39);Branch (40195%num) (20856%num) (40198%num) (Some (40197%num)) 19 15 (190,38);Branch (40197%num) (20863%num) (40200%num) (Some (40199%num)) 19 15 (190,37);Branch (40199%num) (20870%num) (40202%num) (Some (40201%num)) 19 15 (190,36);Branch (40201%num) (21070%num) (40204%num) (Some (40203%num)) 19 15 (190,35);Branch (40203%num) (22386%num) (40206%num) (Some (40205%num)) 19 15 (190,34);Branch (40205%num) (22472%num) (40208%num) (Some (40207%num)) 19 15 (190,33);Branch (40207%num) (22568%num) (40210%num) (Some (40209%num)) 19 15 (190,32);Branch (40209%num) (22654%num) (40212%num) (Some (40211%num)) 19 15 (190,31);Branch (40211%num) (22754%num) (40214%num) (Some (40213%num)) 19 15 (190,30);Branch (40213%num) (22838%num) (40216%num) (Some (40215%num)) 19 15 (190,29);Branch (40215%num) (22919%num) (40218%num) (Some (40217%num)) 19 15 (190,28);Branch (40217%num) (23013%num) (40220%num) (Some (40219%num)) 19 15 (190,27);Branch (40219%num) (23094%num) (40222%num) (Some (40221%num)) 19 15 (190,26);Branch (40221%num) (23191%num) (40224%num) (Some (40223%num)) 19 15 (190,25);Branch (40223%num) (23269%num) (40226%num) (Some (40225%num)) 19 15 (190,24);Branch (40225%num) (23352%num) (40228%num) (Some (40227%num)) 19 15 (190,23);Branch (40227%num) (23433%num) (40230%num) (Some (40229%num)) 19 15 (190,22);Branch (40229%num) (23817%num) (40232%num) (Some (40231%num)) 11 7 (190,21);Branch (40231%num) (24778%num) (40234%num) (Some (40233%num)) 11 7 (190,20);Branch (40233%num) (25087%num) (40236%num) (Some (40235%num)) 11 7 (190,19);Branch (40235%num) (25679%num) (40238%num) (Some (40237%num)) 11 7 (190,18);Branch (40237%num) (25755%num) (40240%num) (Some (40239%num)) 11 7 (190,17);Branch (40239%num) (26176%num) (40242%num) (Some (40241%num)) 11 7 (190,16);Branch (40241%num) (26351%num) (40244%num) (Some (40243%num)) 11 7 (190,15);Branch (40243%num) (26383%num) (40246%num) (Some (40245%num)) 11 7 (190,14);Branch (40245%num) (26510%num) (40248%num) (Some (40247%num)) 11 7 (190,13);Branch (40247%num) (26604%num) (40250%num) (Some (40249%num)) 11 7 (190,12);Branch (40249%num) (26790%num) (40252%num) (Some (40251%num)) 11 7 (190,11);Branch (40251%num) (26805%num) (40254%num) (Some (40253%num)) 11 7 (190,10);Branch (40253%num) (27790%num) (40256%num) (Some (40255%num)) 11 7 (190,9);Branch (40255%num) (28098%num) (40258%num) (Some (40257%num)) 19 15 (190,8);Branch (40257%num) (28347%num) (40260%num) (Some (40259%num)) 19 15 (190,7);Branch (40259%num) (28704%num) (40262%num) (Some (40261%num)) 19 15 (190,6);Branch (40261%num) (29060%num) (40264%num) (Some (40263%num)) 19 15 (190,5);Branch (40263%num) (29145%num) (40266%num) (Some (40265%num)) 19 15 (190,4);Branch (40265%num) (29230%num) (40268%num) (Some (40267%num)) 19 15 (190,3);Branch (40267%num) (29314%num) (40270%num) (Some (40269%num)) 19 15 (190,2);Branch (40269%num) (29398%num) (40272%num) (Some (40271%num)) 19 15 (190,1);Branch (40271%num) (29483%num) (40274%num) (Some (40273%num)) 19 15 (190,0);Branch (40273%num) (29563%num) (40276%num) (Some (40275%num)) 19 15 (189,127);Branch (40275%num) (29641%num) (40278%num) (Some (40277%num)) 19 15 (189,126);Branch (40277%num) (29719%num) (40280%num) (Some (40279%num)) 19 15 (189,125);Branch (40279%num) (29801%num) (40282%num) (Some (40281%num)) 19 15 (189,124);Branch (40281%num) (29881%num) (40284%num) (Some (40283%num)) 19 15 (189,123);Branch (40283%num) (29962%num) (40286%num) (Some (40285%num)) 19 15 (189,122);Branch (40285%num) (30039%num) (40288%num) (Some (40287%num)) 19 15 (189,121);Branch (40287%num) (30114%num) (40290%num) (Some (40289%num)) 19 15 (189,120);Branch (40289%num) (30189%num) (40292%num) (Some (40291%num)) 19 15 (189,119);Branch (40291%num) (30269%num) (40294%num) (Some (40293%num)) 19 15 (189,118);Branch (40293%num) (30276%num) (40296%num) (Some (40295%num)) 19 15 (189,117);Branch (40295%num) (30289%num) (40298%num) (Some (40297%num)) 19 15 (189,116);Branch (40297%num) (30298%num) (40300%num) (Some (40299%num)) 19 15 (189,115);Branch (40299%num) (30547%num) (40302%num) (Some (40301%num)) 19 15 (189,114);Branch (40301%num) (30795%num) (40304%num) (Some (40303%num)) 19 15 (189,113);Branch (40303%num) (31021%num) (40306%num) (Some (40305%num)) 19 15 (189,112);Branch (40305%num) (31377%num) (40308%num) (Some (40307%num)) 19 15 (189,111);Branch (40307%num) (31682%num) (40310%num) (Some (40309%num)) 19 15 (189,110);Branch (40309%num) (32041%num) (40312%num) (Some (40311%num)) 19 15 (189,109);Branch (40311%num) (32400%num) (40314%num) (Some (40313%num)) 19 15 (189,108);Branch (40313%num) (32743%num) (40316%num) (Some (40315%num)) 19 15 (189,107);Branch (40315%num) (32768%num) (40318%num) (Some (40317%num)) 19 15 (189,106);Branch (40317%num) (32793%num) (40320%num) (Some (40319%num)) 19 15 (189,105);Branch (40319%num) (32818%num) (40322%num) (Some (40321%num)) 19 15 (189,104);Branch (40321%num) (32843%num) (40324%num) (Some (40323%num)) 19 15 (189,103);Branch (40323%num) (32868%num) (40326%num) (Some (40325%num)) 19 15 (189,102);Branch (40325%num) (32893%num) (40328%num) (Some (40327%num)) 19 15 (189,101);Branch (40327%num) (33131%num) (40330%num) (Some (40329%num)) 19 15 (189,100);Branch (40329%num) (33211%num) (40332%num) (Some (40331%num)) 19 15 (189,99);Branch (40331%num) (33289%num) (40334%num) (Some (40333%num)) 19 15 (189,98);Branch (40333%num) (33367%num) (40336%num) (Some (40335%num)) 19 15 (189,97);Branch (40335%num) (33445%num) (40338%num) (Some (40337%num)) 19 15 (189,96);Branch (40337%num) (33522%num) (40340%num) (Some (40339%num)) 19 15 (189,95);Branch (40339%num) (33599%num) (40342%num) (Some (40341%num)) 19 15 (189,94);Branch (40341%num) (33676%num) (40344%num) (Some (40343%num)) 19 15 (189,93);Branch (40343%num) (33754%num) (40346%num) (Some (40345%num)) 19 15 (189,92);Branch (40345%num) (33834%num) (40348%num) (Some (40347%num)) 19 15 (189,91);Branch (40347%num) (34051%num) (40350%num) (Some (40349%num)) 19 15 (189,90);Branch (40349%num) (34128%num) (40352%num) (Some (40351%num)) 19 15 (189,89);Branch (40351%num) (34203%num) (40354%num) (Some (40353%num)) 19 15 (189,88);Branch (40353%num) (34278%num) (40356%num) (Some (40355%num)) 19 15 (189,87);Branch (40355%num) (34352%num) (40358%num) (Some (40357%num)) 19 15 (189,86);Branch (40357%num) (34426%num) (40360%num) (Some (40359%num)) 19 15 (189,85);Branch (40359%num) (34500%num) (40362%num) (Some (40361%num)) 19 15 (189,84);Branch (40361%num) (34575%num) (40364%num) (Some (40363%num)) 19 15 (189,83);Branch (40363%num) (34651%num) (40365%num) None 19 15 (189,82)].
Definition rows1 : seq branch := [::Branch (36354%num) (22386%num) (36356%num) (Some (36355%num)) 24 20 (223,79);Branch (36355%num) (22472%num) (36358%num) (Some (36357%num)) 24 20 (223,78);Branch (36357%num) (22568%num) (36360%num) (Some (36359%num)) 24 20 (223,77);Branch (36359%num) (22654%num) (36362%num) (Some (36361%num)) 24 20 (223,76);Branch (36361%num) (22754%num) (36364%num) (Some (36363%num)) 24 20 (223,75);Branch (36363%num) (22838%num) (36366%num) (Some (36365%num)) 24 20 (223,74);Branch (36365%num) (22919%num) (36368%num) (Some (36367%num)) 24 20 (223,73);Branch (36367%num) (23013%num) (36370%num) (Some (36369%num)) 24 20 (223,72);Branch (36369%num) (23094%num) (36372%num) (Some (36371%num)) 24 20 (223,71);Branch (36371%num) (23191%num) (36374%num) (Some (36373%num)) 24 20 (223,70);Branch (36373%num) (23269%num) (36376%num) (Some (36375%num)) 24 20 (223,69);Branch (36375%num) (23352%num) (36378%num) (Some (36377%num)) 24 20 (223,68);Branch (36377%num) (23433%num) (36380%num) (Some (36379%num)) 24 20 (223,67);Branch (36379%num) (24549%num) (36382%num) (Some (36381%num)) 6 2 (223,66);Branch (36381%num) (25679%num) (36384%num) (Some (36383%num)) 6 2 (223,65);Branch (36383%num) (25755%num) (36386%num) (Some (36385%num)) 6 2 (223,64);Branch (36385%num) (26790%num) (36388%num) (Some (36387%num)) 6 2 (223,63);Branch (36387%num) (26805%num) (36390%num) (Some (36389%num)) 6 2 (223,62);Branch (36389%num) (27562%num) (36392%num) (Some (36391%num)) 6 2 (223,61);Branch (36391%num) (28098%num) (36394%num) (Some (36393%num)) 24 20 (223,60);Branch (36393%num) (29060%num) (36396%num) (Some (36395%num)) 24 20 (223,59);Branch (36395%num) (29145%num) (36398%num) (Some (36397%num)) 24 20 (223,58);Branch (36397%num) (29230%num) (36400%num) (Some (36399%num)) 24 20 (223,57);Branch (36399%num) (29314%num) (36402%num) (Some (36401%num)) 24 20 (223,56);Branch (36401%num) (29398%num) (36404%num) (Some (36403%num)) 24 20 (223,55);Branch (36403%num) (29483%num) (36406%num) (Some (36405%num)) 24 20 (223,54);Branch (36405%num) (29563%num) (36408%num) (Some (36407%num)) 24 20 (223,53);Branch (36407%num) (29641%num) (36410%num) (Some (36409%num)) 24 20 (223,52);Branch (36409%num) (30298%num) (36412%num) (Some (36411%num)) 24 20 (223,51);Branch (36411%num) (30547%num) (36414%num) (Some (36413%num)) 24 20 (223,50);Branch (36413%num) (30795%num) (36416%num) (Some (36415%num)) 24 20 (223,49);Branch (36415%num) (32743%num) (36418%num) (Some (36417%num)) 24 20 (223,48);Branch (36417%num) (32768%num) (36420%num) (Some (36419%num)) 24 20 (223,47);Branch (36419%num) (32793%num) (36422%num) (Some (36421%num)) 24 20 (223,46);Branch (36421%num) (32818%num) (36424%num) (Some (36423%num)) 24 20 (223,45);Branch (36423%num) (32843%num) (36426%num) (Some (36425%num)) 24 20 (223,44);Branch (36425%num) (32868%num) (36428%num) (Some (36427%num)) 24 20 (223,43);Branch (36427%num) (33131%num) (36430%num) (Some (36429%num)) 24 20 (223,42);Branch (36429%num) (33211%num) (36432%num) (Some (36431%num)) 24 20 (223,41);Branch (36431%num) (33289%num) (36434%num) (Some (36433%num)) 24 20 (223,40);Branch (36433%num) (33367%num) (36436%num) (Some (36435%num)) 24 20 (223,39);Branch (36435%num) (33445%num) (36438%num) (Some (36437%num)) 24 20 (223,38);Branch (36437%num) (33522%num) (36440%num) (Some (36439%num)) 24 20 (223,37);Branch (36439%num) (33599%num) (36442%num) (Some (36441%num)) 24 20 (223,36);Branch (36441%num) (33676%num) (36444%num) (Some (36443%num)) 24 20 (223,35);Branch (36443%num) (33754%num) (36446%num) (Some (36445%num)) 24 20 (223,34);Branch (36445%num) (33834%num) (36447%num) None 24 20 (223,33)].
Definition rows right := if right then rows1 else rows0.
Definition hi right := if right then 24 else 19.
Definition lo right := if right then 20 else 15.
Definition enabled right : VarOrder.T := if right then (36353%num) else (40181%num).
Definition output right : VarOrder.T := if right then (36247%num) else (21679%num).
Definition root right : VarOrder.T := if right then (36354%num) else (40182%num).
Definition tail_expr n := match n with Some id=>@Eref VarOrder.T id|None=>@Econst VarOrder.T(Fuint 5)(zeros 5) end.
Definition statement r := @Snode VarOrder.T(sink r)(@Emux VarOrder.T(@Eref VarOrder.T(control r))(@Eref VarOrder.T(leaf r))(tail_expr(next r))).
Definition root_of rs := match rs with [::]=>None|r::_=>Some(sink r) end.
Fixpoint connected rs := match rs with [::]=>true|r::rest=>(next r==root_of rest)&&connected rest end.
Definition tail_value store n := match n with Some id=>Store.acc id store|None=>zeros 5 end.
Definition ready store r := Store.acc(sink r)store=LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc(control r)store) then tail_value store(next r) else Store.acc(leaf r)store).
Definition evaluate store rs := foldr(fun r rest=>LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc(control r)store) then rest else Store.acc(leaf r)store))(zeros 5)rs.
Lemma tree_evaluate store rs : List.Forall(ready store)rs -> connected rs=true -> tail_value store(root_of rs)=evaluate store rs.
Proof.
 intro Ready. induction Ready as [|r rest Head Tail IH];first reflexivity.
 move/andP=>[/eqP Next Linked]. cbn[root_of tail_value]. rewrite Head Next (IH Linked). reflexivity.
Qed.
Lemma evaluate_selected store rs word : size word=5 ->
 List.Forall(fun r=>is_zero(Store.acc(control r)store)=false -> Store.acc(leaf r)store=word)rs ->
 (exists r,List.In r rs /\ is_zero(Store.acc(control r)store)=false) ->evaluate store rs=word.
Proof.
 intro Width. induction rs as [|r rest IH];intros Ready Selected.
 - destruct Selected as [r [Member _]]. contradiction.
 - have Head:=List.Forall_inv Ready. have Tail:=List.Forall_inv_tail Ready.
   change(LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc(control r)store) then evaluate store rest else Store.acc(leaf r)store)=word).
   case Zero:(is_zero(Store.acc(control r)store)).
   + have Rest:exists x,List.In x rest /\ is_zero(Store.acc(control x)store)=false.
     { destruct Selected as [x [[Same|Member] Active]].
       - subst x. rewrite Zero in Active. discriminate Active.
       - exists x. exact(conj Member Active). }
     rewrite (IH Tail Rest). exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
   + rewrite (Head Zero). exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Lemma connected_rows right : connected(rows right)=true.
Proof. destruct right;vm_compute;reflexivity. Qed.
Lemma root_rows right : root_of(rows right)=Some(root right).
Proof. destruct right;reflexivity. Qed.
Definition checked_row r := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position(position r)=true /\ reference_type_position_statement(position r)=statement r.
Lemma checked_rows right : List.Forall checked_row(rows right).
Proof. destruct right;unfold rows,rows0,rows1;repeat (apply List.Forall_cons;[split;vm_compute;reflexivity|]);constructor. Qed.
Lemma leaf_members right : List.Forall(fun r=>List.In (leaf r,field_hi r,field_lo r) ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaves)(rows right).
Proof.
 have Checked:all(fun r=>(leaf r,field_hi r,field_lo r) \in ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.leaves)(rows right)=true.
 { destruct right;vm_compute;reflexivity. }
 apply List.Forall_forall. intros r RM.
 exact(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ Checked RM)).
Qed.
Definition standard right r := (field_hi r==hi right)&&(field_lo r==lo right).
Lemma nonstandard_guards right : all(fun r=>standard right r || (control r \in map ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.class_id ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.compressed_rows))(rows right)=true.
Proof. destruct right;vm_compute;reflexivity. Qed.
Definition targets right := [::root right;enabled right;output right]++flatten(map(fun r=>[::sink r;leaf r]++match next r with Some id=>[::id]|None=>[::] end)(rows right)).
Lemma target_types right : check_type_targets(targets right)(Fuint 5)(propagate_node_types ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes(frontier_type_table [::]))=true.
Proof. destruct right;vm_compute;reflexivity. Qed.
Definition supported right f := if right then match f with ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F0|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F1|ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F2=>true|_=>false end else ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f.
Lemma supported_ordinary right f : supported right f=true -> ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true.
Proof. destruct right,f;intro Supported;try discriminate Supported;reflexivity. Qed.
Lemma selected_member right f : supported right f=true -> ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f \in map control(rows right)=true.
Proof. destruct right,f;vm_compute;intro Supported;try discriminate Supported;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes.
Lemma source_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right id :
 List.In id(targets right) -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
Proof.
 intro Member. apply(checked_type_targets_sound [::] ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes (targets right)(Fuint 5)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - constructor.
 - apply(formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_type_nodes).
   apply List.Forall_forall. intros st InNodes.
   have Tag:=TFN.all_list_member _ _ _ _ ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_tags InNodes.
   have Actual:=ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.source_member st InNodes.
   destruct st;try discriminate Tag. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact(target_types right).
 - exact Member.
Qed.
Lemma row_target right r id : List.In r(rows right) -> List.In id([::sink r;leaf r]++match next r with Some x=>[::x]|None=>[::] end) -> List.In id(targets right).
Proof.
 intros RM IM. unfold targets. apply List.in_or_app. right. apply List.in_concat.
 exists([::sink r;leaf r]++match next r with Some x=>[::x]|None=>[::] end). split;last exact IM. exact(List.in_map _ _ _ RM).
Qed.
Lemma row_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right r : List.In r(rows right) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(sink r)
 (@Emux VarOrder.T(@Eref VarOrder.T(control r))(@Eref VarOrder.T(leaf r))(tail_expr(next r))).
Proof.
 intro RM. have [Valid Same]:=proj1(List.Forall_forall _ _)(checked_rows right) r RM.
 have Member:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (position r) Valid.
 rewrite Same in Member. apply(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Member.
Qed.
Lemma row_value {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right r : List.In r(rows right) -> ready(ActualRegisterLane.ActualRegisterLane.lane_store view)r.
Proof.
 intro RM. have Equation:=row_equation view right r RM.
 have LeftType:=source_type view right (leaf r)(row_target right r _ RM (or_intror(or_introl Logic.eq_refl))).
 have Free:LoFormalExpr.LoFormalExpr.invalid_free(@Emux VarOrder.T(@Eref VarOrder.T(control r))(@Eref VarOrder.T(leaf r))(tail_expr(next r)))=true by destruct(next r);reflexivity.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ Equation Free.
 unfold ready. destruct(next r) as [id|] eqn:Next.
 - have RightType:TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
   { apply(source_type view right). apply(row_target right r _ RM). rewrite Next. exact(or_intror(or_intror(or_introl Logic.eq_refl))). }
   cbn[tail_expr LoFirrtl.type_of_fexpr] in Value. rewrite LeftType RightType in Value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr] in Value. rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
   cbn[Nat.max] in Value. rewrite !subnn !zext0 in Value.
   cbn[tail_value]. destruct(is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Value.
 - cbn[tail_expr LoFirrtl.type_of_fexpr] in Value. rewrite LeftType in Value.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
   cbn[LoFirrtl.type_of_fexpr] in Value. rewrite LeftType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
   cbn[Nat.max] in Value. rewrite !subnn !zext0 in Value.
   cbn[tail_value]. destruct(is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view)));exact Value.
Qed.
Lemma active_leaf {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right r :
 List.In r(rows right) -> low 2(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(leaf r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract(hi right)(lo right)(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros RM Low Active.
 have LM:=proj1(List.Forall_forall _ _)(leaf_members right) r RM.
 have Leaf:=proj1(List.Forall_forall _ _)(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.all_leaves view) _ LM.
 have Class:=TFN.all_list_member _ _ _ _ (nonstandard_guards right) RM.
 move/orP:Class=>[Standard|Compressed].
 - move/andP:Standard=>[/eqP Hi /eqP Lo]. cbn in Leaf. by rewrite Hi Lo in Leaf.
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Compressed.
   apply List.in_map_iff in Member as [row [Same Member]].
   have FalseGuard:=ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.compressed_guard_false row view Member Low.
   rewrite Same in FalseGuard. rewrite FalseGuard in Active. discriminate Active.
Qed.
Theorem tree_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right f :
 supported right f=true -> is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(root right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract(hi right)(lo right)(Store.acc(14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Active.
 have Low:=ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary_low_bits f view (supported_ordinary right f Supported) Active.
 have Ready:List.Forall(ready(ActualRegisterLane.ActualRegisterLane.lane_store view))(rows right).
 { apply List.Forall_forall. intros r RM. exact(row_value view right r RM). }
 have Tree:=tree_evaluate _ _ Ready (connected_rows right).
 rewrite root_rows in Tree. cbn[tail_value] in Tree. rewrite Tree. apply evaluate_selected.
 - rewrite size_extract. destruct right;reflexivity.
 - apply List.Forall_forall. intros r RM. exact(active_leaf view right r RM Low).
 - have Member:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (selected_member right f Supported).
   apply List.in_map_iff in Member as [r [Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.

Lemma gate_member right : List.In (@Snode VarOrder.T(enabled right)(@Emux VarOrder.T(@Eref VarOrder.T(9772%num))(@Eref VarOrder.T(root right))(@Econst VarOrder.T(Fuint 5)(zeros 5)))) lo_module_0_stmts.
Proof.
 destruct right.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (223,80) Logic.eq_refl).
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (190,46) Logic.eq_refl).
Qed.
Lemma output_member right : List.In (@Snode VarOrder.T(output right)(@Eref VarOrder.T(enabled right))) lo_module_0_stmts.
Proof.
 destruct right.
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (223,81) Logic.eq_refl).
 - exact(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (190,47) Logic.eq_refl).
Qed.
Theorem actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) right f :
 supported right f=true -> is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(output right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract(hi right)(lo right)(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Supported Active.
 have [Valid [_ Instruction]]:=ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.active_instruction f view Active.
 have Tree:=tree_field view right f Supported Active.
 have RootType:=source_type view right (root right)(or_introl Logic.eq_refl).
 have EnableType:=source_type view right (enabled right)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (gate_member right)).
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType in Gate.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Valid in Gate.
 change(Store.acc(enabled right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 5)(zext 0(Store.acc(root right)(ActualRegisterLane.ActualRegisterLane.lane_store view)))) in Gate.
 rewrite zext0 Tree in Gate.
 have Fit:forall word,LoCircuit.LoCircuit.fit(Fuint 5)(extract(hi right)(lo right)word)=extract(hi right)(lo right)word.
 { intro word. destruct right.
   - exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 24 20 word).
   - exact(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.fit_extract 19 15 word). }
 rewrite Fit in Gate.
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (output_member right)).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Gate Fit Instruction in Output.
 rewrite Output. apply ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low. destruct right;reflexivity.
Qed.
Print Assumptions tree_field.
Print Assumptions actual_field.
End ReferenceRFStandardSources.
