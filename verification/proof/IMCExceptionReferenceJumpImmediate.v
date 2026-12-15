From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceMSequentialPCTypes ReferenceImmediateMuxSemantics ReferenceJALGuardExclusion
 ReferenceBranchGuardExclusion ReferenceRFSharedTypeCertificates.
Module IMCExceptionReferenceJumpImmediate.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.
Local Notation pc_nodes := ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes.
Local Notation pc_fields := ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields.
Local Notation targets := ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.targets.
Local Notation listed := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
Definition transfer_keys:seq VarOrder.T := [::32743%num;32768%num;32793%num;32818%num;32843%num;32868%num;33018%num].
Definition skipped:seq VarOrder.T := [::15269%num;15276%num;16207%num;17133%num;18066%num;18992%num;19917%num;20856%num;20863%num;20870%num;21070%num;23817%num;23905%num;24204%num;24549%num;24778%num;25830%num;25944%num;26061%num;26176%num;26604%num;26682%num;26736%num;26816%num;26832%num;26844%num;27167%num;27562%num;27790%num;28098%num;28347%num;28704%num;29719%num;29801%num;29881%num;29962%num;30039%num;30114%num;30189%num;30269%num;30276%num;30289%num;30298%num;30547%num;30795%num;31021%num;31377%num;31682%num;32041%num;32400%num;32893%num].
Lemma cover : all (fun id=>(id \in targets) && (id \notin transfer_keys)) skipped=true.
Proof. vm_compute. reflexivity. Qed.

(* Reuse the existing architectural PC node set and type propagation.
   The mixed-width concatenations need the small payload widths too. *)
Definition fields:seq (VarOrder.T*fgtyp) := [::(14718%num,Fuint 64);(23896%num,Fuint 64);(39351%num,Fuint 64);(39352%num,Fuint 64);(39353%num,Fuint 64);(39354%num,Fuint 64);(39355%num,Fuint 64);(39356%num,Fuint 64);(39357%num,Fuint 64);(39358%num,Fuint 64);(39359%num,Fuint 64);(39360%num,Fuint 64);(39361%num,Fuint 64);(39362%num,Fuint 64);(39363%num,Fuint 64);(39364%num,Fuint 64);(39365%num,Fuint 64);(39366%num,Fuint 64);(39367%num,Fuint 64);(39368%num,Fuint 64);(39369%num,Fuint 64);(39370%num,Fuint 64);(39371%num,Fuint 64);(39372%num,Fuint 64);(39373%num,Fuint 64);(39374%num,Fuint 64);(39375%num,Fuint 64);(39376%num,Fuint 64);(39377%num,Fuint 64);(39378%num,Fuint 64);(39379%num,Fuint 64);(39380%num,Fuint 64);(39381%num,Fuint 64);(39382%num,Fuint 64);(39383%num,Fuint 64);(39384%num,Fuint 64);(39385%num,Fuint 64);(39386%num,Fuint 64);(39387%num,Fuint 64);(39388%num,Fuint 6);(39389%num,Fuint 64);(39390%num,Fuint 6);(39391%num,Fuint 64);(39392%num,Fuint 6);(39393%num,Fuint 64);(39394%num,Fuint 64);(39395%num,Fuint 64);(39396%num,Fuint 64);(39397%num,Fuint 64);(39398%num,Fuint 64);(39399%num,Fuint 64);(39400%num,Fuint 64);(39401%num,Fuint 64);(39402%num,Fuint 64);(39403%num,Fuint 64);(39404%num,Fuint 64);(39405%num,Fuint 64);(39406%num,Fuint 64);(39407%num,Fuint 64);(39408%num,Fuint 64);(39409%num,Fuint 64);(39410%num,Fuint 64);(39411%num,Fuint 64);(39412%num,Fuint 64);(39413%num,Fuint 64);(39414%num,Fuint 64);(39415%num,Fuint 64);(39416%num,Fuint 64);(39417%num,Fuint 64);(39418%num,Fuint 64);(39419%num,Fuint 64);(39420%num,Fuint 64);(39421%num,Fuint 64);(39422%num,Fuint 64);(39423%num,Fuint 64);(39424%num,Fuint 64);(39425%num,Fuint 64);(39426%num,Fuint 64);(39427%num,Fuint 64);(39428%num,Fuint 64);(39429%num,Fuint 64);(39430%num,Fuint 64);(39431%num,Fuint 64);(39432%num,Fuint 64);(39433%num,Fuint 64);(39434%num,Fuint 64);(39435%num,Fuint 64);(39436%num,Fuint 64);(39437%num,Fuint 64);(39438%num,Fuint 64);(39439%num,Fuint 64);(39440%num,Fuint 64);(39441%num,Fuint 64);(39442%num,Fuint 64);(39443%num,Fuint 64);(39444%num,Fuint 64);(39445%num,Fuint 64);(39446%num,Fuint 64);(39447%num,Fuint 64);(39448%num,Fuint 64);(39449%num,Fuint 64);(39450%num,Fuint 64);(39451%num,Fuint 64);(39452%num,Fuint 64);(39453%num,Fuint 64);(39454%num,Fuint 64);(39455%num,Fuint 64);(39456%num,Fuint 64);(39457%num,Fuint 64);(39458%num,Fuint 64);(39459%num,Fuint 64);(39460%num,Fuint 64);(39461%num,Fuint 64);(39462%num,Fuint 64);(39463%num,Fuint 64);(39464%num,Fuint 64);(39465%num,Fuint 64);(39466%num,Fuint 64);(39467%num,Fuint 64);(39468%num,Fuint 64);(39534%num,Fuint 21);(39535%num,Fuint 43);(39538%num,Fuint 11);(39539%num,Fuint 10);(39540%num,Fuint 10);(39559%num,Fuint 13);(39560%num,Fuint 51);(39563%num,Fuint 5);(39564%num,Fuint 8);(39565%num,Fuint 4);(39569%num,Fuint 13);(39570%num,Fuint 51);(39573%num,Fuint 5);(39574%num,Fuint 8);(39576%num,Fuint 13);(39577%num,Fuint 51);(39580%num,Fuint 5);(39581%num,Fuint 8);(39583%num,Fuint 13);(39584%num,Fuint 51);(39587%num,Fuint 5);(39588%num,Fuint 8);(39590%num,Fuint 13);(39591%num,Fuint 51);(39594%num,Fuint 5);(39595%num,Fuint 8);(39597%num,Fuint 13);(39598%num,Fuint 51);(39601%num,Fuint 5);(39602%num,Fuint 8)].
Definition checked :=
 let table:=propagate_node_types pc_nodes (frontier_type_table pc_fields) in
 all (fun f=>check_type_targets [::f.1] f.2 table) fields.
Lemma certificate : checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc
 ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.nodes
 ReferenceArchitecturalPCNextTypes.ReferenceArchitecturalPCNextTypes.fields.
Definition even_word (word:bits) := exists rest:bits,word=false::rest.
Lemma even_fit w word : even_word word -> even_word (LoCircuit.LoCircuit.fit (Fuint w.+1) word).
Proof.
 move=>[rest ->]. rewrite fit_uint_low low_cons. by eexists.
Qed.
Lemma even_cat w prefix suffix : even_word prefix ->
 even_word (LoCircuit.LoCircuit.fit (Fuint w.+1) (prefix ++ suffix)).
Proof. move=>[rest ->]. apply even_fit. by eexists. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Lemma field id w : (id,Fuint w) \in fields -> TE.vtyp id te=Fuint w.
Proof.
 move=>Member.
 have C:check_type_targets [::id] (Fuint w) (propagate_node_types pc_nodes (frontier_type_table pc_fields))=true.
 { have Verified:=certificate. unfold checked in Verified.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Verified (listed _ _ _ Member)). }
 exact (ReferenceMSequentialPCTypes.ReferenceMSequentialPCTypes.actual_types [::id] (Fuint w) C view id (or_introl Logic.eq_refl)).
Qed.

Lemma other_inactive key :
 key \in transfer_keys -> is_zero (Store.acc key s)=false ->
 forall id,id \in skipped -> is_zero (Store.acc id s)=true.
Proof.
 move=>Member Active id Skip.
 have F:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ cover (listed _ _ _ Skip).
 move/andP:F=>[In Out]. have M:=listed _ _ _ In.
 have Diff:id!=key by apply/eqP; move=>Eq; subst id; by rewrite Member in Out.
 have Keys:=listed _ _ _ Member. unfold transfer_keys in Keys.
 move:Keys=>[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; subst key.
 - have Off:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 5 view Logic.eq_refl Active id M Diff. by rewrite Off.
 - have Off:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 3 view Logic.eq_refl Active id M Diff. by rewrite Off.
 - have Off:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 4 view Logic.eq_refl Active id M Diff. by rewrite Off.
 - have Off:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 2 view Logic.eq_refl Active id M Diff. by rewrite Off.
 - have Off:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 1 view Logic.eq_refl Active id M Diff. by rewrite Off.
 - have Off:=ReferenceBranchGuardExclusion.ReferenceBranchGuardExclusion.family_excludes 0 view Logic.eq_refl Active id M Diff. by rewrite Off.
 - have Off:=ReferenceJALGuardExclusion.ReferenceJALGuardExclusion.family_excludes tt view Logic.eq_refl Active id M Diff. by rewrite Off.
Qed.
Lemma skip pos dst guard a b aw :
 reference_type_position_statement pos=@Snode VarOrder.T dst
   (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 valid_position pos=true -> (a,Fuint aw) \in fields -> (b,Fuint 64) \in fields ->
 maxn aw 64= 64 -> Nat.max aw 64= 64 ->
 is_zero (Store.acc guard s)=true -> even_word (Store.acc b s) -> even_word (Store.acc dst s).
Proof.
 move=>E P A B Max M Off H.
 rewrite (inactive_mux view pos dst guard a b aw 64 E P (field _ _ A) (field _ _ B) Max M Off).
 exact (even_fit 63 _ H).
Qed.
Lemma arm pos dst guard a b :
 reference_type_position_statement pos=@Snode VarOrder.T dst
   (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T a) (@Eref VarOrder.T b)) ->
 valid_position pos=true -> (a,Fuint 64) \in fields -> (b,Fuint 64) \in fields ->
 even_word (Store.acc a s) -> (is_zero (Store.acc guard s)=true -> even_word (Store.acc b s)) ->
 even_word (Store.acc dst s).
Proof.
 move=>E P A B Hit Miss. case G:(is_zero (Store.acc guard s)).
 - exact (skip pos dst guard a b 64 E P A B Logic.eq_refl Logic.eq_refl G (Miss G)).
 rewrite (active_mux view pos dst guard a b 64 E P (field _ _ A) (field _ _ B) G).
 exact (even_fit 63 _ Hit).
Qed.

(* Each immediate's least significant payload starts with a literal zero,
   then goes through two further concatenations. No upper bit is fixed. *)
Lemma payload_32743 : even_word (Store.acc 39454%num s).
Proof.
 have [_ V39601]:=node_legacy _ _ _ _ _ _ _ (equation view (195,94) 39601%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39601. cbn[LoFirrtl.type_of_fexpr] in V39601.
 rewrite (field 39565%num 4 Logic.eq_refl) in V39601.
 change (Store.acc 39601%num s=LoCircuit.LoCircuit.fit (Fuint 5) ([::false] ++ Store.acc 39565%num s)) in V39601.
 have E39601:even_word (Store.acc 39601%num s).
 { rewrite V39601. apply (even_cat 4 ([::false]) (Store.acc 39565%num s)). by eexists. }
 have [_ V39597]:=node_legacy _ _ _ _ _ _ _ (equation view (195,95) 39597%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39597. cbn[LoFirrtl.type_of_fexpr] in V39597.
 rewrite (field 39602%num 8 Logic.eq_refl) (field 39601%num 5 Logic.eq_refl) in V39597.
 change (Store.acc 39597%num s=LoCircuit.LoCircuit.fit (Fuint 13) (Store.acc 39601%num s ++ Store.acc 39602%num s)) in V39597.
 have E39597:even_word (Store.acc 39597%num s).
 { rewrite V39597. apply (even_cat 12 (Store.acc 39601%num s) (Store.acc 39602%num s)). exact E39601. }
 have [_ V39454]:=node_legacy _ _ _ _ _ _ _ (equation view (195,99) 39454%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39454. cbn[LoFirrtl.type_of_fexpr] in V39454.
 rewrite (field 39598%num 51 Logic.eq_refl) (field 39597%num 13 Logic.eq_refl) in V39454.
 change (Store.acc 39454%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39597%num s ++ Store.acc 39598%num s)) in V39454.
 have E39454:even_word (Store.acc 39454%num s).
 { rewrite V39454. apply (even_cat 63 (Store.acc 39597%num s) (Store.acc 39598%num s)). exact E39597. }
 exact E39454.
Qed.
Lemma payload_32768 : even_word (Store.acc 39456%num s).
Proof.
 have [_ V39594]:=node_legacy _ _ _ _ _ _ _ (equation view (195,102) 39594%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39594. cbn[LoFirrtl.type_of_fexpr] in V39594.
 rewrite (field 39565%num 4 Logic.eq_refl) in V39594.
 change (Store.acc 39594%num s=LoCircuit.LoCircuit.fit (Fuint 5) ([::false] ++ Store.acc 39565%num s)) in V39594.
 have E39594:even_word (Store.acc 39594%num s).
 { rewrite V39594. apply (even_cat 4 ([::false]) (Store.acc 39565%num s)). by eexists. }
 have [_ V39590]:=node_legacy _ _ _ _ _ _ _ (equation view (195,103) 39590%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39590. cbn[LoFirrtl.type_of_fexpr] in V39590.
 rewrite (field 39595%num 8 Logic.eq_refl) (field 39594%num 5 Logic.eq_refl) in V39590.
 change (Store.acc 39590%num s=LoCircuit.LoCircuit.fit (Fuint 13) (Store.acc 39594%num s ++ Store.acc 39595%num s)) in V39590.
 have E39590:even_word (Store.acc 39590%num s).
 { rewrite V39590. apply (even_cat 12 (Store.acc 39594%num s) (Store.acc 39595%num s)). exact E39594. }
 have [_ V39456]:=node_legacy _ _ _ _ _ _ _ (equation view (195,107) 39456%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39456. cbn[LoFirrtl.type_of_fexpr] in V39456.
 rewrite (field 39591%num 51 Logic.eq_refl) (field 39590%num 13 Logic.eq_refl) in V39456.
 change (Store.acc 39456%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39590%num s ++ Store.acc 39591%num s)) in V39456.
 have E39456:even_word (Store.acc 39456%num s).
 { rewrite V39456. apply (even_cat 63 (Store.acc 39590%num s) (Store.acc 39591%num s)). exact E39590. }
 exact E39456.
Qed.
Lemma payload_32793 : even_word (Store.acc 39458%num s).
Proof.
 have [_ V39587]:=node_legacy _ _ _ _ _ _ _ (equation view (195,110) 39587%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39587. cbn[LoFirrtl.type_of_fexpr] in V39587.
 rewrite (field 39565%num 4 Logic.eq_refl) in V39587.
 change (Store.acc 39587%num s=LoCircuit.LoCircuit.fit (Fuint 5) ([::false] ++ Store.acc 39565%num s)) in V39587.
 have E39587:even_word (Store.acc 39587%num s).
 { rewrite V39587. apply (even_cat 4 ([::false]) (Store.acc 39565%num s)). by eexists. }
 have [_ V39583]:=node_legacy _ _ _ _ _ _ _ (equation view (195,111) 39583%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39583. cbn[LoFirrtl.type_of_fexpr] in V39583.
 rewrite (field 39588%num 8 Logic.eq_refl) (field 39587%num 5 Logic.eq_refl) in V39583.
 change (Store.acc 39583%num s=LoCircuit.LoCircuit.fit (Fuint 13) (Store.acc 39587%num s ++ Store.acc 39588%num s)) in V39583.
 have E39583:even_word (Store.acc 39583%num s).
 { rewrite V39583. apply (even_cat 12 (Store.acc 39587%num s) (Store.acc 39588%num s)). exact E39587. }
 have [_ V39458]:=node_legacy _ _ _ _ _ _ _ (equation view (195,115) 39458%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39458. cbn[LoFirrtl.type_of_fexpr] in V39458.
 rewrite (field 39584%num 51 Logic.eq_refl) (field 39583%num 13 Logic.eq_refl) in V39458.
 change (Store.acc 39458%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39583%num s ++ Store.acc 39584%num s)) in V39458.
 have E39458:even_word (Store.acc 39458%num s).
 { rewrite V39458. apply (even_cat 63 (Store.acc 39583%num s) (Store.acc 39584%num s)). exact E39583. }
 exact E39458.
Qed.
Lemma payload_32818 : even_word (Store.acc 39460%num s).
Proof.
 have [_ V39580]:=node_legacy _ _ _ _ _ _ _ (equation view (195,118) 39580%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39580. cbn[LoFirrtl.type_of_fexpr] in V39580.
 rewrite (field 39565%num 4 Logic.eq_refl) in V39580.
 change (Store.acc 39580%num s=LoCircuit.LoCircuit.fit (Fuint 5) ([::false] ++ Store.acc 39565%num s)) in V39580.
 have E39580:even_word (Store.acc 39580%num s).
 { rewrite V39580. apply (even_cat 4 ([::false]) (Store.acc 39565%num s)). by eexists. }
 have [_ V39576]:=node_legacy _ _ _ _ _ _ _ (equation view (195,119) 39576%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39576. cbn[LoFirrtl.type_of_fexpr] in V39576.
 rewrite (field 39581%num 8 Logic.eq_refl) (field 39580%num 5 Logic.eq_refl) in V39576.
 change (Store.acc 39576%num s=LoCircuit.LoCircuit.fit (Fuint 13) (Store.acc 39580%num s ++ Store.acc 39581%num s)) in V39576.
 have E39576:even_word (Store.acc 39576%num s).
 { rewrite V39576. apply (even_cat 12 (Store.acc 39580%num s) (Store.acc 39581%num s)). exact E39580. }
 have [_ V39460]:=node_legacy _ _ _ _ _ _ _ (equation view (195,123) 39460%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39460. cbn[LoFirrtl.type_of_fexpr] in V39460.
 rewrite (field 39577%num 51 Logic.eq_refl) (field 39576%num 13 Logic.eq_refl) in V39460.
 change (Store.acc 39460%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39576%num s ++ Store.acc 39577%num s)) in V39460.
 have E39460:even_word (Store.acc 39460%num s).
 { rewrite V39460. apply (even_cat 63 (Store.acc 39576%num s) (Store.acc 39577%num s)). exact E39576. }
 exact E39460.
Qed.
Lemma payload_32843 : even_word (Store.acc 39462%num s).
Proof.
 have [_ V39573]:=node_legacy _ _ _ _ _ _ _ (equation view (195,126) 39573%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39573. cbn[LoFirrtl.type_of_fexpr] in V39573.
 rewrite (field 39565%num 4 Logic.eq_refl) in V39573.
 change (Store.acc 39573%num s=LoCircuit.LoCircuit.fit (Fuint 5) ([::false] ++ Store.acc 39565%num s)) in V39573.
 have E39573:even_word (Store.acc 39573%num s).
 { rewrite V39573. apply (even_cat 4 ([::false]) (Store.acc 39565%num s)). by eexists. }
 have [_ V39569]:=node_legacy _ _ _ _ _ _ _ (equation view (195,127) 39569%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39569. cbn[LoFirrtl.type_of_fexpr] in V39569.
 rewrite (field 39574%num 8 Logic.eq_refl) (field 39573%num 5 Logic.eq_refl) in V39569.
 change (Store.acc 39569%num s=LoCircuit.LoCircuit.fit (Fuint 13) (Store.acc 39573%num s ++ Store.acc 39574%num s)) in V39569.
 have E39569:even_word (Store.acc 39569%num s).
 { rewrite V39569. apply (even_cat 12 (Store.acc 39573%num s) (Store.acc 39574%num s)). exact E39573. }
 have [_ V39462]:=node_legacy _ _ _ _ _ _ _ (equation view (196,3) 39462%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39462. cbn[LoFirrtl.type_of_fexpr] in V39462.
 rewrite (field 39570%num 51 Logic.eq_refl) (field 39569%num 13 Logic.eq_refl) in V39462.
 change (Store.acc 39462%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39569%num s ++ Store.acc 39570%num s)) in V39462.
 have E39462:even_word (Store.acc 39462%num s).
 { rewrite V39462. apply (even_cat 63 (Store.acc 39569%num s) (Store.acc 39570%num s)). exact E39569. }
 exact E39462.
Qed.
Lemma payload_32868 : even_word (Store.acc 39464%num s).
Proof.
 have [_ V39563]:=node_legacy _ _ _ _ _ _ _ (equation view (196,6) 39563%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39563. cbn[LoFirrtl.type_of_fexpr] in V39563.
 rewrite (field 39565%num 4 Logic.eq_refl) in V39563.
 change (Store.acc 39563%num s=LoCircuit.LoCircuit.fit (Fuint 5) ([::false] ++ Store.acc 39565%num s)) in V39563.
 have E39563:even_word (Store.acc 39563%num s).
 { rewrite V39563. apply (even_cat 4 ([::false]) (Store.acc 39565%num s)). by eexists. }
 have [_ V39559]:=node_legacy _ _ _ _ _ _ _ (equation view (196,7) 39559%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39559. cbn[LoFirrtl.type_of_fexpr] in V39559.
 rewrite (field 39564%num 8 Logic.eq_refl) (field 39563%num 5 Logic.eq_refl) in V39559.
 change (Store.acc 39559%num s=LoCircuit.LoCircuit.fit (Fuint 13) (Store.acc 39563%num s ++ Store.acc 39564%num s)) in V39559.
 have E39559:even_word (Store.acc 39559%num s).
 { rewrite V39559. apply (even_cat 12 (Store.acc 39563%num s) (Store.acc 39564%num s)). exact E39563. }
 have [_ V39464]:=node_legacy _ _ _ _ _ _ _ (equation view (196,11) 39464%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39464. cbn[LoFirrtl.type_of_fexpr] in V39464.
 rewrite (field 39560%num 51 Logic.eq_refl) (field 39559%num 13 Logic.eq_refl) in V39464.
 change (Store.acc 39464%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39559%num s ++ Store.acc 39560%num s)) in V39464.
 have E39464:even_word (Store.acc 39464%num s).
 { rewrite V39464. apply (even_cat 63 (Store.acc 39559%num s) (Store.acc 39560%num s)). exact E39559. }
 exact E39464.
Qed.
Lemma payload_33018 : even_word (Store.acc 39468%num s).
Proof.
 have [_ V39538]:=node_legacy _ _ _ _ _ _ _ (equation view (196,31) 39538%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref value_literal in V39538. cbn[LoFirrtl.type_of_fexpr] in V39538.
 rewrite (field 39540%num 10 Logic.eq_refl) in V39538.
 change (Store.acc 39538%num s=LoCircuit.LoCircuit.fit (Fuint 11) ([::false] ++ Store.acc 39540%num s)) in V39538.
 have E39538:even_word (Store.acc 39538%num s).
 { rewrite V39538. apply (even_cat 10 ([::false]) (Store.acc 39540%num s)). by eexists. }
 have [_ V39534]:=node_legacy _ _ _ _ _ _ _ (equation view (196,32) 39534%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39534. cbn[LoFirrtl.type_of_fexpr] in V39534.
 rewrite (field 39539%num 10 Logic.eq_refl) (field 39538%num 11 Logic.eq_refl) in V39534.
 change (Store.acc 39534%num s=LoCircuit.LoCircuit.fit (Fuint 21) (Store.acc 39538%num s ++ Store.acc 39539%num s)) in V39534.
 have E39534:even_word (Store.acc 39534%num s).
 { rewrite V39534. apply (even_cat 20 (Store.acc 39538%num s) (Store.acc 39539%num s)). exact E39538. }
 have [_ V39468]:=node_legacy _ _ _ _ _ _ _ (equation view (196,36) 39468%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary !value_ref in V39468. cbn[LoFirrtl.type_of_fexpr] in V39468.
 rewrite (field 39535%num 43 Logic.eq_refl) (field 39534%num 21 Logic.eq_refl) in V39468.
 change (Store.acc 39468%num s=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 39534%num s ++ Store.acc 39535%num s)) in V39468.
 have E39468:even_word (Store.acc 39468%num s).
 { rewrite V39468. apply (even_cat 63 (Store.acc 39534%num s) (Store.acc 39535%num s)). exact E39534. }
 exact E39468.
Qed.

Lemma selected key :
 key \in transfer_keys -> is_zero (Store.acc key s)=false ->
 even_word (Store.acc 39352%num s).
Proof.
 move=>In Active. have Other:=other_inactive key In Active.
 apply (skip (197,33) 39352%num 15269%num 39354%num 39353%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 15269%num Logic.eq_refl)).
 apply (skip (197,32) 39353%num 15276%num 39356%num 39355%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 15276%num Logic.eq_refl)).
 apply (skip (197,31) 39355%num 16207%num 39358%num 39357%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 16207%num Logic.eq_refl)).
 apply (skip (197,30) 39357%num 17133%num 39360%num 39359%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 17133%num Logic.eq_refl)).
 apply (skip (197,29) 39359%num 18066%num 39362%num 39361%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 18066%num Logic.eq_refl)).
 apply (skip (197,28) 39361%num 18992%num 39364%num 39363%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 18992%num Logic.eq_refl)).
 apply (skip (197,27) 39363%num 19917%num 39366%num 39365%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 19917%num Logic.eq_refl)).
 apply (skip (197,26) 39365%num 20856%num 39368%num 39367%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 20856%num Logic.eq_refl)).
 apply (skip (197,25) 39367%num 20863%num 39370%num 39369%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 20863%num Logic.eq_refl)).
 apply (skip (197,24) 39369%num 20870%num 39372%num 39371%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 20870%num Logic.eq_refl)).
 apply (skip (197,23) 39371%num 21070%num 39374%num 39373%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 21070%num Logic.eq_refl)).
 apply (skip (197,22) 39373%num 23817%num 39376%num 39375%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 23817%num Logic.eq_refl)).
 apply (skip (197,21) 39375%num 23905%num 39378%num 39377%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 23905%num Logic.eq_refl)).
 apply (skip (197,20) 39377%num 24204%num 39380%num 39379%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 24204%num Logic.eq_refl)).
 apply (skip (197,19) 39379%num 24549%num 39382%num 39381%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 24549%num Logic.eq_refl)).
 apply (skip (197,18) 39381%num 24778%num 39384%num 39383%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 24778%num Logic.eq_refl)).
 apply (skip (197,17) 39383%num 25830%num 39386%num 39385%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 25830%num Logic.eq_refl)).
 apply (skip (197,16) 39385%num 25944%num 39388%num 39387%num 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 25944%num Logic.eq_refl)).
 apply (skip (197,15) 39387%num 26061%num 39390%num 39389%num 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26061%num Logic.eq_refl)).
 apply (skip (197,14) 39389%num 26176%num 39392%num 39391%num 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26176%num Logic.eq_refl)).
 apply (skip (197,13) 39391%num 26604%num 39394%num 39393%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26604%num Logic.eq_refl)).
 apply (skip (197,12) 39393%num 26682%num 39396%num 39395%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26682%num Logic.eq_refl)).
 apply (skip (197,11) 39395%num 26736%num 39398%num 39397%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26736%num Logic.eq_refl)).
 apply (skip (197,10) 39397%num 26816%num 39400%num 39399%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26816%num Logic.eq_refl)).
 apply (skip (197,9) 39399%num 26832%num 39402%num 39401%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26832%num Logic.eq_refl)).
 apply (skip (197,8) 39401%num 26844%num 39404%num 39403%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 26844%num Logic.eq_refl)).
 apply (skip (197,7) 39403%num 27167%num 39406%num 39405%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 27167%num Logic.eq_refl)).
 apply (skip (197,6) 39405%num 27562%num 39408%num 39407%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 27562%num Logic.eq_refl)).
 apply (skip (197,5) 39407%num 27790%num 39410%num 39409%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 27790%num Logic.eq_refl)).
 apply (skip (197,4) 39409%num 28098%num 39412%num 39411%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 28098%num Logic.eq_refl)).
 apply (skip (197,3) 39411%num 28347%num 39414%num 39413%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 28347%num Logic.eq_refl)).
 apply (skip (197,2) 39413%num 28704%num 39416%num 39415%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 28704%num Logic.eq_refl)).
 apply (skip (197,1) 39415%num 29719%num 39418%num 39417%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 29719%num Logic.eq_refl)).
 apply (skip (197,0) 39417%num 29801%num 39420%num 39419%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 29801%num Logic.eq_refl)).
 apply (skip (196,127) 39419%num 29881%num 39422%num 39421%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 29881%num Logic.eq_refl)).
 apply (skip (196,126) 39421%num 29962%num 39424%num 39423%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 29962%num Logic.eq_refl)).
 apply (skip (196,125) 39423%num 30039%num 39426%num 39425%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30039%num Logic.eq_refl)).
 apply (skip (196,124) 39425%num 30114%num 39428%num 39427%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30114%num Logic.eq_refl)).
 apply (skip (196,123) 39427%num 30189%num 39430%num 39429%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30189%num Logic.eq_refl)).
 apply (skip (196,122) 39429%num 30269%num 39432%num 39431%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30269%num Logic.eq_refl)).
 apply (skip (196,121) 39431%num 30276%num 39434%num 39433%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30276%num Logic.eq_refl)).
 apply (skip (196,120) 39433%num 30289%num 39436%num 39435%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30289%num Logic.eq_refl)).
 apply (skip (196,119) 39435%num 30298%num 39438%num 39437%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30298%num Logic.eq_refl)).
 apply (skip (196,118) 39437%num 30547%num 39440%num 39439%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30547%num Logic.eq_refl)).
 apply (skip (196,117) 39439%num 30795%num 39442%num 39441%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 30795%num Logic.eq_refl)).
 apply (skip (196,116) 39441%num 31021%num 39444%num 39443%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 31021%num Logic.eq_refl)).
 apply (skip (196,115) 39443%num 31377%num 39446%num 39445%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 31377%num Logic.eq_refl)).
 apply (skip (196,114) 39445%num 31682%num 39448%num 39447%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 31682%num Logic.eq_refl)).
 apply (skip (196,113) 39447%num 32041%num 39450%num 39449%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 32041%num Logic.eq_refl)).
 apply (skip (196,112) 39449%num 32400%num 39452%num 39451%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 32400%num Logic.eq_refl)).
 apply (arm (196,111) 39451%num 32743%num 39454%num 39453%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_32743). move=>Z32743.
 apply (arm (196,110) 39453%num 32768%num 39456%num 39455%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_32768). move=>Z32768.
 apply (arm (196,109) 39455%num 32793%num 39458%num 39457%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_32793). move=>Z32793.
 apply (arm (196,108) 39457%num 32818%num 39460%num 39459%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_32818). move=>Z32818.
 apply (arm (196,107) 39459%num 32843%num 39462%num 39461%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_32843). move=>Z32843.
 apply (arm (196,106) 39461%num 32868%num 39464%num 39463%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_32868). move=>Z32868.
 apply (skip (196,105) 39463%num 32893%num 39466%num 39465%num 64 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl (Other 32893%num Logic.eq_refl)).
 apply (arm (196,104) 39465%num 33018%num 39468%num 39467%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl payload_33018). move=>Z33018.
 have Keys:=listed _ _ _ In. unfold transfer_keys in Keys.
 move:Keys=>[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; subst key.
 - by rewrite Z32743 in Active.
 - by rewrite Z32768 in Active.
 - by rewrite Z32793 in Active.
 - by rewrite Z32818 in Active.
 - by rewrite Z32843 in Active.
 - by rewrite Z32868 in Active.
 - by rewrite Z33018 in Active.
Qed.

(* The valid mux supplies an all-zero immediate on an invalid step. *)
Theorem immediate_even key :
 key \in transfer_keys -> is_zero (Store.acc key s)=false ->
 even_word (Store.acc 23896%num s).
Proof.
 move=>Member Active.
 have [_ R]:=node_legacy _ _ _ _ _ _ _ (equation view (197,35) 23896%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in R. cbn[LoFirrtl.type_of_fexpr] in R.
 rewrite R (field 39351%num 64 Logic.eq_refl). apply (even_fit 63).
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (equation view (197,34) 39351%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr] in W.
 rewrite (field 39352%num 64 Logic.eq_refl) in W.
 case Valid:(is_zero (Store.acc 9772%num s)).
 - rewrite Valid in W. rewrite W. by eexists.
 rewrite Valid in W.
 change (Store.acc 39351%num s=LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc 39352%num s))) in W.
 rewrite W zext0. exact (even_fit 63 _ (selected key Member Active)).
Qed.
End Actual.
Print Assumptions certificate.
Print Assumptions selected.
Print Assumptions immediate_even.
End IMCExceptionReferenceJumpImmediate.
