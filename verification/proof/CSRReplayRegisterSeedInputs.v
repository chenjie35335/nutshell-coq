From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel KnownStoreWidths CSRReplayRegisterSeed CSRReplayRegisterWidths CSRReplayPreviousInitialization CSRReplayMemoryControlTypes CSRReplayStaticInitial128 LoRFInitializationFacts.
Module CSRReplayRegisterSeedInputs.
Lemma input_port_types : all (fun p =>
 TE.vtyp(LoCircuit.LoCircuit.port_id p)CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types == LoCircuit.LoCircuit.port_type p)
 (filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma clock_input_ok sample : LoCircuit.LoCircuit.valid_sample NutCoreModel.lo_module_0_ports sample=true ->
 LoCircuit.LoCircuit.lookup 60%num sample=Some[::true].
Proof.
 intros Valid. unfold LoCircuit.LoCircuit.valid_sample in Valid. move/andP:Valid=>[_ Valid].
 have Member:List.In (@Finput VarOrder.T 60%num Fclock)(filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports).
 { vm_compute. tauto. }
 have Good:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Valid Member.
 cbn[LoCircuit.LoCircuit.input_ok LoCircuit.LoCircuit.port_id LoCircuit.LoCircuit.port_type]in Good.
 change ((match LoCircuit.LoCircuit.lookup 60%num sample with Some word => (size word == 1) && (word == [::true]) | None => false end)=true) in Good.
 case Found:(LoCircuit.LoCircuit.lookup 60%num sample)=>[word|]in Good;last discriminate Good.
 move/andP:Good=>[_ /eqP Equal]. by rewrite Found Equal.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma lookup_member_unique (sample:LoCircuit.LoCircuit.sample) : uniq(map fst sample)=true ->
 forall key word,List.In(key,word)sample ->LoCircuit.LoCircuit.lookup key sample=Some word.
Proof.
 induction sample as[|[head data]tail IH];intros Unique key word Member;first contradiction.
 move/andP:Unique=>[Absent Rest].
 destruct Member as[Equal|Member].
 - injection Equal as EqualKey EqualWord. subst head data. cbn[LoCircuit.LoCircuit.lookup]. by rewrite eqxx.
 - have Different:key != head.
   { apply/negP=>/eqP Same. subst key. have InKey:head \in map fst tail.
     { apply LoFormalNodeEquations.LoFormalNodeEquations.list_in_to_mem. apply List.in_map_iff. exists(head,word). split;[reflexivity|exact Member]. }
     move/negP:Absent=>Absent. exact(Absent InKey). }
   cbn[LoCircuit.LoCircuit.lookup]. rewrite (negbTE Different). exact(IH Rest key word Member).
Qed.
Lemma fold_input_frame id sample : ~List.In id(map fst sample) ->forall store,
 Store.acc id(List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample store)=Store.acc id store.
Proof.
 induction sample as[|[key word]tail IH];intros Absent store;first reflexivity.
 cbn[List.fold_left]. rewrite IH;last (intro Member;apply Absent;by right).
 apply Store.acc_upd_neq. apply/negP=>/eqP Same. apply Absent. left. symmetry. exact Same.
Qed.
Lemma input_store_lookup sample : uniq(map fst sample)=true ->forall id word,
 LoCircuit.LoCircuit.lookup id sample=Some word ->Store.acc id(LoCircuit.LoCircuit.input_store sample)=word.
Proof.
 intros Unique id word Found. unfold LoCircuit.LoCircuit.input_store.
 have General:forall start,Store.acc id(List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample start)=word.
 { induction sample as[|[key data]tail IH];intros start;first discriminate.
   move/andP:Unique=>[Absent Rest]. cbn[LoCircuit.LoCircuit.lookup]in Found.
   case Same:(id == key)in Found.
   - injection Found as Equal. subst word. move/eqP:Same=>Same. subst id.
     cbn[List.fold_left]. rewrite fold_input_frame.
     + apply Store.acc_upd_eq. reflexivity.
     + intro Member. have Mem:key \in map fst tail:=LoFormalNodeEquations.LoFormalNodeEquations.list_in_to_mem _ _ Member.
       move/negP:Absent=>Absent. exact(Absent Mem).
   - exact(IH Rest Found(Store.upd key data start)). }
 exact(General Store.empty).
Qed.
Lemma fold_inputs_typed types sample :
 (forall key word,List.In(key,word)sample ->size word=sizeof_fgtyp(TE.vtyp key types)) ->
 forall known store,KnownStoreWidths.KnownStoreWidths.typed_known types known store ->
 KnownStoreWidths.KnownStoreWidths.typed_known types(map fst sample++known)
 (List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample store).
Proof.
 induction sample as[|[key word]tail IH];intros Width known store Typed;first exact Typed.
 have W:=Width key word(or_introl Logic.eq_refl).
 have Next:=KnownStoreWidths.KnownStoreWidths.update_known types known store key word Typed W.
 have Tail:forall id value,List.In(id,value)tail ->size value=sizeof_fgtyp(TE.vtyp id types).
 { intros id value Member. apply Width. by right. }
 have Result:=IH Tail(key::known)(Store.upd key word store)Next.
 intros id Member. apply Result. apply List.in_app_iff.
 destruct Member as[Equal|Member].
 - right. by left.
 - apply List.in_app_iff in Member. destruct Member as[A|B];[left;exact A|right;by right].
Qed.
Theorem actual_input_store_typed sample :
 LoCircuit.LoCircuit.valid_sample NutCoreModel.lo_module_0_ports sample=true ->
 map fst sample=map LoCircuit.LoCircuit.port_id(filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) ->
 KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
 (map fst sample)(LoCircuit.LoCircuit.input_store sample).
Proof.
 intros Valid Keys. unfold LoCircuit.LoCircuit.valid_sample in Valid.
 move/andP:Valid=>[/andP[Unique Count]Checked].
 have Width:forall key word,List.In(key,word)sample ->size word=sizeof_fgtyp(TE.vtyp key CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types).
 { intros key word Member.
   have InKey:List.In key(map fst sample).
   { apply List.in_map_iff. exists(key,word). split;[reflexivity|exact Member]. }
   rewrite Keys in InKey. apply List.in_map_iff in InKey.
   destruct InKey as[p[Equal Port]]. subst key.
   have Good:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked Port.
   have Typ:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ input_port_types Port.
   move/eqP:Typ=>Typ. rewrite Typ.
   unfold LoCircuit.LoCircuit.input_ok in Good.
   rewrite(lookup_member_unique sample Unique _ _ Member)in Good.
   move/andP:Good=>[/eqP Good _]. exact Good. }
 have Empty:KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types[::]Store.empty by intros id Bad;contradiction.
 have Result:=fold_inputs_typed _ sample Width[::]Store.empty Empty.
 rewrite cats0 in Result. exact Result.
Qed.
Print Assumptions actual_input_store_typed.
End CSRReplayRegisterSeedInputs.
