From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require ParameterizedRFTransitionCone RFReadComparison.
Module ReferenceRFEffectSemantics.
Record lane_config := LaneConfig { lane_index:nat; literal_width:nat }.
Inductive guard := Flag (identifier:VarOrder.T) | Destination (identifier:VarOrder.T).
Record write_row := WriteRow { row_flags:seq VarOrder.T; row_destination:option VarOrder.T; row_fixed_destination:nat; row_data:VarOrder.T }.
Definition comparison_lane config destination : ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.lane_parameters :=
 {| ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_extract:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_data_alias:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_select:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_gate:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_zero:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination:=destination;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data:=0%num;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index:=lane_index config;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width:=literal_width config;
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal:=from_nat (literal_width config) (lane_index config) |}.
Definition encoding config : Prop :=
 literal_width config <= 5 /\ lane_index config < 32 /\
 zext (5-literal_width config) (from_nat (literal_width config) (lane_index config))=from_nat 5 (lane_index config).
Definition guard_expression config g : fexpr VarOrder.T := match g with
 | Flag id => @Eref VarOrder.T id
 | Destination id => ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison (comparison_lane config id) end.
Definition guard_holds config store g := match g with
 | Flag id => ~~is_zero(Store.acc id store)
 | Destination id => lane_index config == to_nat(Store.acc id store) end.
Definition guard_typed te store g : Prop := match g with
 | Flag _ => True
 | Destination id => TE.vtyp id te=Fuint 5 /\ size(Store.acc id store)=5 end.
Definition row_conditions row := map Flag (row_flags row) ++ match row_destination row with Some id=>[::Destination id] |None=>[::] end.
Definition row_present config row := match row_destination row with Some _=>true |None=>lane_index config == row_fixed_destination row end.
Definition row_active config store row :=
 all (fun id=> ~~is_zero(Store.acc id store)) (row_flags row) &&
 (lane_index config == match row_destination row with Some id=>to_nat(Store.acc id store) |None=>row_fixed_destination row end).
Fixpoint apply_rows config store old rows := match rows with
 | [::] => low 64 old
 | row::rest => if row_active config store row then low 64(Store.acc (row_data row) store) else apply_rows config store old rest end.
Definition chain_root data (path:seq(guard*VarOrder.T)) := match path with [::]=>data|entry::_=>entry.2 end.
Fixpoint chain_nodes config prior data path : seq(fstmt VarOrder.T) := match path with
 | [::]=>[::]
 | (g,sink)::rest => @Snode VarOrder.T sink (@Emux VarOrder.T (guard_expression config g)
 (@Eref VarOrder.T (chain_root data rest)) (@Eref VarOrder.T prior)) :: chain_nodes config prior data rest end.
Definition wide te id := TE.vtyp id te=Fuint 64.
Lemma guard_free config g : LoFormalExpr.LoFormalExpr.invalid_free (guard_expression config g)=true.
Proof. destruct g; reflexivity. Qed.
Lemma guard_value config te store g : encoding config -> guard_typed te store g ->
 is_zero(LoCircuit.LoCircuit.value (guard_expression config g) store te)= ~~guard_holds config store g.
Proof.
 intros [Width [Index Encoding]] Typed. destruct g as [identifier|identifier].
 - cbn [guard_expression guard_holds]. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref negbK. reflexivity.
 - destruct Typed as [SourceType Size].
   have Compare:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison_normalized (comparison_lane config identifier) te store SourceType Size (size_from_nat _ _) Width Encoding.
   have Bound:=to_nat_bounded (Store.acc identifier store).
   have Encode:=from_nat_to_nat (Store.acc identifier store). rewrite Size in Bound Encode.
   have Equal:(Store.acc identifier store == from_nat 5 (lane_index config))=(lane_index config == to_nat(Store.acc identifier store)).
   { have Numeric:=RFReadComparison.RFReadComparison.encoded_five_equal _ _ Bound Index. rewrite Encode in Numeric. rewrite Numeric. exact (eq_sym _ _). }
   unfold guard_expression,guard_holds. rewrite Compare Equal. destruct (lane_index config == to_nat(Store.acc identifier store)); reflexivity.
Qed.
Lemma chain_root_wide te data path : wide te data -> List.Forall (fun entry:guard*VarOrder.T=>wide te entry.2) path -> wide te (chain_root data path).
Proof. intros Data Types. destruct path as [|[g sink] rest]; first exact Data. inversion Types; assumption. Qed.
Theorem chain_value choices phase scope config te store prior data path :
 encoding config -> wide te prior -> wide te data ->
 List.Forall (fun entry:guard*VarOrder.T=>wide te entry.2) path ->
 List.Forall (fun entry:guard*VarOrder.T=>guard_typed te store entry.1) path ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase scope te store) (chain_nodes config prior data path) ->
 low 64(Store.acc (chain_root data path) store)=
 if all (guard_holds config store) (map fst path) then low 64(Store.acc data store) else low 64(Store.acc prior store).
Proof.
 intros Encoding Prior Data. induction path as [|[g sink] rest IH]; intros Types Guards Equations; first reflexivity.
 inversion Types as [|entry tail SinkType RestTypes]; subst.
 inversion Guards as [|entry tail GuardType RestGuards]; subst.
 inversion Equations as [|statement tail Equation RestEquations]; subst.
 have LeftType:=chain_root_wide te data rest Data RestTypes.
 have Free:LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (guard_expression config g) (@Eref VarOrder.T (chain_root data rest)) (@Eref VarOrder.T prior))=true.
 { cbn [LoFormalExpr.LoFormalExpr.invalid_free]. rewrite (guard_free config g). reflexivity. }
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase scope te store sink _ Equation Free.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite LeftType Prior in Value.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (guard_expression config g) (@Eref VarOrder.T (chain_root data rest)) (@Eref VarOrder.T prior) store te LeftType Prior) in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref (guard_value config te store g Encoding GuardType) in Value.
 change (low 64(Store.acc sink store)=if guard_holds config store g && all (guard_holds config store) (map fst rest) then low 64(Store.acc data store) else low 64(Store.acc prior store)).
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 rewrite (@low_low _ 64 64 (leqnn 64)).
 destruct (guard_holds config store g); cbn [negb andb]; first exact (IH RestTypes RestGuards RestEquations). reflexivity.
Qed.
Fixpoint layout_root base (paths:seq(seq VarOrder.T)) := match paths with
 | [::]=>base | path::rest=>head (layout_root base rest) path end.
Fixpoint layout_nodes config rows paths base : seq(fstmt VarOrder.T) := match rows,paths with
 | row::rest,path::tail=>chain_nodes config (layout_root base tail) (row_data row) (zip (row_conditions row) path) ++ layout_nodes config rest tail base
 | _,_=>[::] end.
Fixpoint layout_valid config (rows:seq write_row) (paths:seq(seq VarOrder.T)) := match rows,paths with
 | [::],[::]=>true
 | row::rest,path::tail=>
 (if row_present config row then (size(row_conditions row)==size path) && (0<size path) else path==[::]) && layout_valid config rest tail
 | _,_=>false end.
Definition row_typed te store row : Prop := wide te (row_data row) /\ match row_destination row with
 | Some id=>TE.vtyp id te=Fuint 5 /\ size(Store.acc id store)=5 |None=>True end.
Lemma zip_guards (gs:seq guard) (path:seq VarOrder.T) : size gs=size path -> map fst (zip gs path)=gs.
Proof.
 revert path. induction gs as [|g gs IH]; intros [|sink path] Length; try discriminate Length; first reflexivity.
 cbn [zip map]. f_equal. apply IH. exact (Nat.succ_inj _ _ Length).
Qed.
Lemma zip_root prior data gs (path:seq VarOrder.T) : size gs=size path -> 0<size path -> chain_root data (zip gs path)=head prior path.
Proof. destruct gs as [|g gs]; destruct path as [|sink path]; intros Length Positive; try discriminate; reflexivity. Qed.
Lemma zip_wide te gs path : List.Forall (wide te) path -> List.Forall (fun entry:guard*VarOrder.T=>wide te entry.2) (zip gs path).
Proof.
 revert path. induction gs as [|g gs IH]; intros [|sink path] Types.
 - constructor.
 - constructor.
 - constructor.
 - inversion Types as [|x xs Head Tail]; subst. constructor; first exact Head. exact (IH path Tail).
Qed.
Lemma zip_typed te store gs path : List.Forall (guard_typed te store) gs ->
 List.Forall (fun entry:guard*VarOrder.T=>guard_typed te store entry.1) (zip gs path).
Proof.
 revert path. induction gs as [|g gs IH]; intros [|sink path] Types.
 - constructor.
 - constructor.
 - constructor.
 - inversion Types as [|x xs Head Tail]; subst. constructor; first exact Head. exact (IH path Tail).
Qed.
Lemma flags_typed te store flags : List.Forall (guard_typed te store) (map Flag flags).
Proof. induction flags; constructor; [exact I|exact IHflags]. Qed.
Lemma conditions_typed te store row : row_typed te store row -> List.Forall (guard_typed te store) (row_conditions row).
Proof.
 intros [Data Source]. unfold row_conditions. apply List.Forall_app. split; first exact (flags_typed te store (row_flags row)).
 destruct (row_destination row) as [identifier|]; last constructor.
 constructor; first exact Source. constructor.
Qed.
Lemma conditions_active config store row : row_present config row=true ->
 all (guard_holds config store) (row_conditions row)=row_active config store row.
Proof.
 unfold row_present,row_conditions,row_active. destruct (row_destination row) as [identifier|]; intro Present.
 - rewrite all_cat all_map. cbn [all guard_holds]. rewrite andbT. reflexivity.
 - rewrite cats0 all_map. change (all (fun id=> ~~is_zero(Store.acc id store)) (row_flags row)= all (fun id=> ~~is_zero(Store.acc id store)) (row_flags row) && (lane_index config == row_fixed_destination row)).
   rewrite Present andbT. reflexivity.
Qed.
Lemma absent_inactive config store row : row_present config row=false -> row_active config store row=false.
Proof.
 unfold row_present,row_active. destruct (row_destination row) as [identifier|]; intro Absent; first discriminate Absent.
 rewrite Absent andbF. reflexivity.
Qed.
Lemma layout_root_wide te base paths : wide te base -> List.Forall (List.Forall (wide te)) paths -> wide te (layout_root base paths).
Proof.
 intros Base. induction paths as [|path paths IH]; intros Types; first exact Base.
 inversion Types as [|x xs Head Tail]; subst. destruct path as [|sink rest].
 - exact (IH Tail).
 - inversion Head; assumption.
Qed.
Theorem layout_value choices phase scope config te store base old rows :
 encoding config -> wide te base -> forall paths,
 layout_valid config rows paths=true ->
 List.Forall (row_typed te store) rows -> List.Forall (List.Forall (wide te)) paths ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase scope te store) (layout_nodes config rows paths base) ->
 low 64(Store.acc base store)=low 64 old ->
 low 64(Store.acc (layout_root base paths) store)=apply_rows config store old rows.
Proof.
 intros Encoding Base. induction rows as [|row rows IH]; intros [|path paths] Valid RowsTypes PathsTypes Equations Initial; try discriminate Valid; first exact Initial.
 cbn [layout_valid] in Valid. move/andP:Valid=>[Current Valid].
 inversion RowsTypes as [|x xs RowType RestRows]; subst.
 inversion PathsTypes as [|x xs PathType RestPaths]; subst.
 cbn [layout_nodes] in Equations. apply List.Forall_app in Equations as [HeadEquations RestEquations].
 have PriorType:=layout_root_wide te base paths Base RestPaths.
 have PriorValue:=IH paths Valid RestRows RestPaths RestEquations Initial.
 destruct (row_present config row) eqn:Present.
 - move/andP:Current=>[/eqP Length Positive].
   have GuardTypes:=conditions_typed te store row RowType.
   have [Data Source]:=RowType.
   have Value:=chain_value choices phase scope config te store (layout_root base paths) (row_data row)
     (zip (row_conditions row) path) Encoding PriorType Data (zip_wide te _ _ PathType) (zip_typed te store _ _ GuardTypes) HeadEquations.
   rewrite (zip_guards _ _ Length) (conditions_active config store row Present) in Value.
   rewrite (zip_root (layout_root base paths) (row_data row) _ _ Length Positive) in Value.
   rewrite PriorValue in Value. exact Value.
 - move/eqP:Current=>Empty. subst path.
   change (low 64(Store.acc (layout_root base paths) store)=if row_active config store row then low 64(Store.acc (row_data row) store) else apply_rows config store old rows).
   rewrite (absent_inactive config store row Present). exact PriorValue.
Qed.
Lemma apply_rows_size config store old rows : size(apply_rows config store old rows)=64.
Proof. induction rows as [|row rows IH]; first exact(size_low _ _).
 cbn [apply_rows]. destruct(row_active config store row); [exact(size_low _ _)|exact IH]. Qed.
Lemma apply_rows_fit config store old rows : LoCircuit.LoCircuit.fit (Fuint 64)(apply_rows config store old rows)=apply_rows config store old rows.
Proof. exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (apply_rows_size config store old rows)). Qed.
Print Assumptions layout_value.

Print Assumptions guard_value.
Print Assumptions chain_value.
End ReferenceRFEffectSemantics.
