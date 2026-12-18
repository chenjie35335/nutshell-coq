From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring XbarStateBits XbarAcceptCone XbarFireCone FakeCacheAccepted
 XbarSourceStep XbarCacheReset.
Module XbarAcceptedSource.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module A := XbarAcceptCone.XbarAcceptCone.
Module B := XbarFireCone.XbarFireCone.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Definition fields : seq (VarOrder.T*nat) := [::(7226%num,2);(7268%num,1);(214%num,1);(7198%num,1)].
Lemma wires : all (fun p=>check_wire S.table S.base p.1 p.2) fields.
Proof. vm_compute; reflexivity. Qed.
Lemma ready_path : chain S.table S.base regs 1 214%num 3443%num [::102768;99558].
Proof. vm_compute; reflexivity. Qed.
Lemma cache_path : chain S.table S.base regs 1 213%num 3443%num [::99558].
Proof. vm_compute; reflexivity. Qed.
Lemma valid_path : chain S.table S.base regs 1 7268%num 7285%num [::94962].
Proof. vm_compute; reflexivity. Qed.
Lemma request_path : chain S.table S.base regs 1 58%num 7233%num [::102851;95029].
Proof. vm_compute; reflexivity. Qed.
Lemma inner_path : chain S.table S.base regs 1 7198%num 7197%num [::95063].
Proof. vm_compute; reflexivity. Qed.
Lemma accepted_bits ready valid a b :
 is_zero [::ready] = false ->
 is_zero (C.fit (Fuint 1) [::valid && A.idle a b]) = false ->
 A.idle a b = true /\ ((ready && A.idle a b) && valid) = true.
Proof. destruct ready,valid,a,b; vm_compute; intros H K; try discriminate; auto. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Lemma typed {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) id width :
 List.In (id,width) fields -> TE.vtyp id (view_types view) = Fuint width.
Proof.
 move=> Member. exact (wire (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) id width
 (N.all_list_member _ _ _ _ wires Member)).
Qed.
Theorem controls choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 3515%num (lane_store view) = [::true] ->
 is_zero (Store.acc 7245%num (lane_store view)) = false /\
 is_zero (Store.acc 7257%num (lane_store view)) = false.
Proof.
 move=> Init Trace Accepted.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have [ReadyNZ [RequestNZ _]] := FakeCacheAccepted.FakeCacheAccepted.handshake view Accepted.
 have [ready ReadyBit] := ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 3443%num (lane_store view)).
 have ReadyLink := path_value Snap 1 214%num 3443%num [::102768;99558] ready_path.
 have CacheLink := path_value Snap 1 213%num 3443%num [::99558] cache_path.
 have Ready := Logic.eq_trans ReadyLink ReadyBit.
 have CacheReady := Logic.eq_trans CacheLink ReadyBit.
 have [valid ValidBit] := ActualEdgeSnapshot.ActualEdgeSnapshot.fit_bit (Store.acc 7285%num (lane_store view)).
 have ValidLink := path_value Snap 1 7268%num 7285%num [::94962] valid_path.
 have Valid := Logic.eq_trans ValidLink ValidBit.
 have [a [b State]] := XbarStateBits.XbarStateBits.current choices init start xs
 phase previous sample states view Init Trace.
 have Front : V.frontier_facts (view_types view) (lane_store view) (A.frontier valid ready a b).
 { unfold V.frontier_facts,A.frontier. constructor.
   - exact (conj (typed view 7226%num 2 ltac:(unfold fields; by left)) State).
   - constructor.
     + exact (conj (typed view 7268%num 1 ltac:(unfold fields; right; by left)) Valid).
     + constructor; last constructor.
       exact (conj (typed view 214%num 1 ltac:(unfold fields; right; right; by left)) Ready). }
 have [_ Request] := A.control_value view valid ready a b 7233%num (Fuint 1)
 [::valid && A.idle a b] Front ltac:(unfold A.targets; by left).
 have [_ Inner] := A.control_value view valid ready a b 7197%num (Fuint 1)
 [::ready && A.idle a b] Front ltac:(unfold A.targets; right; by left).
 have [_ Idle] := A.control_value view valid ready a b 7245%num (Fuint 1)
 [::A.idle a b] Front ltac:(unfold A.targets; right; right; by left).
 have RequestLink := path_value Snap 1 58%num 7233%num [::102851;95029] request_path.
 rewrite Request in RequestLink.
 have ReadyNZBit := Logic.eq_trans (Logic.eq_sym (f_equal is_zero CacheReady)) ReadyNZ.
 have RequestNZBit := Logic.eq_trans (Logic.eq_sym (f_equal is_zero RequestLink)) RequestNZ.
 have [IdleBit FireBit] := accepted_bits ready valid a b ReadyNZBit RequestNZBit.
 have InnerLink := path_value Snap 1 7198%num 7197%num [::95063] inner_path.
 rewrite Inner in InnerLink.
 change (Store.acc 7198%num (lane_store view) = [::ready && A.idle a b]) in InnerLink.
 have FireFront : V.frontier_facts (view_types view) (lane_store view)
 (B.frontier (ready && A.idle a b) valid).
 { unfold V.frontier_facts,B.frontier. constructor.
   - exact (conj (typed view 7198%num 1 ltac:(unfold fields; right; right; right; by left)) InnerLink).
   - constructor; last constructor.
     exact (conj (typed view 7268%num 1 ltac:(unfold fields; right; by left)) Valid). }
 have [_ Fire] := B.control_value view (ready && A.idle a b) valid 7257%num (Fuint 1)
 [::(ready && A.idle a b) && valid] FireFront ltac:(unfold B.targets; by left).
 have IdleTrue := Logic.eq_trans Idle (f_equal (fun x=>[::x]) IdleBit).
 have FireTrue := Logic.eq_trans Fire (f_equal (fun x=>[::x]) FireBit).
 split; [by rewrite IdleTrue|by rewrite FireTrue].
Qed.
Theorem captured choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc 59%num (lane_store view)) = true ->
 Store.acc 3515%num (lane_store view) = [::true] ->
 Store.acc 7196%num (C.next_registers (view_state view)) = C.fit (Fuint 2) (Store.acc 7258%num (lane_store view)).
Proof.
 move=> Init Trace Normal Accepted.
 have [Idle Fire] := controls choices init start xs phase previous sample states view Init Trace Accepted.
 have Reset := XbarCacheReset.XbarCacheReset.equal view.
 exact (XbarSourceStep.XbarSourceStep.captured view
 (Logic.eq_trans (f_equal is_zero Reset) Normal) Idle Fire).
Qed.
Print Assumptions controls.
Print Assumptions captured.
End XbarAcceptedSource.
