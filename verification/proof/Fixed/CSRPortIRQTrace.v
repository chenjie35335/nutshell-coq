From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortIRQCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortIRQPorts.
Module CSRPortIRQTrace.
Import CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortIRQPorts CSRPortIRQBindings CSRPortIRQHistory.

(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76565%num) (76566%num) (11069%num) satp_port /\
 linked q p s (76609%num) (76610%num) (11521%num) misa_port /\
 linked q p s (76585%num) (76586%num) (11515%num) sie_port /\
 linked q p s (76587%num) (76588%num) (11499%num) sip_port.
Definition matched q p s :=
 (control q p s /\ (selected s -> cold p = false)) /\
 ((forall prev, q = Some prev -> reset prev = false -> (Store.acc (21029%num) s) = read prev (76565%num)) -> compatible q (76565%num) satp_port (satp_write s)) /\
 ((forall prev, q = Some prev -> reset prev = false -> (Store.acc (20533%num) s) = read prev (76609%num)) -> compatible q (76609%num) misa_port (misa_write s)) /\
 ((forall prev, q = Some prev -> reset prev = false -> (Store.acc (21058%num) s) = read prev (76585%num)) -> compatible q (76585%num) sie_port (sie_write s)) /\
 ((forall prev, q = Some prev -> reset prev = false -> (Store.acc (21032%num) s) = read prev (76587%num)) -> compatible q (76587%num) sip_port (sip_write s)).

Definition gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | None => False
 | Some state => matched (values older) (values prev) (LoCircuit.LoCircuit.current_values state)
 end.
Definition protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol gates choices (0%num) [::lo_module_0] inputs.
Definition invariant (_:LoFormalExpr.LoFormalExpr.formal_phase) prev states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 relation (values prev) (Some (LoCircuit.LoCircuit.current_values state)) (LoCircuit.LoCircuit.next_registers state) /\
 CSRPortIRQHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 [A1 [A2 A3]]] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ satp_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ satp_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ satp_spec_binding Init.
 have B0 := move_link q p _ _ (76565%num) (76566%num) (11069%num) satp_port F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ misa_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ misa_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ misa_spec_binding Init.
 have B1 := move_link q p _ _ (76609%num) (76610%num) (11521%num) misa_port F10 F11 F12 A1.
 have F20 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sie_dut_binding Init.
 have F21 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sie_delay_binding Init.
 have F22 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sie_spec_binding Init.
 have B2 := move_link q p _ _ (76585%num) (76586%num) (11515%num) sie_port F20 F21 F22 A2.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sip_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sip_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sip_spec_binding Init.
 have B3 := move_link q p _ _ (76587%num) (76588%num) (11499%num) sip_port F30 F31 F32 A3.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Lemma base s : CSRPortIRQHistory.ids s -> relation None None s.
Proof.
 move=> [A [B [D E]]].
 split; first exact (start_link _ _ _ _ _ A).
 split; first exact (start_link _ _ _ _ _ B).
 split; [exact (start_link _ _ _ _ _ D)|exact (start_link _ _ _ _ _ E)].
Qed.
Lemma widths_cat te xs ys :
 CSRPortIRQWriteCones.widths te (xs ++ ys) -> CSRPortIRQWriteCones.widths te xs /\ CSRPortIRQWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma satp_anchor choices phase te s q p :
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.satp_slice ->
 CSRPortIRQWriteCones.widths te CSRPortIRQWriteCones.satp_widths ->
 TE.vtyp (11069%num) te = Fuint 64 ->
 linked q p s (76565%num) (76566%num) (11069%num) satp_port ->
 forall prev, q = Some prev -> reset prev = false -> (Store.acc (21029%num) s) = read prev (76565%num).
Proof.
 move=> E T Tr [_ [_ [R [_ [_ Anchor]]]]] prev Q Warm.
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [E11070 E].
 destruct E as [E21029 E].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [Tx T].
 have H : wire te s (11069%num) (Store.acc (11069%num) s) := conj Tr R.
 have C := connect choices phase te s (11070%num) (11069%num) _ E11070 Tx H.
 have [_ A] := alias choices phase te s (21029%num) (11070%num) _ E21029 C.
 by rewrite A -R (Anchor prev Q Warm).
Qed.
Lemma misa_anchor choices phase te s q p :
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.misa_slice ->
 CSRPortIRQWriteCones.widths te CSRPortIRQWriteCones.misa_widths ->
 TE.vtyp (11521%num) te = Fuint 64 ->
 linked q p s (76609%num) (76610%num) (11521%num) misa_port ->
 forall prev, q = Some prev -> reset prev = false -> (Store.acc (20533%num) s) = read prev (76609%num).
Proof.
 move=> E T Tr [_ [_ [R [_ [_ Anchor]]]]] prev Q Warm.
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [E11522 E].
 destruct E as [E20533 E].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [Tx T].
 have H : wire te s (11521%num) (Store.acc (11521%num) s) := conj Tr R.
 have C := connect choices phase te s (11522%num) (11521%num) _ E11522 Tx H.
 have [_ A] := alias choices phase te s (20533%num) (11522%num) _ E20533 C.
 by rewrite A -R (Anchor prev Q Warm).
Qed.
Lemma sie_anchor choices phase te s q p :
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.sie_slice ->
 CSRPortIRQWriteCones.widths te CSRPortIRQWriteCones.sie_widths ->
 TE.vtyp (11515%num) te = Fuint 64 ->
 linked q p s (76585%num) (76586%num) (11515%num) sie_port ->
 forall prev, q = Some prev -> reset prev = false -> (Store.acc (21058%num) s) = read prev (76585%num).
Proof.
 move=> E T Tr [_ [_ [R [_ [_ Anchor]]]]] prev Q Warm.
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [E11516 E].
 destruct E as [E21058 E].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [Tx T].
 have H : wire te s (11515%num) (Store.acc (11515%num) s) := conj Tr R.
 have C := connect choices phase te s (11516%num) (11515%num) _ E11516 Tx H.
 have [_ A] := alias choices phase te s (21058%num) (11516%num) _ E21058 C.
 by rewrite A -R (Anchor prev Q Warm).
Qed.
Lemma sip_anchor choices phase te s q p :
 CSRPortIRQWriteCones.equations choices phase te s CSRPortIRQWriteCones.sip_slice ->
 CSRPortIRQWriteCones.widths te CSRPortIRQWriteCones.sip_widths ->
 TE.vtyp (11499%num) te = Fuint 64 ->
 linked q p s (76587%num) (76588%num) (11499%num) sip_port ->
 forall prev, q = Some prev -> reset prev = false -> (Store.acc (21032%num) s) = read prev (76587%num).
Proof.
 move=> E T Tr [_ [_ [R [_ [_ Anchor]]]]] prev Q Warm.
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [E11500 E].
 destruct E as [E21032 E].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [Tx T].
 have H : wire te s (11499%num) (Store.acc (11499%num) s) := conj Tr R.
 have C := connect choices phase te s (11500%num) (11499%num) _ E11500 Tx H.
 have [_ A] := alias choices phase te s (21032%num) (11500%num) _ E21032 C.
 by rewrite A -R (Anchor prev Q Warm).
Qed.
Lemma full_zero_mux te s y b : wire te s y b ->
 norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T (76042%num))
 (@Econst VarOrder.T (Fuint 64) (zeros 64)) (Eref y)) s te) =
 (if reset s then norm (zeros 64) else norm b).
Proof.
 move=> [Ty Y]. unfold LoCircuit.LoCircuit.value. simpl. rewrite Ty Y.
 unfold reset,active. case: (is_zero (Store.acc (76042%num) s)); last reflexivity.
 rewrite ?subnn !zext0. exact (twice _).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortIRQWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortIRQHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortIRQHistory.checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] [[Control Observe] [G0 [G1 [G2 G3]]]] Run.
 have [Types Ws] := widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortIRQWriteCones.misa_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortIRQWriteCones.sie_widths _ Last.

 destruct Types as [T76553 Types].
 destruct Types as [T76554 Types].
 destruct Types as [T76597 Types].
 destruct Types as [T76598 Types].
 destruct Types as [T76573 Types].
 destruct Types as [T76574 Types].
 destruct Types as [T76575 Types].
 destruct Types as [T76576 Types].
 destruct Types as [T11069 Types].
 destruct Types as [T11521 Types].
 destruct Types as [T11515 Types].
 destruct Types as [T11499 Types].
 have A0x := move_link q p start s (76565%num) (76566%num) (11069%num) satp_port
  (Frame (76565%num) ltac:(by left))
  (Frame (76566%num) ltac:(do 1 right; by left))
  (Frame (11069%num) ltac:(do 8 right; by left))
  A0.
 specialize (G0 (satp_anchor _ _ _ _ _ _ E0 W0 T11069 A0x)).
 have [Check0 [Z0 [Sync0 Gen0]]] := satp_paths choices phase te s q p E0 W0
   T76553 T76554 T11069 Control A0x G0.
 have A1x := move_link q p start s (76609%num) (76610%num) (11521%num) misa_port
  (Frame (76609%num) ltac:(do 2 right; by left))
  (Frame (76610%num) ltac:(do 3 right; by left))
  (Frame (11521%num) ltac:(do 9 right; by left))
  A1.
 specialize (G1 (misa_anchor _ _ _ _ _ _ E1 W1 T11521 A1x)).
 have [Check1 [Z1 [Sync1 [Gen1 VInit1]]]] := misa_paths choices phase te s q p E1 W1
   T76597 T76598 T11521 Control A1x G1.
 have A2x := move_link q p start s (76585%num) (76586%num) (11515%num) sie_port
  (Frame (76585%num) ltac:(do 4 right; by left))
  (Frame (76586%num) ltac:(do 5 right; by left))
  (Frame (11515%num) ltac:(do 10 right; by left))
  A2.
 specialize (G2 (sie_anchor _ _ _ _ _ _ E2 W2 T11515 A2x)).
 have [Check2 [Z2 [Sync2 Gen2]]] := sie_paths choices phase te s q p E2 W2
   T76573 T76574 T11515 Control A2x G2.
 have A3x := move_link q p start s (76587%num) (76588%num) (11499%num) sip_port
  (Frame (76587%num) ltac:(do 6 right; by left))
  (Frame (76588%num) ltac:(do 7 right; by left))
  (Frame (11499%num) ltac:(do 11 right; by left))
  A3.
 specialize (G3 (sip_anchor _ _ _ _ _ _ E3 W3 T11499 A3x)).
 have [Check3 [Z3 [Sync3 [Gen3 [TRst3 VRst3]]]]] := sip_paths choices phase te s q p E3 W3
   T76575 T76576 T11499 Control A3x G3.
 split; last first.
 { move=> Sel. have Warm := Observe Sel. exact (conj (Check0 Warm) (conj (Check1 Warm) (conj (Check2 Warm) (Check3 Warm)))). }
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A [B [D E]]].
   exact (conj (init_link _ _ _ _ _ _ A0x Reset A)
      (conj (init_link _ _ _ _ _ _ A1x Reset B)
      (conj (init_link _ _ _ _ _ _ A2x Reset D)
            (init_link _ _ _ _ _ _ A3x Reset E)))).
 -
   have Same := proj2 (proj2 (proj2 (proj2 Control))).
   have B0 : linked p (Some s) final (76565%num) (76566%num) (11069%num) satp_port.
   { apply (transition _ _ _ _ _ _ _ _ (zeros 64) _ Control A0x G0).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ satp_dut_binding Drives Fits Logic.eq_refl).
       exact (zero_mux te s (76669%num) _ Gen0).
     - exact (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ satp_delay_binding Drives Fits Logic.eq_refl).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ satp_spec_binding Drives Fits Logic.eq_refl) -Same.
       exact (mux te s (10444%num) (11619%num) (11618%num) _ _ Z0 Sync0). }
   have B1 : linked p (Some s) final (76609%num) (76610%num) (11521%num) misa_port.
   { apply (transition _ _ _ _ _ _ _ _ misa_reset _ Control A1x G1).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ misa_dut_binding Drives Fits Logic.eq_refl).
       exact (mux te s (76042%num) (76684%num) (76683%num) _ _ VInit1 Gen1).
     - exact (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ misa_delay_binding Drives Fits Logic.eq_refl).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ misa_spec_binding Drives Fits Logic.eq_refl) -Same.
       exact (mux te s (10444%num) (12071%num) (12070%num) _ _ Z1 Sync1). }
   have B2 : linked p (Some s) final (76585%num) (76586%num) (11515%num) sie_port.
   { apply (transition _ _ _ _ _ _ _ _ (zeros 64) _ Control A2x G2).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sie_dut_binding Drives Fits Logic.eq_refl).
       exact (full_zero_mux te s (76687%num) _ Gen2).
     - exact (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sie_delay_binding Drives Fits Logic.eq_refl).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sie_spec_binding Drives Fits Logic.eq_refl) -Same.
       exact (mux te s (10444%num) (12065%num) (12064%num) _ _ Z2 Sync2). }
   have B3 : linked p (Some s) final (76587%num) (76588%num) (11499%num) sip_port.
   { apply (transition _ _ _ _ _ _ _ _ (zeros 64) _ Control A3x G3).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sip_dut_binding Drives Fits Logic.eq_refl).
       exact (narrow_mux te s (76686%num) (76685%num) _ TRst3 VRst3 Gen3).
     - exact (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sip_delay_binding Drives Fits Logic.eq_refl).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sip_spec_binding Drives Fits Logic.eq_refl) -Same.
       exact (mux te s (10444%num) (12049%num) (12048%num) _ _ Z3 Sync3). }
   exact (conj B0 (conj B1 (conj B2 B3))).
Qed.

Lemma evaluation choices phase previous sample (resetting:bool) states older :
 (if resetting then older = None else invariant phase older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states ->
 gates older (if resetting then None else Some previous) states ->
 invariant phase (if resetting then None else Some previous) states.
Proof.
 move=> Prior.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) in Run.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have View := CSRPortIRQWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortIRQHistory.initialize choices phase None _ _ _ _ _ I Init.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   exact (cycle None None choices phase te start s initial initial View
     (base start Current) Quiet (or_introl (conj Logic.eq_refl (conj Logic.eq_refl Initialized)))).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   change (invariant phase older previous) in Prior. destruct Prior as [before [Root [Rel _]]].
   unfold prev in Init. rewrite Root in Init.
   have Held := initialize choices phase before _ _ _ _ _ _ _ Rel Init.
   have Val : values (Some previous) = Some (LoCircuit.LoCircuit.current_values before).
   { unfold values. by rewrite Root. }
   rewrite Val. unfold gates in Quiet. rewrite Val in Quiet.
   apply (cycle _ _ choices phase te start s initial final View Held Quiet).
   right. exists known,raw. by split.
Qed.
Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result -> protocol choices inputs ->
 exists prior, invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) prior (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> H Protocol.
 have Original := ResetExecution.ResetExecution.generated_run_original choices inputs result H.
 apply (CSRPortPairs.CSRPortPairs.quiet_successful_run_inductive_invariant gates choices (0%num) [::lo_module_0]
   inputs result invariant); last exact Original.
 3: exact Protocol.
 - move=> sample states Init. exact (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states None Logic.eq_refl Init).
 - move=> phase index older prev sample next Prior Run.
   exact (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev sample false next older Prior Run).
Qed.
Print Assumptions run.
End CSRPortIRQTrace.
