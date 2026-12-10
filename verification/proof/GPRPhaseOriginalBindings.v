From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require RFPhaseIndexedReadBridge DUTRFCheckerObservationBindings DUTRFCheckerObservationTypes ReferenceRFSharedMetadata ReferenceRFActiveEffectBindings.
Module GPRPhaseOriginalBindings.
Record descriptor:=Row {number:nat;index:nat;predicate:VarOrder.T;guard:VarOrder.T;cast:VarOrder.T;dut:VarOrder.T;reference:VarOrder.T;predicate_position:nat;guard_position:nat;cast_position:nat}.
Definition rows:seq descriptor:=[::
 Row 46 31 8708%num 8709%num 9022%num 8538%num 9023%num 55510 55512 55511;
 Row 47 30 8710%num 8711%num 9025%num 8540%num 9026%num 55506 55508 55507;
 Row 48 29 8712%num 8713%num 9028%num 8542%num 9029%num 55502 55504 55503;
 Row 49 28 8714%num 8715%num 9031%num 8544%num 9032%num 55498 55500 55499;
 Row 50 27 8716%num 8717%num 9034%num 8546%num 9035%num 55494 55496 55495;
 Row 51 26 8718%num 8719%num 9037%num 8548%num 9038%num 55490 55492 55491;
 Row 52 25 8720%num 8721%num 9040%num 8550%num 9041%num 55486 55488 55487;
 Row 53 24 8722%num 8723%num 9043%num 8552%num 9044%num 55482 55484 55483;
 Row 54 23 8724%num 8725%num 9046%num 8554%num 9047%num 55478 55480 55479;
 Row 55 22 8726%num 8727%num 9049%num 8556%num 9050%num 55474 55476 55475;
 Row 56 21 8728%num 8729%num 9052%num 8558%num 9053%num 55470 55472 55471;
 Row 57 20 8730%num 8731%num 9055%num 8560%num 9056%num 55466 55468 55467;
 Row 58 19 8732%num 8733%num 9058%num 8562%num 9059%num 55462 55464 55463;
 Row 59 18 8734%num 8735%num 9061%num 8564%num 9062%num 55458 55460 55459;
 Row 60 17 8736%num 8737%num 9064%num 8566%num 9065%num 55454 55456 55455;
 Row 61 16 8738%num 8739%num 9067%num 8568%num 9068%num 55450 55452 55451;
 Row 62 15 8740%num 8741%num 9070%num 8570%num 9071%num 55446 55448 55447;
 Row 63 14 8742%num 8743%num 9073%num 8572%num 9074%num 55442 55444 55443;
 Row 64 13 8744%num 8745%num 9076%num 8574%num 9077%num 55438 55440 55439;
 Row 65 12 8746%num 8747%num 9079%num 8576%num 9080%num 55434 55436 55435;
 Row 66 11 8748%num 8749%num 9082%num 8578%num 9083%num 55430 55432 55431;
 Row 67 10 8750%num 8751%num 9085%num 8580%num 9086%num 55426 55428 55427;
 Row 68 9 8752%num 8753%num 9088%num 8582%num 9089%num 55422 55424 55423;
 Row 69 8 8754%num 8755%num 9091%num 8584%num 9092%num 55418 55420 55419;
 Row 70 7 8756%num 8757%num 9094%num 8586%num 9095%num 55414 55416 55415;
 Row 71 6 8758%num 8759%num 9097%num 8588%num 9098%num 55410 55412 55411;
 Row 72 5 8760%num 8761%num 9100%num 8590%num 9101%num 55406 55408 55407;
 Row 73 4 8762%num 8763%num 9103%num 8592%num 9104%num 55402 55404 55403;
 Row 74 3 8764%num 8765%num 9106%num 8594%num 9107%num 55398 55400 55399;
 Row 75 2 8766%num 8767%num 9109%num 8596%num 9110%num 55394 55396 55395;
 Row 76 1 8768%num 8769%num 9112%num 8598%num 9113%num 55390 55392 55391].
Definition predicate_node r:LoCircuit.LoCircuit.stmt:=@Snode VarOrder.T(predicate r)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(dut r))(@Eref VarOrder.T(reference r))).
Definition cast_node r:LoCircuit.LoCircuit.stmt:=@Snode VarOrder.T(cast r)(@Ecast VarOrder.T AsUInt(@Eref VarOrder.T 8604%num)).
Definition guard_node r:LoCircuit.LoCircuit.stmt:=@Snode VarOrder.T(guard r)(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T(cast r))(@Econst VarOrder.T(Fuint 1)[::false])).
Definition positions:=flatten(map(fun r=>[::predicate_position r;cast_position r;guard_position r])rows).
Definition statements:=flatten(map(fun r=>[::predicate_node r;cast_node r;guard_node r])rows).
Definition source_at pos:=nth(@Sskip VarOrder.T)(segment_source_table(Nat.div pos 128))(Nat.modulo pos 128).
Lemma selected_rows:statements=map source_at positions.
Proof. vm_compute;reflexivity. Qed.
Lemma positions_valid:all(fun pos=>(Nat.modulo pos 128<size(segment_source_table(Nat.div pos 128)))&&type_source_has_leaf(Nat.div pos 128)segment_source_tree)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pending_filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition enable r:fexpr VarOrder.T:=@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Eprim_binop VarOrder.T Band(@Econst VarOrder.T(Fuint 1)[::true])(@Eref VarOrder.T 8603%num))(@Eref VarOrder.T(guard r)))(@Econst VarOrder.T(Fuint 1)[::true]).
Definition generated_enable n:fexpr VarOrder.T:=match n with
 |46=>lo_assert_46_enable
 |47=>lo_assert_47_enable
 |48=>lo_assert_48_enable
 |49=>lo_assert_49_enable
 |50=>lo_assert_50_enable
 |51=>lo_assert_51_enable
 |52=>lo_assert_52_enable
 |53=>lo_assert_53_enable
 |54=>lo_assert_54_enable
 |55=>lo_assert_55_enable
 |56=>lo_assert_56_enable
 |57=>lo_assert_57_enable
 |58=>lo_assert_58_enable
 |59=>lo_assert_59_enable
 |60=>lo_assert_60_enable
 |61=>lo_assert_61_enable
 |62=>lo_assert_62_enable
 |63=>lo_assert_63_enable
 |64=>lo_assert_64_enable
 |65=>lo_assert_65_enable
 |66=>lo_assert_66_enable
 |67=>lo_assert_67_enable
 |68=>lo_assert_68_enable
 |69=>lo_assert_69_enable
 |70=>lo_assert_70_enable
 |71=>lo_assert_71_enable
 |72=>lo_assert_72_enable
 |73=>lo_assert_73_enable
 |74=>lo_assert_74_enable
 |75=>lo_assert_75_enable
 |76=>lo_assert_76_enable | _=>@Econst VarOrder.T(Fuint 1)[::false] end.
Definition generated_predicate n:fexpr VarOrder.T:=match n with
 |46=>lo_assert_46_predicate
 |47=>lo_assert_47_predicate
 |48=>lo_assert_48_predicate
 |49=>lo_assert_49_predicate
 |50=>lo_assert_50_predicate
 |51=>lo_assert_51_predicate
 |52=>lo_assert_52_predicate
 |53=>lo_assert_53_predicate
 |54=>lo_assert_54_predicate
 |55=>lo_assert_55_predicate
 |56=>lo_assert_56_predicate
 |57=>lo_assert_57_predicate
 |58=>lo_assert_58_predicate
 |59=>lo_assert_59_predicate
 |60=>lo_assert_60_predicate
 |61=>lo_assert_61_predicate
 |62=>lo_assert_62_predicate
 |63=>lo_assert_63_predicate
 |64=>lo_assert_64_predicate
 |65=>lo_assert_65_predicate
 |66=>lo_assert_66_predicate
 |67=>lo_assert_67_predicate
 |68=>lo_assert_68_predicate
 |69=>lo_assert_69_predicate
 |70=>lo_assert_70_predicate
 |71=>lo_assert_71_predicate
 |72=>lo_assert_72_predicate
 |73=>lo_assert_73_predicate
 |74=>lo_assert_74_predicate
 |75=>lo_assert_75_predicate
 |76=>lo_assert_76_predicate | _=>@Econst VarOrder.T(Fuint 1)[::false] end.
Definition original_assert n choices phase states:Prop:=match n with
 |46=>lo_assert_backend_wbu_checker_assert_51_46 choices phase states
 |47=>lo_assert_backend_wbu_checker_assert_50_47 choices phase states
 |48=>lo_assert_backend_wbu_checker_assert_49_48 choices phase states
 |49=>lo_assert_backend_wbu_checker_assert_48_49 choices phase states
 |50=>lo_assert_backend_wbu_checker_assert_47_50 choices phase states
 |51=>lo_assert_backend_wbu_checker_assert_46_51 choices phase states
 |52=>lo_assert_backend_wbu_checker_assert_45_52 choices phase states
 |53=>lo_assert_backend_wbu_checker_assert_44_53 choices phase states
 |54=>lo_assert_backend_wbu_checker_assert_43_54 choices phase states
 |55=>lo_assert_backend_wbu_checker_assert_42_55 choices phase states
 |56=>lo_assert_backend_wbu_checker_assert_41_56 choices phase states
 |57=>lo_assert_backend_wbu_checker_assert_40_57 choices phase states
 |58=>lo_assert_backend_wbu_checker_assert_39_58 choices phase states
 |59=>lo_assert_backend_wbu_checker_assert_38_59 choices phase states
 |60=>lo_assert_backend_wbu_checker_assert_37_60 choices phase states
 |61=>lo_assert_backend_wbu_checker_assert_36_61 choices phase states
 |62=>lo_assert_backend_wbu_checker_assert_35_62 choices phase states
 |63=>lo_assert_backend_wbu_checker_assert_34_63 choices phase states
 |64=>lo_assert_backend_wbu_checker_assert_33_64 choices phase states
 |65=>lo_assert_backend_wbu_checker_assert_32_65 choices phase states
 |66=>lo_assert_backend_wbu_checker_assert_31_66 choices phase states
 |67=>lo_assert_backend_wbu_checker_assert_30_67 choices phase states
 |68=>lo_assert_backend_wbu_checker_assert_29_68 choices phase states
 |69=>lo_assert_backend_wbu_checker_assert_28_69 choices phase states
 |70=>lo_assert_backend_wbu_checker_assert_27_70 choices phase states
 |71=>lo_assert_backend_wbu_checker_assert_26_71 choices phase states
 |72=>lo_assert_backend_wbu_checker_assert_25_72 choices phase states
 |73=>lo_assert_backend_wbu_checker_assert_24_73 choices phase states
 |74=>lo_assert_backend_wbu_checker_assert_23_74 choices phase states
 |75=>lo_assert_backend_wbu_checker_assert_22_75 choices phase states
 |76=>lo_assert_backend_wbu_checker_assert_21_76 choices phase states | _=>True end.
Lemma generated_enables:List.Forall(fun r=>generated_enable(number r)=enable r)rows.
Proof. repeat constructor. Qed.
Lemma generated_predicates:List.Forall(fun r=>generated_predicate(number r)=@Eref VarOrder.T(predicate r))rows.
Proof. repeat constructor. Qed.
Lemma original_assertions choices phase states:List.Forall(fun r=>original_assert(number r)choices phase states=LoFormalVerification.LoFormalVerification.all_instances generated_lo_circuit 0%num(number r)choices phase(enable r)(@Eref VarOrder.T(predicate r))states)rows.
Proof. repeat constructor. Qed.
Lemma numbers_complete:map number rows=iota 46 31.
Proof. vm_compute;reflexivity. Qed.
Lemma indices_complete:map index rows=rev(iota 1 31).
Proof. vm_compute;reflexivity. Qed.
Lemma excludes_assume100:100 \notin map number rows=true.
Proof. vm_compute;reflexivity. Qed.
Definition mapping r:= (0<index r)&&(index r<32)&&
 (DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.checker(index r)==dut r)&&
 (DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.bank(index r)==ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane(index r)))&&
 (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane(index r)))==reference r)&&
 ((dut r,Fuint 64) \in DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.fields).
Lemma mappings:all mapping rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma metadata:List.Forall(fun r=>
 (0<index r) /\(index r<32) /\
 DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.checker(index r)=dut r /\
 DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.bank(index r)=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_register(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.dut_lane(index r)) /\
 ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference(RFPhaseIndexedReadBridge.RFPhaseIndexedReadBridge.reference_lane(index r)))=reference r /\
 ((dut r,Fuint 64) \in DUTRFCheckerObservationTypes.DUTRFCheckerObservationTypes.fields))rows.
Proof.
 apply List.Forall_forall. move=>r Member.
 have Cert:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ mappings Member.
 unfold mapping in Cert.
 move/andP:Cert=>[/andP[/andP[/andP[/andP[Positive Bound] /eqP DUT] /eqP Bank] /eqP Ref] Typed].
 exact(conj Positive(conj Bound(conj DUT(conj Bank(conj Ref Typed))))).
Qed.
Definition canonical_field id:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types id lo_module_0_stmts None==Some(Fuint 1).
Lemma canonical_predicates:all(fun r=>canonical_field(predicate r))rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma canonical_guards:all(fun r=>canonical_field(guard r))rows=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma statement_pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. have Full:List.In st lo_module_0_stmts.
 { move:Member. rewrite selected_rows. move=>Member. apply List.in_map_iff in Member as[pos[Equal Member]]. subst st.
   have/andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
   rewrite -segment_source_denote. apply(type_source_leaf_inclusion segment_source_table segment_source_tree(Nat.div pos 128)Has). exact(type_source_nth_member(@Sskip VarOrder.T)_ _ Bound). }
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact Full.
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member).
Qed.
Lemma descriptor_pending r st:List.In r rows ->List.In st[::predicate_node r;cast_node r;guard_node r] ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member Node. apply statement_pending. unfold statements. apply List.in_concat. exists[::predicate_node r;cast_node r;guard_node r]. split;last exact Node. exact(List.in_map _ _ _ Member). Qed.
Lemma canonical_type id:canonical_field id=true ->TE.vtyp id X0TypeEnvironment.X0TypeEnvironment.canonical_types=Fuint 1.
Proof.
 move/eqP=>Abstract. unfold X0TypeEnvironment.X0TypeEnvironment.canonical_types.
 have Positive:=X0TypeEnvironment.X0TypeEnvironment.x0_stmts_nonempty. destruct(size lo_module_0_stmts)as[|n]eqn:Count;first discriminate.
 rewrite X0TypeEnvironment.X0TypeEnvironment.complete_types_last.
 have Fact:=X0TypeEnvironment.X0TypeEnvironment.abstract_node_types_sound id lo_module_0_stmts None(LoVerification.LoVerification.complete_types n lo_module_0_stmts(LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts))I.
 rewrite Abstract in Fact. exact Fact.
Qed.
End GPRPhaseOriginalBindings.
