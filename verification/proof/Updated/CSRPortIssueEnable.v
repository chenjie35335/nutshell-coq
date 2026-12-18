From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortOwnerTypes CSRPortOwnerFlow DUTAdd64Cone CSRPortLocal CSRZero.
Module CSRPortIssueEnable.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData.
Module Width := CSRPortOwnerTypes.CSRPortOwnerTypes.
Module Flow := CSRPortOwnerFlow.CSRPortOwnerFlow.
Definition positions : seq nat := [::19977;20333;19962;19976;20332;19975;19974;19964;19973;19972;19969;19971;19970;19968;19967;19966;19965;19963;19961;19960;19959;19957;19955;19958;19956;19954;19948;19953;19952;19949;19947;19946;19943;23036;23010;23008;23009;23007;23533;23578].
Definition statements : seq C.stmt := [::lo_module_0_stmt_19977;lo_module_0_stmt_20333;lo_module_0_stmt_19962;lo_module_0_stmt_19976;lo_module_0_stmt_20332;lo_module_0_stmt_19975;lo_module_0_stmt_19974;lo_module_0_stmt_19964;lo_module_0_stmt_19973;lo_module_0_stmt_19972;lo_module_0_stmt_19969;lo_module_0_stmt_19971;lo_module_0_stmt_19970;lo_module_0_stmt_19968;lo_module_0_stmt_19967;lo_module_0_stmt_19966;lo_module_0_stmt_19965;lo_module_0_stmt_19963;lo_module_0_stmt_19961;lo_module_0_stmt_19960;lo_module_0_stmt_19959;lo_module_0_stmt_19957;lo_module_0_stmt_19955;lo_module_0_stmt_19958;lo_module_0_stmt_19956;lo_module_0_stmt_19954;lo_module_0_stmt_19948;lo_module_0_stmt_19953;lo_module_0_stmt_19952;lo_module_0_stmt_19949;lo_module_0_stmt_19947;lo_module_0_stmt_19946;lo_module_0_stmt_19943;lo_module_0_stmt_23036;lo_module_0_stmt_23010;lo_module_0_stmt_23008;lo_module_0_stmt_23009;lo_module_0_stmt_23007;lo_module_0_stmt_23533;lo_module_0_stmt_23578].
Lemma locations : CheckerWiring.select positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Module Decode := CSRPortDecode.CSRPortDecode.
Module ALU := CSRPortALU.CSRPortALU.
Import CSRPortDecode.CSRPortDecode.
Lemma flags : (~~ KeyTrie.seen 75980%num regs) && (~~ KeyTrie.seen 76029%num regs).
Proof. vm_compute. reflexivity. Qed.
Lemma binary choices phase te s v x y w z op :
 N.final_node_equation choices phase [::] te s v (@Eprim_binop VarOrder.T op (Eref x) (Eref y)) ->
 TE.vtyp x te = Fuint w -> TE.vtyp y te = Fuint z ->
 Store.acc v s = run_binop op w z (Store.acc x s) (Store.acc y s).
Proof.
 move=> E X Y. have [_ V] := CSRZero.CSRZero.node _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite value_binary in V. cbn [L.type_of_fexpr] in V.
 destruct op; cbn [L.type_of_fexpr] in V; rewrite ?X ?Y in V; exact V.
Qed.
(* CSR.scala lines 460-493.  Both physical write strobes are computed
   before the per-register address comparators and the register masks. *)
Definition decoded_write (s:Store.t) (word:bits) :=
 let n76500 := run_binop (Bcomp Beq) 3 2 (Store.acc (8367%num) s) (literal 2 (from_nat 2 3)) in
 let n76499 := run_binop Band 1 1 n76500 (Store.acc (8409%num) s) in
 let n76498 := run_binop (Bcomp Beq) 1 1 (Store.acc (8351%num) s) (literal 1 (from_nat 1 0)) in
 let n76474 := run_binop Band 1 1 n76499 n76498 in
 let n76028 := C.fit (Fuint 1) n76474 in
 let valid := C.fit (Fuint 1) n76028 in
 let n79248 := run_binop (Bcomp Bneq) 7 1 (Store.acc (76025%num) s) (literal 1 (from_nat 1 0)) in
 let n79245 := run_binop Band 1 1 valid n79248 in
 let n79247 := run_binop (Bcomp Bneq) 12 9 (Store.acc (78886%num) s) (literal 9 (from_nat 9 384)) in
 let n79256 := C.fit (Fuint 64) word in
 let n79255 := extract 63 60 n79256 in
 let n79254 := C.fit (Fuint 4) n79255 in
 let n79250 := run_binop (Bcomp Beq) 4 1 n79254 (literal 1 (from_nat 1 0)) in
 let n79253 := C.fit (Fuint 64) word in
 let n79252 := extract 63 60 n79253 in
 let n79251 := C.fit (Fuint 4) n79252 in
 let n79249 := run_binop (Bcomp Beq) 4 4 n79251 (literal 4 (from_nat 4 8)) in
 let legal_satp_mode := run_binop Bor 1 1 n79250 n79249 in
 let n79244 := run_binop Bor 1 1 n79247 legal_satp_mode in
 let n79243 := run_binop Band 1 1 n79245 n79244 in
 let n75980 := [::false] in
 let n79242 := run_binop (Bcomp Beq) 1 1 n75980 (literal 1 (from_nat 1 0)) in
 let wen := run_binop Band 1 1 n79243 n79242 in
 let n79241 := extract 9 8 (Store.acc (78886%num) s) in
 let illegal_mode := run_binop (Bcomp Blt) 2 2 (Store.acc (76646%num) s) n79241 in
 let n79236 := extract 11 10 (Store.acc (78886%num) s) in
 let n79235 := run_binop (Bcomp Beq) 2 2 n79236 (literal 2 (from_nat 2 3)) in
 let n79233 := run_binop Band 1 1 wen n79235 in
 let n79240 := run_binop (Bcomp Beq) 7 2 (Store.acc (76025%num) s) (literal 2 (from_nat 2 2)) in
 let n79239 := run_binop (Bcomp Beq) 7 3 (Store.acc (76025%num) s) (literal 3 (from_nat 3 6)) in
 let n79238 := run_binop Bor 1 1 n79240 n79239 in
 let n79237 := run_binop (Bcomp Beq) 64 1 (Store.acc (76027%num) s) (literal 1 (from_nat 1 0)) in
 let just_read := run_binop Band 1 1 n79238 n79237 in
 let n79232 := run_binop (Bcomp Beq) 1 1 just_read (literal 1 (from_nat 1 0)) in
 let illegal_write := run_binop Band 1 1 n79233 n79232 in
 let illegal_access := run_binop Bor 1 1 illegal_mode illegal_write in
 let n79229 := run_binop (Bcomp Beq) 1 1 illegal_access (literal 1 (from_nat 1 0)) in
 let software_write := run_binop Band 1 1 wen n79229 in
 software_write.
Definition control s := decoded_write s (ALU.data (ALU.ex_request s)).
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma strobes :
 Store.acc 79007%num s = decoded_write s (Store.acc 78909%num s) /\
 Store.acc 78911%num s = Store.acc 79007%num s.
Proof.
 have T8351 := Width.widths snap (8351%num) 1 Logic.eq_refl.
 have T8367 := Width.widths snap (8367%num) 3 Logic.eq_refl.
 have T8409 := Width.widths snap (8409%num) 1 Logic.eq_refl.
 have T75980 := Width.widths snap (75980%num) 1 Logic.eq_refl.
 have T76025 := Width.widths snap (76025%num) 7 Logic.eq_refl.
 have T76027 := Width.widths snap (76027%num) 64 Logic.eq_refl.
 have T76029 := Width.widths snap (76029%num) 1 Logic.eq_refl.
 have T76474 := Width.widths snap (76474%num) 1 Logic.eq_refl.
 have T76498 := Width.widths snap (76498%num) 1 Logic.eq_refl.
 have T76499 := Width.widths snap (76499%num) 1 Logic.eq_refl.
 have T76500 := Width.widths snap (76500%num) 1 Logic.eq_refl.
 have T76646 := Width.widths snap (76646%num) 2 Logic.eq_refl.
 have T78517 := Width.widths snap (78517%num) 1 Logic.eq_refl.
 have T78519 := Width.widths snap (78519%num) 1 Logic.eq_refl.
 have T78886 := Width.widths snap (78886%num) 12 Logic.eq_refl.
 have T78909 := Width.widths snap (78909%num) 64 Logic.eq_refl.
 have T78925 := Width.widths snap (78925%num) 1 Logic.eq_refl.
 have T79229 := Width.widths snap (79229%num) 1 Logic.eq_refl.
 have T79230 := Width.widths snap (79230%num) 1 Logic.eq_refl.
 have T79231 := Width.widths snap (79231%num) 1 Logic.eq_refl.
 have T79232 := Width.widths snap (79232%num) 1 Logic.eq_refl.
 have T79233 := Width.widths snap (79233%num) 1 Logic.eq_refl.
 have T79234 := Width.widths snap (79234%num) 1 Logic.eq_refl.
 have T79235 := Width.widths snap (79235%num) 1 Logic.eq_refl.
 have T79236 := Width.widths snap (79236%num) 2 Logic.eq_refl.
 have T79237 := Width.widths snap (79237%num) 1 Logic.eq_refl.
 have T79238 := Width.widths snap (79238%num) 1 Logic.eq_refl.
 have T79239 := Width.widths snap (79239%num) 1 Logic.eq_refl.
 have T79240 := Width.widths snap (79240%num) 1 Logic.eq_refl.
 have T79241 := Width.widths snap (79241%num) 2 Logic.eq_refl.
 have T79242 := Width.widths snap (79242%num) 1 Logic.eq_refl.
 have T79243 := Width.widths snap (79243%num) 1 Logic.eq_refl.
 have T79244 := Width.widths snap (79244%num) 1 Logic.eq_refl.
 have T79245 := Width.widths snap (79245%num) 1 Logic.eq_refl.
 have T79246 := Width.widths snap (79246%num) 1 Logic.eq_refl.
 have T79247 := Width.widths snap (79247%num) 1 Logic.eq_refl.
 have T79248 := Width.widths snap (79248%num) 1 Logic.eq_refl.
 have T79249 := Width.widths snap (79249%num) 1 Logic.eq_refl.
 have T79250 := Width.widths snap (79250%num) 1 Logic.eq_refl.
 have T79251 := Width.widths snap (79251%num) 4 Logic.eq_refl.
 have T79252 := Width.widths snap (79252%num) 4 Logic.eq_refl.
 have T79254 := Width.widths snap (79254%num) 4 Logic.eq_refl.
 have T79255 := Width.widths snap (79255%num) 4 Logic.eq_refl.
 have E79007 := S.nodes snap _ _ (member lo_module_0_stmt_19977 ltac:(by left)).
 have E78911 := S.nodes snap _ _ (member lo_module_0_stmt_20333 ltac:(do 1 right;by left)).
 have E78517 := S.nodes snap _ _ (member lo_module_0_stmt_19962 ltac:(do 2 right;by left)).
 have E79229 := S.nodes snap _ _ (member lo_module_0_stmt_19976 ltac:(do 3 right;by left)).
 have E78925 := S.nodes snap _ _ (member lo_module_0_stmt_20332 ltac:(do 4 right;by left)).
 have E78519 := S.nodes snap _ _ (member lo_module_0_stmt_19975 ltac:(do 5 right;by left)).
 have E79230 := S.nodes snap _ _ (member lo_module_0_stmt_19974 ltac:(do 6 right;by left)).
 have E79231 := S.nodes snap _ _ (member lo_module_0_stmt_19964 ltac:(do 7 right;by left)).
 have E79232 := S.nodes snap _ _ (member lo_module_0_stmt_19973 ltac:(do 8 right;by left)).
 have E79233 := S.nodes snap _ _ (member lo_module_0_stmt_19972 ltac:(do 9 right;by left)).
 have E79234 := S.nodes snap _ _ (member lo_module_0_stmt_19969 ltac:(do 10 right;by left)).
 have E79235 := S.nodes snap _ _ (member lo_module_0_stmt_19971 ltac:(do 11 right;by left)).
 have E79236 := S.nodes snap _ _ (member lo_module_0_stmt_19970 ltac:(do 12 right;by left)).
 have E79237 := S.nodes snap _ _ (member lo_module_0_stmt_19968 ltac:(do 13 right;by left)).
 have E79238 := S.nodes snap _ _ (member lo_module_0_stmt_19967 ltac:(do 14 right;by left)).
 have E79239 := S.nodes snap _ _ (member lo_module_0_stmt_19966 ltac:(do 15 right;by left)).
 have E79240 := S.nodes snap _ _ (member lo_module_0_stmt_19965 ltac:(do 16 right;by left)).
 have E79241 := S.nodes snap _ _ (member lo_module_0_stmt_19963 ltac:(do 17 right;by left)).
 have E79242 := S.nodes snap _ _ (member lo_module_0_stmt_19961 ltac:(do 18 right;by left)).
 have E79243 := S.nodes snap _ _ (member lo_module_0_stmt_19960 ltac:(do 19 right;by left)).
 have E79244 := S.nodes snap _ _ (member lo_module_0_stmt_19959 ltac:(do 20 right;by left)).
 have E79245 := S.nodes snap _ _ (member lo_module_0_stmt_19957 ltac:(do 21 right;by left)).
 have E79246 := S.nodes snap _ _ (member lo_module_0_stmt_19955 ltac:(do 22 right;by left)).
 have E79247 := S.nodes snap _ _ (member lo_module_0_stmt_19958 ltac:(do 23 right;by left)).
 have E79248 := S.nodes snap _ _ (member lo_module_0_stmt_19956 ltac:(do 24 right;by left)).
 have E79249 := S.nodes snap _ _ (member lo_module_0_stmt_19954 ltac:(do 25 right;by left)).
 have E79250 := S.nodes snap _ _ (member lo_module_0_stmt_19948 ltac:(do 26 right;by left)).
 have E79251 := S.nodes snap _ _ (member lo_module_0_stmt_19953 ltac:(do 27 right;by left)).
 have E79252 := S.nodes snap _ _ (member lo_module_0_stmt_19952 ltac:(do 28 right;by left)).
 have E79253 := S.nodes snap _ _ (member lo_module_0_stmt_19949 ltac:(do 29 right;by left)).
 have E79254 := S.nodes snap _ _ (member lo_module_0_stmt_19947 ltac:(do 30 right;by left)).
 have E79255 := S.nodes snap _ _ (member lo_module_0_stmt_19946 ltac:(do 31 right;by left)).
 have E79256 := S.nodes snap _ _ (member lo_module_0_stmt_19943 ltac:(do 32 right;by left)).
 have E76028 := S.nodes snap _ _ (member lo_module_0_stmt_23036 ltac:(do 33 right;by left)).
 have E76474 := S.nodes snap _ _ (member lo_module_0_stmt_23010 ltac:(do 34 right;by left)).
 have E76499 := S.nodes snap _ _ (member lo_module_0_stmt_23008 ltac:(do 35 right;by left)).
 have E76498 := S.nodes snap _ _ (member lo_module_0_stmt_23009 ltac:(do 36 right;by left)).
 have E76500 := S.nodes snap _ _ (member lo_module_0_stmt_23007 ltac:(do 37 right;by left)).
 have /andP[A B] := flags.
 have [y75980 [K75980 V75980]] := S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_23578 ltac:(do 39 right;by left)) A).
 change (Some [::false] = Some y75980) in K75980.
 rewrite -(Some_inj K75980) T75980 in V75980.
 have [y76029 [K76029 V76029]] := S.connections snap _ _ (connection_pending _ _ (member lo_module_0_stmt_23533 ltac:(do 38 right;by left)) B).
 change (Some (Store.acc 76028%num s) = Some y76029) in K76029.
 rewrite -(Some_inj K76029) T76029 in V76029.
 have V79007 := binary _ _ _ _ _ _ _ _ _ _ E79007 T78517 T79229.
 have V78911 := binary _ _ _ _ _ _ _ _ _ _ E78911 T78517 T78925.
 have V78517 := binary _ _ _ _ _ _ _ _ _ _ E78517 T79243 T79242.
 have V79229 := Decode.right _ _ _ _ _ _ _ _ _ _ E79229 T78519.
 have V78925 := Decode.right _ _ _ _ _ _ _ _ _ _ E78925 T78519.
 have V78519 := binary _ _ _ _ _ _ _ _ _ _ E78519 T79231 T79230.
 have V79230 := binary _ _ _ _ _ _ _ _ _ _ E79230 T79233 T79232.
 have V79231 := binary _ _ _ _ _ _ _ _ _ _ E79231 T76646 T79241.
 have V79232 := Decode.right _ _ _ _ _ _ _ _ _ _ E79232 T79234.
 have V79233 := binary _ _ _ _ _ _ _ _ _ _ E79233 T78517 T79235.
 have V79234 := binary _ _ _ _ _ _ _ _ _ _ E79234 T79238 T79237.
 have V79235 := Decode.right _ _ _ _ _ _ _ _ _ _ E79235 T79236.
 have V79236 := Flow.slice _ _ _ _ _ _ _ _ E79236.
 have V79237 := Decode.right _ _ _ _ _ _ _ _ _ _ E79237 T76027.
 have V79238 := binary _ _ _ _ _ _ _ _ _ _ E79238 T79240 T79239.
 have V79239 := Decode.right _ _ _ _ _ _ _ _ _ _ E79239 T76025.
 have V79240 := Decode.right _ _ _ _ _ _ _ _ _ _ E79240 T76025.
 have V79241 := Flow.slice _ _ _ _ _ _ _ _ E79241.
 have V79242 := Decode.right _ _ _ _ _ _ _ _ _ _ E79242 T75980.
 have V79243 := binary _ _ _ _ _ _ _ _ _ _ E79243 T79245 T79244.
 have V79244 := binary _ _ _ _ _ _ _ _ _ _ E79244 T79247 T79246.
 have V79245 := binary _ _ _ _ _ _ _ _ _ _ E79245 T76029 T79248.
 have V79246 := binary _ _ _ _ _ _ _ _ _ _ E79246 T79250 T79249.
 have V79247 := Decode.right _ _ _ _ _ _ _ _ _ _ E79247 T78886.
 have V79248 := Decode.right _ _ _ _ _ _ _ _ _ _ E79248 T76025.
 have V79249 := Decode.right _ _ _ _ _ _ _ _ _ _ E79249 T79251.
 have V79250 := Decode.right _ _ _ _ _ _ _ _ _ _ E79250 T79254.
 have V79251 := Flow.link _ _ _ _ _ _ _ E79251 T79252.
 have V79252 := Flow.slice _ _ _ _ _ _ _ _ E79252.
 have V79253 := Flow.link _ _ _ _ _ _ _ E79253 T78909.
 have V79254 := Flow.link _ _ _ _ _ _ _ E79254 T79255.
 have V79255 := Flow.slice _ _ _ _ _ _ _ _ E79255.
 have V79256 := Flow.link _ _ _ _ _ _ _ E79256 T78909.
 have V76028 := Flow.link _ _ _ _ _ _ _ E76028 T76474.
 have V76474 := binary _ _ _ _ _ _ _ _ _ _ E76474 T76499 T76498.
 have V76499 := binary _ _ _ _ _ _ _ _ _ _ E76499 T76500 T8409.
 have V76498 := Decode.right _ _ _ _ _ _ _ _ _ _ E76498 T8351.
 have V76500 := Decode.right _ _ _ _ _ _ _ _ _ _ E76500 T8367.
 split; last by rewrite V78911 V79007 V78925 V79229.
 rewrite V79007.
 rewrite V79229.
 rewrite V78519.
 rewrite V79230.
 rewrite V79232.
 rewrite V79234.
 rewrite V79237.
 rewrite V79238.
 rewrite V79239.
 rewrite V79240.
 rewrite V79233.
 rewrite V79235.
 rewrite V79236.
 rewrite V79231.
 rewrite V79241.
 rewrite V78517.
 rewrite V79242.
 rewrite V75980.
 rewrite V79243.
 rewrite V79244.
 rewrite V79246.
 rewrite V79249.
 rewrite V79251.
 rewrite V79252.
 rewrite V79253.
 rewrite V79250.
 rewrite V79254.
 rewrite V79255.
 rewrite V79256.
 rewrite V79247.
 rewrite V79245.
 rewrite V79248.
 rewrite V76029.
 rewrite V76028.
 rewrite V76474.
 rewrite V76498.
 rewrite V76499.
 rewrite V76500.
 reflexivity.
Qed.
End Snapshot.
Theorem evaluated choices phase previous sample resetting states :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 exists state, C.state_at [::] states = Some state /\
  Store.acc 79007%num (C.current_values state) = control (C.current_values state) /\
  Store.acc 78911%num (C.current_values state) = control (C.current_values state).
Proof.
 move=> Eval. have [st [te Snap]] := S.evaluated _ _ _ _ _ _ Eval.
 have Good := CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (S.root Snap) in Good.
 have Word := proj1 (proj1 Good). have [A B] := strobes Snap.
 exists st. split; first exact (S.root Snap). rewrite B A Word. split; reflexivity.
Qed.
Print Assumptions evaluated.
End CSRPortIssueEnable.
