From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require NutCoreModel NutCoreMemoryReadTransport CSRReplayMemoryControlTypes CSRReplayClockTreeBindings CSRReplayWriteClockGuard.
Module CSRReplayMemoryClockBindings.
Record gate_row := Row { enable_port : VarOrder.T; write_clock : VarOrder.T; read_clock : VarOrder.T; enable_node : VarOrder.T; clock_node : VarOrder.T; guard : VarOrder.T; parent_clock : VarOrder.T; enable_position : nat; write_clock_position : nat; read_clock_position : nat; enable_node_position : nat; clock_node_position : nat; register_position : nat }.
Definition rows := [::Row 9588%num 9587%num 9590%num 9568%num 9566%num 9610%num 9547%num 54756%nat 54757%nat 54754%nat 54723%nat 54722%nat 54708%nat;Row 9579%num 9578%num 9581%num 9568%num 9566%num 9610%num 9547%num 54764%nat 54765%nat 54762%nat 54723%nat 54722%nat 54708%nat;Row 9569%num 9567%num 9572%num 9568%num 9566%num 9610%num 9547%num 54772%nat 54773%nat 54770%nat 54723%nat 54722%nat 54708%nat;Row 9504%num 9503%num 9506%num 9484%num 9482%num 9526%num 9463%num 54867%nat 54868%nat 54865%nat 54834%nat 54833%nat 54819%nat;Row 9495%num 9494%num 9497%num 9484%num 9482%num 9526%num 9463%num 54875%nat 54876%nat 54873%nat 54834%nat 54833%nat 54819%nat;Row 9485%num 9483%num 9488%num 9484%num 9482%num 9526%num 9463%num 54883%nat 54884%nat 54881%nat 54834%nat 54833%nat 54819%nat;Row 9420%num 9419%num 9422%num 9400%num 9398%num 9442%num 9379%num 54978%nat 54979%nat 54976%nat 54945%nat 54944%nat 54930%nat;Row 9411%num 9410%num 9413%num 9400%num 9398%num 9442%num 9379%num 54986%nat 54987%nat 54984%nat 54945%nat 54944%nat 54930%nat;Row 9401%num 9399%num 9404%num 9400%num 9398%num 9442%num 9379%num 54994%nat 54995%nat 54992%nat 54945%nat 54944%nat 54930%nat;Row 9336%num 9335%num 9338%num 9316%num 9314%num 9358%num 9296%num 55089%nat 55090%nat 55087%nat 55056%nat 55055%nat 55041%nat;Row 9327%num 9326%num 9329%num 9316%num 9314%num 9358%num 9296%num 55097%nat 55098%nat 55095%nat 55056%nat 55055%nat 55041%nat;Row 9317%num 9315%num 9320%num 9316%num 9314%num 9358%num 9296%num 55105%nat 55106%nat 55103%nat 55056%nat 55055%nat 55041%nat;Row 9253%num 9252%num 9255%num 9233%num 9231%num 9275%num 9213%num 55200%nat 55201%nat 55198%nat 55167%nat 55166%nat 55152%nat;Row 9244%num 9243%num 9246%num 9233%num 9231%num 9275%num 9213%num 55208%nat 55209%nat 55206%nat 55167%nat 55166%nat 55152%nat;Row 9234%num 9232%num 9237%num 9233%num 9231%num 9275%num 9213%num 55216%nat 55217%nat 55214%nat 55167%nat 55166%nat 55152%nat].
Definition statements row := [:: @Snode VarOrder.T (enable_node row) (CSRReplayWriteClockGuard.CSRReplayWriteClockGuard.enable_body (guard row)); @Snode VarOrder.T (clock_node row) (CSRReplayWriteClockGuard.CSRReplayWriteClockGuard.clock_body (guard row) (parent_clock row)); @Sfcnct VarOrder.T (enable_port row) (@Eref VarOrder.T (enable_node row)); @Sfcnct VarOrder.T (write_clock row) (@Eref VarOrder.T (clock_node row)); @Sfcnct VarOrder.T (read_clock row) (@Eref VarOrder.T (parent_clock row)) ].
Definition positions row := [::enable_node_position row; clock_node_position row; enable_position row; write_clock_position row; read_clock_position row].
Definition ports row := [::enable_port row;write_clock row;read_clock row].
Definition type_fields row := [::(enable_port row,Fuint 1);(write_clock row,Fclock);(read_clock row,Fclock);(parent_clock row,Fclock)].
Definition witness row := match nth (@Sskip VarOrder.T) NutCoreModel.lo_module_0_stmts (register_position row) with Sreg r => clock r == parent_clock row | _ => false end.
Definition row_checked row := all (fun field => TE.find field.1 CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types == Some field.2) (type_fields row) && all (fun id => id \notin LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) (ports row) && (register_position row < size NutCoreModel.lo_module_0_stmts) && witness row.
Lemma actual_selection : map (fun pos => nth (@Sskip VarOrder.T) NutCoreModel.lo_module_0_stmts pos) (flatten (map positions rows)) = flatten (map statements rows).
Proof. vm_compute. reflexivity. Qed.
Lemma actual_bounds : all (fun pos => pos < size NutCoreModel.lo_module_0_stmts) (flatten (map positions rows)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_rows_checked : all row_checked rows = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_writer_coverage : map (fun row => (enable_port row,write_clock row)) rows = List.flat_map (fun st => match st with Smem mem => map (fun port => (en0 port,clk0 port)) (writer mem) | _ => [::] end) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_reader_coverage : map read_clock rows = List.flat_map (fun st => match st with Smem mem => map (@clk VarOrder.T) (reader mem) | _ => [::] end) NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma flatten_member (A B : Type) (f : A -> seq B) xs x y : List.In x xs -> List.In y (f x) -> List.In y (flatten (map f xs)).
Proof.
 induction xs as [|head tail IH]; intros Member Item; first contradiction.
 cbn [map flatten]. apply List.in_or_app. destruct Member as [Equal|Member].
 - subst head. left. exact Item.
 - right. exact (IH Member Item).
Qed.
Definition statement_clock (parent : VarOrder.T) (st : fstmt VarOrder.T) := match st with Sreg r => clock r == parent | _ => false end.
Lemma statement_clock_witness st parent : statement_clock parent st = true -> exists r, st = @Sreg VarOrder.T r /\ clock r = parent.
Proof.
 destruct st as [|id typ|r|mem|inst|sink body|sink body|sink|c a b|c cond code]; cbn [statement_clock]; try discriminate.
 move/eqP=>Clock. exists r. split; [reflexivity|exact Clock].
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts rows CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma row_model_member row st : List.In row rows -> List.In st (statements row) -> List.In st NutCoreModel.lo_module_0_stmts.
Proof.
 intros Member Statement.
 have Selected:=flatten_member _ _ statements rows row st Member Statement.
 rewrite <- actual_selection in Selected. apply List.in_map_iff in Selected.
 destruct Selected as [pos [Equal Position]]. rewrite <- Equal.
 apply CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.nth_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_bounds Position).
Qed.
Lemma row_metadata row : List.In row rows ->
 (forall id typ, List.In (id,typ) (type_fields row) -> TE.find id CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types = Some typ) /\
 (forall id, List.In id (ports row) -> (id \notin LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) = true) /\
 exists r, List.In (@Sreg VarOrder.T r) NutCoreModel.lo_module_0_stmts /\ clock r = parent_clock row.
Proof.
 intro Member.
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ actual_rows_checked Member.
 move/andP:Check=>[/andP[/andP[Types Ports] Bound] Witness].
 split.
 - intros id typ Field. exact (elimT eqP (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types Field)).
 - split.
   + intros id Port. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Ports Port).
   + have W : statement_clock (parent_clock row) (nth (@Sskip VarOrder.T) NutCoreModel.lo_module_0_stmts (register_position row)) = true := Witness.
     have [r [At Clock]]:=statement_clock_witness _ _ W. exists r. split; last exact Clock.
     have Actual:=CSRReplayClockTreeBindings.CSRReplayClockTreeBindings.nth_member _ (@Sskip VarOrder.T) NutCoreModel.lo_module_0_stmts (register_position row) Bound.
     rewrite At in Actual. exact Actual.
Qed.
Theorem row_pending row : List.In row rows -> List.incl (statements row) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
Proof.
 intros Member st Statement.
 have ModelMember:=row_model_member row st Member Statement.
 have [_ [Ports _]]:=row_metadata row Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact ModelMember.
 unfold statements in Statement. destruct Statement as [Equal|[Equal|[Equal|[Equal|[Equal|Impossible]]]]]; try contradiction; subst st; try reflexivity.
 - apply Ports. left. reflexivity.
 - apply Ports. right. left. reflexivity.
 - apply Ports. right. right. left. reflexivity.
Qed.
Print Assumptions row_pending.
Print Assumptions actual_writer_coverage.
Print Assumptions actual_reader_coverage.
End CSRReplayMemoryClockBindings.
