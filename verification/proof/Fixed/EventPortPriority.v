From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring CheckerRoutes
 CSRExceptionVectorMath CSRExceptionVectorActual.
Module EventPortPriority.
Import CheckerRows.CheckerRows.
Module V:=ValueFlowCertificates.ValueFlowCertificates.
Module VT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
(* Single synchronous faults, plus all sixteen combinations of memory
   misalignment and page fault inputs, including the all-clear vector. *)
Inductive fault := InstMisaligned | InstAccess | Illegal | Breakpoint | LoadAccess | StoreAccess
 | ECallU | ECallS | ECallM | InstPage | Memory (stMis ldMis ldPage stPage:bool).
Definition cause f := match f with
 | InstMisaligned=>0 | InstAccess=>1 | Illegal=>2 | Breakpoint=>3 | LoadAccess=>5 | StoreAccess=>7
 | ECallU=>8 | ECallS=>9 | ECallM=>11 | InstPage=>12
 | Memory p q r s => if p then 6 else if q then 4 else if s then 15 else if r then 13 else 0
 end.
Definition vector f := match f with
 | Memory p q r s => CSRExceptionVectorMath.CSRExceptionVectorMath.expected p q r s
 | _ => map (fun k=> k==cause f) (iota 0 16)
 end.
Definition raised f := ~~is_zero (vector f).
Definition input f := [::(78466%num,(Fuint 16,vector f));(75994%num,(Fuint 1,[::true]));(77856%num,(Fuint 1,[::false]))].
Definition positions := iota 20807 29 ++ [::21564;21565;21566;21574;21575].
Definition nodes := select positions.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes.
Proof. vm_compute. reflexivity. Qed.
Definition code f := from_nat 4 (cause f).
Lemma verified f : let result:=V.run_value_flow (input f) nodes in
 VT.check_typed_value_target 76624%num (Fuint 1) [::raised f] result &&
 VT.check_typed_value_target 76618%num (Fuint 4) (code f) result.
Proof. destruct f;last destruct stMis,ldMis,ldPage,stPage. all:vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. exact (N.all_list_member _ _ _ _ bounds M).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma from_memory p q r t :
 V.frontier_facts te s (CSRExceptionVectorMath.CSRExceptionVectorMath.frontier p q r t) ->
 V.frontier_facts te s (behead (input (Memory p q r t))) ->
 V.frontier_facts te s (input (Memory p q r t)).
Proof.
 move=> H Z. constructor;last exact Z.
 exact (CSRExceptionVectorActual.CSRExceptionVectorActual.vector_value snap p q r t H).
Qed.
Theorem decode f : V.frontier_facts te s (input f) ->
 (TE.vtyp 76624%num te = Fuint 1 /\ Store.acc 76624%num s=[::raised f]) /\
 (TE.vtyp 76618%num te = Fuint 4 /\ Store.acc 76618%num s=code f).
Proof.
 move=> H. have /andP[A B]:=verified f.
 split;apply (VT.checked_typed_value_target_sound (input f) nodes _ _ _ choices phase [::] te s);
   [exact H| |exact A|exact H| |exact B].
 all: apply List.Forall_forall;move=> st Y;have Tag:=N.all_list_member _ _ _ _ tags Y;
    have Z:=member st Y;destruct st;try discriminate Tag;exact (S.nodes snap _ _ Z).
Qed.
End Runtime.
End EventPortPriority.
