From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData.
Module CSRPortPhysical.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData.
Inductive cell := RSatp | RMisa | RSie | RSip | RSepc | RScause | RMcause | RMcounteren | RMepc | RMtvec | RMideleg | RMedeleg | RMstatus | RStval | RMtval.
Definition register p := match p with | RSatp=>(76565%num) | RMisa=>(76609%num) | RSie=>(76585%num) | RSip=>(76587%num) | RSepc=>(76571%num) | RScause=>(76575%num) | RMcause=>(76581%num) | RMcounteren=>(76593%num) | RMepc=>(76583%num) | RMtvec=>(76595%num) | RMideleg=>(76589%num) | RMedeleg=>(76591%num) | RMstatus=>(76599%num) | RStval=>(76569%num) | RMtval=>(76579%num) end.
Definition spec p := match p with | RSatp=>(11069%num) | RMisa=>(11521%num) | RSie=>(11515%num) | RSip=>(11499%num) | RSepc=>(11075%num) | RScause=>(11073%num) | RMcause=>(11501%num) | RMcounteren=>(11511%num) | RMepc=>(11503%num) | RMtvec=>(11513%num) | RMideleg=>(11517%num) | RMedeleg=>(11519%num) | RMstatus=>(11523%num) | RStval=>(11071%num) | RMtval=>(11497%num) end.
Definition base p := match p with | RSatp=>(11070%num) | RMisa=>(11522%num) | RSie=>(11516%num) | RSip=>(11500%num) | RSepc=>(11076%num) | RScause=>(11074%num) | RMcause=>(11502%num) | RMcounteren=>(11512%num) | RMepc=>(11504%num) | RMtvec=>(11514%num) | RMideleg=>(11518%num) | RMedeleg=>(11520%num) | RMstatus=>(11524%num) | RStval=>(11072%num) | RMtval=>(11498%num) end.
Definition raw p := match p with | RSatp=>(21029%num) | RMisa=>(20533%num) | RSie=>(21058%num) | RSip=>(21032%num) | RSepc=>(21041%num) | RScause=>(21038%num) | RMcause=>(21505%num) | RMcounteren=>(21064%num) | RMepc=>(20529%num) | RMtvec=>(19340%num) | RMideleg=>(21020%num) | RMedeleg=>(21023%num) | RMstatus=>(21061%num) | RStval=>(21035%num) | RMtval=>(21500%num) end.
Definition position p := match p with | RSatp=>26150 | RMisa=>32489 | RSie=>54820 | RSip=>54803 | RSepc=>54425 | RScause=>54807 | RMcause=>55115 | RMcounteren=>54823 | RMepc=>54443 | RMtvec=>55120 | RMideleg=>54797 | RMedeleg=>54409 | RMstatus=>26245 | RStval=>54805 | RMtval=>37899 end.
Definition step p := match p with | RSatp=>91293 | RMisa=>91067 | RSie=>91070 | RSip=>91078 | RSepc=>91290 | RScause=>91291 | RMcause=>91077 | RMcounteren=>91072 | RMepc=>91076 | RMtvec=>91071 | RMideleg=>91069 | RMedeleg=>91068 | RMstatus=>91066 | RStval=>91292 | RMtval=>91079 end.
Definition node p:=@Snode VarOrder.T (raw p) (@Eref VarOrder.T (base p)).
Lemma located p : nth (@Sskip VarOrder.T) lo_module_0_stmts (position p)=node p.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma bounds p : position p<size lo_module_0_stmts.
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma route p : chain S.table S.base regs 64 (base p) (spec p) [::step p].
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma typed p : check_wire S.table S.base (base p) 64.
Proof. destruct p;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma present p : List.In (node p) lo_module_0_stmts.
Proof. rewrite -(located p). exact (nth_list_member _ _ _ _ (bounds p)). Qed.
Theorem current {choices phase states st te} (snap:S.snapshot choices phase states st te) p :
 let s:=C.current_values st in Store.acc (raw p) s=read s (spec p).
Proof.
 move=> s. have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (present p)) Logic.eq_refl.
 change (Store.acc (raw p) s=C.fit (TE.vtyp (base p) te) (Store.acc (base p) s)) in V.
 unfold s in V |- *. rewrite V (CheckerRows.CheckerRows.wire snap _ _ (typed p)) (path_value snap _ _ _ _ (route p)).
 exact (twice _).
Qed.
Print Assumptions current.
End CSRPortPhysical.
