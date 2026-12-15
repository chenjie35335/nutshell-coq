From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require Import CSRNoExceptionWriterBindings DUTMisalignmentException DUTMisalignmentExceptionBindings CSRInstructionValidPortGate CSRInstructionValidBindings EffectiveWriteIntent ParameterizedRFTransitionCone MscratchWriteOwnerSignal MscratchWriteOwnerZero UIntBitwiseZero.
From NutProof Require DUTMisalignmentException DUTMisalignmentExceptionBindings.
Module CSRNoExceptionSystemFlags.
Definition targets1:seq VarOrder.T :=[::43127%num;43129%num;43201%num;43202%num;43203%num;43204%num;43207%num;43208%num;43209%num;43210%num;43215%num;43216%num;43217%num;43218%num;43221%num;43222%num;43223%num;43224%num;43301%num;43302%num;43303%num;43310%num;43311%num].
Lemma cert1:TypeFlowCertificates.check_type_targets targets1(Fuint 1)(TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets2:seq VarOrder.T :=[::43297%num;43298%num;43299%num;43300%num;43306%num;43307%num;43308%num;43309%num].
Lemma cert2:TypeFlowCertificates.check_type_targets targets2(Fuint 2)(TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets4:seq VarOrder.T :=[::43295%num;43296%num;43304%num;43305%num].
Lemma cert4:TypeFlowCertificates.check_type_targets targets4(Fuint 4)(TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets8:seq VarOrder.T :=[::43293%num;43294%num].
Lemma cert8:TypeFlowCertificates.check_type_targets targets8(Fuint 8)(TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets16:seq VarOrder.T :=[::43277%num;43278%num].
Lemma cert16:TypeFlowCertificates.check_type_targets targets16(Fuint 16)(TypeFlowCertificates.propagate_node_types DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(TypeFlowCertificates.frontier_type_table DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending;cbn[DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem actual_zero:
 is_zero(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43311%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 43301%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 43303%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 43302%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>NoRaise.
 have T43127:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43127%num ltac:(vm_compute;reflexivity).
 have W43127:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43127%num (@Eref VarOrder.T (41489%num)) 1 ltac:(member)T43127.
 have T43129:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43129%num ltac:(vm_compute;reflexivity).
 have W43129:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43129%num (@Eref VarOrder.T (41490%num)) 1 ltac:(member)T43129.
 have T43201:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43201%num ltac:(vm_compute;reflexivity).
 have W43201:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43201%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43201.
 have T43202:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43202%num ltac:(vm_compute;reflexivity).
 have W43202:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43202%num (@Eref VarOrder.T (43127%num)) 1 ltac:(member)T43202.
 have T43203:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43203%num ltac:(vm_compute;reflexivity).
 have W43203:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43203%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43203.
 have T43204:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43204%num ltac:(vm_compute;reflexivity).
 have W43204:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43204%num (@Eref VarOrder.T (43129%num)) 1 ltac:(member)T43204.
 have T43207:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43207%num ltac:(vm_compute;reflexivity).
 have W43207:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43207%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43207.
 have T43208:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43208%num ltac:(vm_compute;reflexivity).
 have W43208:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43208%num (@Eref VarOrder.T (43301%num)) 1 ltac:(member)T43208.
 have T43209:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43209%num ltac:(vm_compute;reflexivity).
 have W43209:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43209%num (@Eref VarOrder.T (43302%num)) 1 ltac:(member)T43209.
 have T43210:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43210%num ltac:(vm_compute;reflexivity).
 have W43210:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43210%num (@Eref VarOrder.T (43303%num)) 1 ltac:(member)T43210.
 have T43215:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43215%num ltac:(vm_compute;reflexivity).
 have W43215:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43215%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43215.
 have T43216:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43216%num ltac:(vm_compute;reflexivity).
 have W43216:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43216%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43216.
 have T43217:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43217%num ltac:(vm_compute;reflexivity).
 have W43217:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43217%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43217.
 have T43218:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43218%num ltac:(vm_compute;reflexivity).
 have W43218:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43218%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43218.
 have T43221:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43221%num ltac:(vm_compute;reflexivity).
 have W43221:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43221%num (@Eref VarOrder.T (43310%num)) 1 ltac:(member)T43221.
 have T43222:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43222%num ltac:(vm_compute;reflexivity).
 have W43222:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43222%num (@Eref VarOrder.T (43311%num)) 1 ltac:(member)T43222.
 have T43223:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43223%num ltac:(vm_compute;reflexivity).
 have W43223:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43223%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43223.
 have T43224:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43224%num ltac:(vm_compute;reflexivity).
 have W43224:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43224%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(member)T43224.
 have T43277:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 16 targets16 cert16 43277%num ltac:(vm_compute;reflexivity).
 have W43277:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) 16 ltac:(member)T43277.
 have T43278:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 16 targets16 cert16 43278%num ltac:(vm_compute;reflexivity).
 have W43278:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) 16 ltac:(member)T43278.
 have T43293:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 8 targets8 cert8 43293%num ltac:(vm_compute;reflexivity).
 have W43293:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43293%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43305%num)) (@Eref VarOrder.T (43304%num))) 8 ltac:(member)T43293.
 have T43294:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 8 targets8 cert8 43294%num ltac:(vm_compute;reflexivity).
 have W43294:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43294%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43296%num)) (@Eref VarOrder.T (43295%num))) 8 ltac:(member)T43294.
 have T43295:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 4 targets4 cert4 43295%num ltac:(vm_compute;reflexivity).
 have W43295:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43295%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43300%num)) (@Eref VarOrder.T (43299%num))) 4 ltac:(member)T43295.
 have T43296:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 4 targets4 cert4 43296%num ltac:(vm_compute;reflexivity).
 have W43296:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43296%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43298%num)) (@Eref VarOrder.T (43297%num))) 4 ltac:(member)T43296.
 have T43297:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43297%num ltac:(vm_compute;reflexivity).
 have W43297:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43297%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43204%num)) (@Eref VarOrder.T (43203%num))) 2 ltac:(member)T43297.
 have T43298:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43298%num ltac:(vm_compute;reflexivity).
 have W43298:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43298%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43202%num)) (@Eref VarOrder.T (43201%num))) 2 ltac:(member)T43298.
 have T43299:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43299%num ltac:(vm_compute;reflexivity).
 have W43299:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43299%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43210%num)) (@Eref VarOrder.T (43209%num))) 2 ltac:(member)T43299.
 have T43300:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43300%num ltac:(vm_compute;reflexivity).
 have W43300:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43300%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43208%num)) (@Eref VarOrder.T (43207%num))) 2 ltac:(member)T43300.
 have T43301:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43301%num ltac:(vm_compute;reflexivity).
 have W43301:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43301%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43324%num)) (@Eref VarOrder.T (43319%num))) 1 ltac:(member)T43301.
 have T43302:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43302%num ltac:(vm_compute;reflexivity).
 have W43302:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43302%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43320%num)) (@Eref VarOrder.T (43319%num))) 1 ltac:(member)T43302.
 have T43303:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43303%num ltac:(vm_compute;reflexivity).
 have W43303:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43303%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43322%num)) (@Eref VarOrder.T (43319%num))) 1 ltac:(member)T43303.
 have T43304:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 4 targets4 cert4 43304%num ltac:(vm_compute;reflexivity).
 have W43304:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43304%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43309%num)) (@Eref VarOrder.T (43308%num))) 4 ltac:(member)T43304.
 have T43305:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 4 targets4 cert4 43305%num ltac:(vm_compute;reflexivity).
 have W43305:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43305%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43307%num)) (@Eref VarOrder.T (43306%num))) 4 ltac:(member)T43305.
 have T43306:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43306%num ltac:(vm_compute;reflexivity).
 have W43306:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43306%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43218%num)) (@Eref VarOrder.T (43217%num))) 2 ltac:(member)T43306.
 have T43307:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43307%num ltac:(vm_compute;reflexivity).
 have W43307:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43307%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43216%num)) (@Eref VarOrder.T (43215%num))) 2 ltac:(member)T43307.
 have T43308:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43308%num ltac:(vm_compute;reflexivity).
 have W43308:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43308%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43224%num)) (@Eref VarOrder.T (43223%num))) 2 ltac:(member)T43308.
 have T43309:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 cert2 43309%num ltac:(vm_compute;reflexivity).
 have W43309:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43309%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43222%num)) (@Eref VarOrder.T (43221%num))) 2 ltac:(member)T43309.
 have T43310:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43310%num ltac:(vm_compute;reflexivity).
 have W43310:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43310%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (43313%num)) (@Eref VarOrder.T (43312%num))) 1 ltac:(member)T43310.
 have T43311:=DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 targets1 cert1 43311%num ltac:(vm_compute;reflexivity).
 have W43311:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43311%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41543%num)) (@Eref VarOrder.T (43326%num))) 1 ltac:(member)T43311.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite DUTMisalignmentException.DUTMisalignmentException.fold_or_zero in Value.
 have Z43251:is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite Value in NoRaise. case Z:(is_zero(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in NoRaise|-*;first reflexivity;discriminate NoRaise. }
 have Or:=DUTMisalignmentException.DUTMisalignmentException.or_zero16 view 43251%num 43278%num 43277%num ltac:(member)T43278 T43277 W43278 W43277.
 rewrite Or in Z43251. move/andP:Z43251=>[Z43278 _].
 have Cat43278:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43278%num 43294%num 43293%num 8 8 ltac:(member)T43294 T43293 W43294 W43293.
 rewrite Cat43278 in Z43278. move/andP:Z43278=>[Z43293 Z43294].
 have Cat43294:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43294%num 43296%num 43295%num 4 4 ltac:(member)T43296 T43295 W43296 W43295.
 rewrite Cat43294 in Z43294. move/andP:Z43294=>[Z43295 Z43296].
 have Cat43296:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43296%num 43298%num 43297%num 2 2 ltac:(member)T43298 T43297 W43298 W43297.
 rewrite Cat43296 in Z43296. move/andP:Z43296=>[Z43297 Z43298].
 have Cat43298:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43298%num 43202%num 43201%num 1 1 ltac:(member)T43202 T43201 W43202 W43201.
 rewrite Cat43298 in Z43298. move/andP:Z43298=>[Z43201 Z43202].
 have[_ Ref43202]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43202%num (@Eref VarOrder.T (43127%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43202. cbn[LoFirrtl.type_of_fexpr]in Ref43202. rewrite T43127 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43127 low_size in Ref43202.
 have Z43127:is_zero(Store.acc 43127%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43202.
 have Cat43297:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43297%num 43204%num 43203%num 1 1 ltac:(member)T43204 T43203 W43204 W43203.
 rewrite Cat43297 in Z43297. move/andP:Z43297=>[Z43203 Z43204].
 have[_ Ref43204]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43204%num (@Eref VarOrder.T (43129%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43204. cbn[LoFirrtl.type_of_fexpr]in Ref43204. rewrite T43129 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43129 low_size in Ref43204.
 have Z43129:is_zero(Store.acc 43129%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43204.
 have Cat43295:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43295%num 43300%num 43299%num 2 2 ltac:(member)T43300 T43299 W43300 W43299.
 rewrite Cat43295 in Z43295. move/andP:Z43295=>[Z43299 Z43300].
 have Cat43300:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43300%num 43208%num 43207%num 1 1 ltac:(member)T43208 T43207 W43208 W43207.
 rewrite Cat43300 in Z43300. move/andP:Z43300=>[Z43207 Z43208].
 have[_ Ref43208]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43208%num (@Eref VarOrder.T (43301%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43208. cbn[LoFirrtl.type_of_fexpr]in Ref43208. rewrite T43301 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43301 low_size in Ref43208.
 have Z43301:is_zero(Store.acc 43301%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43208.
 have Cat43299:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43299%num 43210%num 43209%num 1 1 ltac:(member)T43210 T43209 W43210 W43209.
 rewrite Cat43299 in Z43299. move/andP:Z43299=>[Z43209 Z43210].
 have[_ Ref43210]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43210%num (@Eref VarOrder.T (43303%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43210. cbn[LoFirrtl.type_of_fexpr]in Ref43210. rewrite T43303 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43303 low_size in Ref43210.
 have Z43303:is_zero(Store.acc 43303%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43210.
 have[_ Ref43209]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43209%num (@Eref VarOrder.T (43302%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43209. cbn[LoFirrtl.type_of_fexpr]in Ref43209. rewrite T43302 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43302 low_size in Ref43209.
 have Z43302:is_zero(Store.acc 43302%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43209.
 have Cat43293:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43293%num 43305%num 43304%num 4 4 ltac:(member)T43305 T43304 W43305 W43304.
 rewrite Cat43293 in Z43293. move/andP:Z43293=>[Z43304 Z43305].
 have Cat43305:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43305%num 43307%num 43306%num 2 2 ltac:(member)T43307 T43306 W43307 W43306.
 rewrite Cat43305 in Z43305. move/andP:Z43305=>[Z43306 Z43307].
 have Cat43307:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43307%num 43216%num 43215%num 1 1 ltac:(member)T43216 T43215 W43216 W43215.
 rewrite Cat43307 in Z43307. move/andP:Z43307=>[Z43215 Z43216].
 have Cat43306:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43306%num 43218%num 43217%num 1 1 ltac:(member)T43218 T43217 W43218 W43217.
 rewrite Cat43306 in Z43306. move/andP:Z43306=>[Z43217 Z43218].
 have Cat43304:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43304%num 43309%num 43308%num 2 2 ltac:(member)T43309 T43308 W43309 W43308.
 rewrite Cat43304 in Z43304. move/andP:Z43304=>[Z43308 Z43309].
 have Cat43309:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43309%num 43222%num 43221%num 1 1 ltac:(member)T43222 T43221 W43222 W43221.
 rewrite Cat43309 in Z43309. move/andP:Z43309=>[Z43221 Z43222].
 have[_ Ref43222]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43222%num (@Eref VarOrder.T (43311%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43222. cbn[LoFirrtl.type_of_fexpr]in Ref43222. rewrite T43311 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43311 low_size in Ref43222.
 have Z43311:is_zero(Store.acc 43311%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43222.
 have[_ Ref43221]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 43221%num (@Eref VarOrder.T (43310%num)) ltac:(member))Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Ref43221. cbn[LoFirrtl.type_of_fexpr]in Ref43221. rewrite T43310 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -W43310 low_size in Ref43221.
 have Z43310:is_zero(Store.acc 43310%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite -Ref43221.
 have Cat43308:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43308%num 43224%num 43223%num 1 1 ltac:(member)T43224 T43223 W43224 W43223.
 rewrite Cat43308 in Z43308. move/andP:Z43308=>[Z43223 Z43224].
 exact(conj Z43311(conj Z43301(conj Z43303 Z43302))).
Qed.
End Actual.
End CSRNoExceptionSystemFlags.
