From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
From NutFixed Require Import MemoryDataAddressReference MemoryDataAddress MemoryDataAddressRoute.
From NutFixed Require Import ForwardNodes MemoryPayloadAddress.
From NutFixed Require Import MemoryPayloadBlend.
From NutFixed Require Import MemoryPayloadPhysical.
From NutFixed Require Import MemoryPayloadDestination.
From NutFixed Require Import MemoryPayloadLivePage.
From NutFixed Require Import RFPortJointBits RFPortJointReportBit EventReplayAccess EventReplayVM EventReplayAlignment.
Module EventReplayRights.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference ForwardNodes.CSRRead MemoryPayloadBlend MemoryPayloadDestination EventReplayAccess.
Local Notation atv:=ForwardNodes.CSRRead.ref.
Local Notation bit:=RFJointReportBit.bit.
Definition stages r:=
 hit (off r 39%num) (bin Bor (atv (port r 15%num)) (atv (port r 14%num)))
 && (hit (port r 14%num) (bin Band (atv (port r 17%num)) (atv (port r 16%num)))
 && (hit (port r 15%num) (bin Band blank (atv (port r 35%num)))
 && (hit (port r 16%num) (bin Bor (atv (port r 19%num)) (atv (port r 18%num)))
 && (hit (port r 17%num) (bin (Bcomp Beq) blank blank)
 && (hit (port r 18%num) (bin Band (atv (port r 21%num)) (atv (port r 20%num)))
 && (hit (port r 19%num) (bin Band (atv (port r 26%num)) (atv (port r 25%num)))
 && (hit (port r 20%num) (bin (Bcomp Beq) (cmd (isload r)) (cmd false))
 && (hit (port r 21%num) (bin Band (atv (port r 23%num)) (atv (port r 22%num)))
 && (hit (port r 22%num) (atv (port r 24%num))
 && (hit (port r 23%num) (bin Band (atv (port r 38%num)) (atv (port r 37%num)))
 && (hit (port r 24%num) (RFJointBits.ext 2 2 (off r 160%num))
 && (hit (port r 25%num) (bin (Bcomp Beq) (cmd (isload r)) (cmd true))
 && (hit (port r 26%num) (bin Band (atv (port r 23%num)) (atv (port r 27%num)))
 && (hit (port r 27%num) (bin Bor (atv (port r 29%num)) (atv (port r 28%num)))
 && (hit (port r 28%num) (bin Band (atv (port r 31%num)) (atv (port r 30%num)))
 && (hit (port r 29%num) (atv (port r 34%num))
 && (hit (port r 30%num) (atv (port r 36%num))
 && (hit (port r 31%num) (RFJointBits.ext 0 0 (port r 32%num))
 && (hit (port r 32%num) (atv (port r 33%num))
 && (hit (port r 33%num) (RFJointBits.ext 19 19 (off r 159%num))
 && (hit (port r 34%num) (RFJointBits.ext 1 1 (off r 160%num))
 && (hit (port r 35%num) (bin Band (atv (port r 23%num)) (atv (port r 30%num)))
 && (hit (port r 36%num) (RFJointBits.ext 3 3 (off r 160%num))
 && (hit (port r 37%num) (RFJointReportBit.neg (port r 39%num))
 && (hit (port r 38%num) (bin Band (atv (port r 51%num)) (atv (port r 50%num)))
 && (hit (port r 39%num) (bin Band (atv (port r 41%num)) (atv (port r 40%num)))
 && (hit (port r 40%num) (bin Bor (atv (port r 42%num)) blank)
 && (hit (port r 41%num) (bin Band (atv (port r 47%num)) (atv (port r 46%num)))
 && (hit (port r 42%num) (RFJointReportBit.neg (port r 43%num))
 && (hit (port r 43%num) (RFJointBits.ext 0 0 (port r 44%num))
 && (hit (port r 44%num) (atv (port r 45%num))
 && (hit (port r 45%num) (RFJointBits.ext 18 18 (off r 158%num))
 && (hit (port r 46%num) (atv (port r 55%num))
 && (hit (port r 47%num) (bin (Bcomp Beq) (atv (port r 49%num)) (atv (port r 48%num)))
 && (hit (port r 48%num) (from_bit true)
 && (hit (port r 50%num) (RFJointReportBit.neg (port r 52%num))
 && (hit (port r 51%num) (atv (port r 57%num))
 && (hit (port r 52%num) (bin Band (atv (port r 54%num)) (atv (port r 53%num)))
 && (hit (port r 53%num) (RFJointReportBit.neg (port r 46%num))
 && (hit (port r 54%num) (bin (Bcomp Beq) (atv (port r 49%num)) (atv (port r 56%num)))
 && (hit (port r 55%num) (RFJointBits.ext 4 4 (off r 160%num))
 && (hit (port r 56%num) (from_bit false)
 && (hit (port r 57%num) (RFJointBits.ext 0 0 (off r 160%num))
 && (EventReplayVM.mode_id r==port r 49%num)))))))))))))))))))))))))))))))))))))))))))).
Lemma table:all stages (st++ld).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp.
Lemma reduce (load allowed read write:bool):
 ~~is_zero [::false || (true && (((allowed && read) && (load==true)) ||
      ((allowed && write) && (load==false))))]=
 (if load then allowed && read else allowed && write).
Proof. destruct load,allowed,read,write;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma mode r:List.In r (st++ld) -> RFJointBits.good te s (EventReplayVM.mode_id r) 2 (EventReplayVM.effective_mode s).
Proof.
 move=> In. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[F /andP[G /andP[H /andP[I /andP[J /andP[K /andP[_ /andP[_ /andP[P _]]]]]]]]]]]]]]:=N.all_list_member _ _ _ _ EventReplayVM.certified In.
 have Base:=RFJointBits.alias snap _ _ _ _ P (EventReplayVM.status snap).
 have Flag:=RFJointBits.alias snap _ _ _ _ J (RFJointBits.slice snap _ _ _ _ _ _ K Base).
 have Cond:=RFJointBits.slice snap _ _ _ _ _ _ H Flag.
 have Priv:=RFJointBits.alias snap _ _ _ _ G (RFJointBits.slice snap _ _ _ _ _ _ I Base).
 exact (EventReplayVM.choose snap _ _ _ F Cond Priv).
Qed.
Theorem actual r:List.In r (st++ld) ->
 enabled s (off r 39%num)=allow (isload r) (EventReplayVM.effective_mode s) (Store.acc 21061%num s)
 (Store.acc (off r 157%num) s).
Proof.
 move=> In.
 have /andP[C13 /andP[C14 /andP[C15 /andP[C16 /andP[C17 /andP[C18 /andP[C19 /andP[C20 /andP[C21 /andP[C22 /andP[C23 /andP[C24 /andP[C25 /andP[C26 /andP[C27 /andP[C28 /andP[C29 /andP[C30 /andP[C31 /andP[C32 /andP[C33 /andP[C34 /andP[C35 /andP[C36 /andP[C37 /andP[C38 /andP[C39 /andP[C40 /andP[C41 /andP[C42 /andP[C43 /andP[C44 /andP[C45 /andP[C46 /andP[C47 /andP[C48 /andP[C50 /andP[C51 /andP[C52 /andP[C53 /andP[C54 /andP[C55 /andP[C56 /andP[C57 /eqP Identity]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]:=N.all_list_member _ _ _ _ table In.
 have v49:=mode r In. rewrite Identity in v49.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[_ /andP[MXR SUM]]]]]]:=N.all_list_member _ _ _ _ EventReplayAccess.table In.
 have sum_status:=RFJointBits.alias snap _ _ _ _ SUM (EventReplayVM.status snap).
 have mxr_status:=RFJointBits.alias snap _ _ _ _ MXR (EventReplayVM.status snap).
 have field:=EventReplayAccess.flags snap r In.
 have v57:=part snap _ _ 0 _ _ C57 field.
 have v55:=part snap _ _ 4 _ _ C55 field.
 have v54:=eq_mode snap _ _ _ false _ C54 C56 v49.
 have v51:=RFJointReportBit.route snap _ _ _ C51 v57.
 have v47:=eq_mode snap _ _ _ true _ C47 C48 v49.
 have v46:=RFJointReportBit.route snap _ _ _ C46 v55.
 have v45:=part snap _ _ 18 _ _ C45 sum_status.
 have v44:=RFJointReportBit.route snap _ _ _ C44 v45.
 have v43:=small snap _ _ _ C43 v44.
 have v42:=RFJointReportBit.invert snap _ _ _ C42 v43.
 have v41:=both snap _ _ _ _ _ C41 v47 v46.
 have v40:=pass snap _ _ _ C40 v42.
 have v39:=both snap _ _ _ _ _ C39 v41 v40.
 have v37:=RFJointReportBit.invert snap _ _ _ C37 v39.
 have v36:=part snap _ _ 3 _ _ C36 field.
 have v34:=part snap _ _ 1 _ _ C34 field.
 have v33:=part snap _ _ 19 _ _ C33 mxr_status.
 have v32:=RFJointReportBit.route snap _ _ _ C32 v33.
 have v31:=small snap _ _ _ C31 v32.
 have v30:=RFJointReportBit.route snap _ _ _ C30 v36.
 have v29:=RFJointReportBit.route snap _ _ _ C29 v34.
 have v28:=both snap _ _ _ _ _ C28 v31 v30.
 have v27:=either snap _ _ _ _ _ C27 v29 v28.
 have v25:=matching snap _ (isload r) true C25 .
 have v24:=part snap _ _ 2 _ _ C24 field.
 have v22:=RFJointReportBit.route snap _ _ _ C22 v24.
 have v20:=matching snap _ (isload r) false C20 .
 have v17:=data snap _ C17 .
 have v53:=RFJointReportBit.invert snap _ _ _ C53 v46.
 have v52:=both snap _ _ _ _ _ C52 v54 v53.
 have v50:=RFJointReportBit.invert snap _ _ _ C50 v52.
 have v38:=both snap _ _ _ _ _ C38 v51 v50.
 have v23:=both snap _ _ _ _ _ C23 v38 v37.
 have v21:=both snap _ _ _ _ _ C21 v23 v22.
 have v18:=both snap _ _ _ _ _ C18 v21 v20.
 have v35:=both snap _ _ _ _ _ C35 v23 v30.
 have v26:=both snap _ _ _ _ _ C26 v23 v27.
 have v19:=both snap _ _ _ _ _ C19 v26 v25.
 have v16:=either snap _ _ _ _ _ C16 v19 v18.
 have v15:=no_fetch snap _ _ _ C15 v35.
 have v14:=both snap _ _ _ _ _ C14 v17 v16.
 have v13:=either snap _ _ _ _ _ C13 v15 v14.
 rewrite /enabled (proj2 v13) /allow.
 exact (reduce _ _ _ _).
Qed.
End Current.
Print Assumptions actual.
End EventReplayRights.
