(* Thin public facade: reuse the checked proof without exporting large helper-module copies. *)
From NutFixed Require Import LSURequestCaptureSlim.
Module LSURequestCapture := LSURequestCaptureSlim.LSURequestCaptureSlim.
Print Assumptions LSURequestCapture.source.
