/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumnCheck
import SuperlinearMcsp.VMColumnEmit

/-!
# A bounded compiler for the short records
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

namespace Columns.Producer

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

theorem writes (b : Settings H₀ H (ports H₀) (c+ports H₀) 8) (hn : Small H₀ H n) :
    Records.Writes B.binary 8 := by
  refine ⟨frames H₀ H,program B (start B),data B,size B b.size hn,
    Tables.bound (wordSize H) (2^(H/2)) (bank B),?_⟩
  intro D he ro hb hD z s ht
  have hr := load_bank B (off := start B) b hn hb
  exact runs B b.size hn D z (fun i ↦ check_runs B i b.size hn hr z)
    (emit_runs B _ b hn rfl hr hD he) s ht

end Columns.Producer

/-- All parameters of the compiler are chosen before the later graph.
Its read-only bank and its unrolled code can depend on the graph. -/
theorem Records.compiler : Records.Compiler := by
  intro H₀ f
  obtain ⟨c,N,hN⟩ := Column.packed f
  obtain ⟨M,hM⟩ := Columns.small_eventually f
  obtain ⟨L,hL⟩ := Columns.settings f (ports H₀) (c+ports H₀) 8
  refine ⟨ports H₀,c+ports H₀,8,N+M+L,?_⟩
  intro H hh G
  obtain ⟨B⟩ := hN H (by omega) G
  exact ⟨B.length,B.binary,Columns.Producer.writes B (hL H (by omega)) (hM H (by omega) B)⟩

end SuperlinearMcsp.WordBlock.VM
