import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Basic

namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField Filter Topology
open Systems hiding kernel classes
variable [Calculus] [Weights] (k : IntermediateField ℚ Qbar) [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

theorem tendsto_weight {L : ℝ} (l : 0 ≤ L) : Tendsto (fun P => ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭) atTop (𝓝 (L / finrank ℚ k)) := by
  simpa using (counts (k := k) (ℓ := 2) (Classical.arbitrary _)).out.window l

theorem exists_oneWeight {S : System k ℓ} (U : Motive S ι) :
    ∃ (S' : System k ℓ) (w : ℤ) (U' : Motive S' ι), OneWeight S' ι w ∧ ∀ σ, (U'.ρ σ).trace = (U.ρ σ).trace := by
  obtain ⟨w, -, h⟩ := (Weights.motives ι).exists_weight U.isMotive
  obtain ⟨S', e⟩ := ((Weights.motives ι).isSystem_part (S.isSystem ι) w).exists_system rfl
  have p (u) : u ∈ pieces k.fixingSubgroup (S'.char ι) ↔ u ∈ pieces k.fixingSubgroup (S.char ι) ∧ OfWeight u w := by simp [e, pieces_weightPart]
  obtain ⟨U', t⟩ := (Calculus.links S').mem_pieces.1 ((p _).2 ⟨U.char_mem, h⟩)
  exact ⟨S', w, U', fun V => (Weights.system S' ι).hasWeight_iff.2 ((p _).1 V.char_mem).2, fun σ => by simpa using congr($t σ)⟩

theorem cyclotomic (j : ℕ) : ∃ S : System k ℓ, S.r = 1 ∧ (∀ σ, (S.ρ σ).map ι = cyclo ι σ ^ j • 1) ∧ OneWeight S ι (2 * j) ∧ ∀ H, IsGroup S ι H → H = ⊥ := by
  obtain ⟨S, e⟩ := ((IsSystem.unit (ι := ι) k.fixingSubgroup_isOpen).twist j).exists_system rfl
  have r : S.r = 1 := by rw [← S.dim_char ι, e, dim, Pi.mul_apply, map_one]; simp
  have : Subsingleton (Fin S.r) := r ▸ inferInstance
  have t (σ) : (S.ρ σ).map ι = cyclo ι σ ^ j • 1 := by
    ext a b; rw [Subsingleton.elim b a]
    simpa [System.char, System.f, trace, Fintype.sum_subsingleton _ a] using congr($e σ)
  refine ⟨S, r, t, fun U => (Weights.system S ι).hasWeight_iff.2 (.of_mem (e ▸ OfWeight.unit.twist ι j) (S.isChar ι) U.char_mem), fun H g => ?_⟩
  exact H.eq_bot_iff_forall.2 fun h m => by simpa using zariski.eq (g.1.2 m).1 (·.1) (·.2 ^ j • 1) (forall_mem_range.2 t)

end GaussianFoundations.SlidingFunctions.SatoTate
