import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Tower.Main

namespace FormsAsCovers.Blur.True.HodgeSquare
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (S : HodgeSquare M)
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

theorem hasFlows : letI : Consts (Op (ground 𝓖).k.lin) (S.square mem).F := S.consts; Flows.HasFlows (S.square mem) S.tower := by
  let _ : Consts (Op (ground 𝓖).k.lin) (S.square mem).F := S.consts
  have scales (c) : Flows.Scales S.tower (S.flow c) c := ⟨(S.flow_above c).1, c.2, (S.flow_above c).2⟩
  have root {k : ℕ} (ne : k ≠ 0) : (S.square mem).root k = S.flow ⟨k, by positivity⟩ := dite_eq_right ne
  refine ⟨.rfl, fun c => (S.const_mem c).2, fun _ _ => rfl, fun ne => by rw [root ne]; exact scales _, fun {k} ne => ?_⟩
  have p : (0 : ℚ) < k := by positivity
  refine ⟨S.flow ⟨_, inv_pos.2 p⟩, fun s => ?_, scales _, ?_⟩
  · rw [root ne]; exact (S.flow ⟨_, inv_pos.2 p⟩).injective (DFunLike.congr_fun (S.flow_inv ⟨k, p⟩) _)
  · have := S.lifts_flow ⟨_, inv_pos.2 p⟩
    rwa [show -Real.log ((k : ℚ)⁻¹ : ℚ) = Real.log k by simp] at this

theorem square_hasVolumes (β) : (S.square mem).HasVolumes β := by
  let _ : Consts (Op (ground 𝓖).k.lin) (S.square mem).F := S.consts
  have : Serves (Op (ground 𝓖).k.lin) (S.square mem).F := S.serves
  have : NeZero (S.square mem).d := ‹NeZero (2 * frank n - 2)›
  obtain ⟨_, _, _, _, _, _, cube⟩ := S.hasCube
  exact (S.hasFlows mem).hasVolumes cube.hasVolumes β

end FormsAsCovers.Blur.True.HodgeSquare
