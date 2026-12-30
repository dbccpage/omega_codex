import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties

noncomputable section
namespace FormsAsCovers.Blur.Sound
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent FormsAsCovers.Blur.True
open Grand.Variety (late)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}
  (S : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

theorem map_id {F : Type} [OpField F] (s : UltraPower F late) : UltraPower.map late (.id F) s = s := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; exact UltraPower.map_mk ..

def link : Link M.X (Variety.emb (Op (Sht (matrices L) n)) M.X.F) (S.square mem) where
  hom := .id M.X.F
  fixed a := (S.fixed_eq a).symm
  sec {_ s} m := Set.mem_of_eq_of_mem (map_id s) (S.mem_sec₁ mem m)
  Θ := HodgeSquare.theta M γ
  deg t p := M.X.tower.scalar_mem <| (approx_nonneg (t := fun _ : Unit => t) fun _ => p).mono fun i l =>
    (M.scalars (l ())).ge ⟨_, Set.smul_mem_smul_set (mem i), rfl⟩
  theta t := map_id (HodgeSquare.theta M γ t)

theorem true_hasFrames (lin : 𝔾 ≤ linearGL n) (det : ∀ g ∈ 𝔾, 𝔸.absDet g = 1) {c : ℝ} (hom : M.X.geometry.Uniform (ℕ → 𝔾) c)
    (ratios : HasLineRatios M.X (Variety.emb (Op (Sht (matrices L) n)) M.X.F)) : Equation.HasFrames (S.square mem) 𝓖 :=
  hasFrames (link S mem) hom (fun g => ⟨g, lin g.2, det g g.2, M.hom_emb g⟩) ratios

end FormsAsCovers.Blur.Sound
