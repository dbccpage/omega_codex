import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses

noncomputable section

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} {K : RankTwoForms.Ground} (σ : Same V K) {X Y : Sys Ω} {u : ℕ → ℕ}

variable (V) in
abbrev family (t : Tendsto u (hyperfilter ℕ) atTop) : Family V :=
  ⟨hyperfilter ℕ, fun n => max (u n : ℝ) 1, fun _ => by positivity,
    tendsto_atTop_mono (fun _ => le_max_left ..) (tendsto_natCast_atTop_atTop.comp t), Nat.hyperfilter_le_atTop, by simp, inferInstance⟩

abbrev image (X : Sys Ω) : Sys (RankTwoForms.Fun K.k) := X.map σ.emb.toPPoint

theorem over_image (x : X.Over V.const V.field) : (image σ X).Over K.S.V.const K.S.V.field :=
  x.map _ V.le (fun _ c => (σ.const (V.le c)).2 c) fun _ a => σ.field.2 ⟨_, a, rfl⟩

theorem image_mul (x : X.Over V.const V.field) (y : Y.Over V.const V.field) : image σ (X * Y) = image σ X * image σ Y := Sys.map_mul _ V.le x y

theorem image_pow (x : X.Over V.const V.field) (m : ℕ) : image σ (X ^ m) = image σ X ^ m := Sys.map_pow _ V.le x m

theorem const_iff (C : (RankTwoForms.Fun K.k).Sub Unit) : K.S.V.const C ↔ ∃ N, V.const N ∧ σ.emb N = C := by
  refine ⟨fun c => ?_, fun ⟨N, n, e⟩ => e ▸ (σ.const (V.le n)).2 n⟩
  obtain ⟨N, n, rfl⟩ := σ.field.1 (K.S.V.le c)
  exact ⟨N, (σ.const n).1 c, rfl⟩

theorem hull_image (x : X.Over V.const V.field) (Λ : ℝ) : (image σ X).hull K.S.V.const Λ = X.hull V.const Λ := Sys.hull_map _ V.le (const_iff σ) x Λ

theorem exists_image (Y : Sys (RankTwoForms.Fun K.k)) : ∃ X : Sys Ω, X.Over V.const V.field ∧ (Y.Over K.S.V.const K.S.V.field → image σ X = Y) := by
  by_cases y : Y.Over K.S.V.const K.S.V.field
  · obtain ⟨N, A, rfl⟩ := Y.exists_rep
    obtain ⟨c, f, p⟩ := Sys.over_sys.1 y
    obtain ⟨N, n, rfl⟩ := (const_iff σ N).1 c
    obtain ⟨A, a, rfl⟩ := σ.field.1 f
    exact ⟨sys N A, Sys.over_sys.2 ⟨n, a, σ.emb.exc_apply_apply (V.le n) a ▸ p⟩, fun _ => Sys.map_sys _ (V.le n) a⟩
  · exact ⟨1, V.width_over V.width_one, fun h => (y h).elim⟩

end SteinbergRankThree.Descent.Pads
