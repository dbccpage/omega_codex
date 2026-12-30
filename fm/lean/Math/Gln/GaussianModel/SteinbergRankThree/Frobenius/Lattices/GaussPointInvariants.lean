import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Defs

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

def modAt (g : x.unif.group) : Hom (Data.lin η.L) (Data.lin η.Ω) := η.scales.mod.comp (η.conj g)

def embAt (g : x.unif.group) : SitedFieldEmbedding 𝓕.Fn η.Ω := η.emb.comp (𝓕.act (x.pair g)⁻¹)

section
variable {ι : Type} [Finite ι] (g : x.unif.group) (Y Y' : η.L.Mod ι)

theorem modAt_apply : η.modAt g Y = η.scales.mod (η.conj g Y) := rfl

theorem embAt_apply (A : 𝓕.Fn.Sub ι) : η.embAt g A = η.emb (𝓕.act (x.pair g)⁻¹ A) := rfl

@[simp] theorem modAt_twist (t) : η.modAt g (twist t Y) = twist (x.unif.scale g * t) (η.modAt g Y) := by simp [modAt_apply]

@[simp] theorem modAt_sub (N : K.Sub ι) : η.modAt g (sub (η.old N)) = sub (η.embAt g (𝓕.const N)) := by
  rw [modAt_apply, conj_sub, embAt_apply, Prime.act_const, η.emb_const, IsScalingEmbedding.mod_sub]

@[simp] theorem modAt_lat (N : K.Sub ι) : η.modAt g (lat (η.old N)) = lat (η.embAt g (𝓕.const N)) := by
  rw [modAt_apply, conj_lat, embAt_apply, Prime.act_const, η.emb_const, IsScalingEmbedding.mod_lat]

@[simp] theorem modAt_mul (I J : η.L.Mod Unit) : η.modAt g (I * J) = η.modAt g I * η.modAt g J := by simp only [modAt_apply, conj, IsScalingEmbedding.mod_mul]

@[simp] theorem gens_conj : gens (η.conj g Y) (η.conj g Y') = gens Y Y' := IsScalingEmbedding.gens_mod ..

@[simp] theorem gens_modAt : gens (η.modAt g Y) (η.modAt g Y') = gens Y Y' := by simp [modAt_apply]

variable {Y Y'}

@[simp] theorem lies_modAt {S} : Lies S (η.modAt g Y) ↔ Lies S Y := by simp only [modAt_apply, conj, IsScalingEmbedding.lies_mod]

@[simp] theorem modAt_within : η.modAt g Y ≲ η.modAt g Y' ↔ Y ≲ Y' := by simp only [modAt_apply, conj, IsScalingEmbedding.mod_within_iff]

end

namespace Metric
variable {η} (X Y : η.Metric)

def rank : ℝ := (base X).1.rank

theorem rank_pos : 0 < X.rank := (base X).good.finite.over.pos

@[simp] theorem rank_mul : (X * Y).rank = X.rank * Y.rank := by rw [rank, map_mul]; exact Sys.rank_mul ..

variable {X} in
theorem IsRepresentedBy₃.rank_eq {N A Λ} (h : X.IsRepresentedBy₃ N A Λ) : X.rank = exc (𝓕.const N) A := by rw [rank, h.base_eq, Sys.rank_sys]

@[simp] theorem rank_smul (g : x.unif.group) : (g • X).rank = X.rank := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  rw [(h.smul g).rank_eq, h.rank_eq, ← Prime.act_const, Emb.excess_hom_eq]

theorem exists_weight : ∃ w, ∀ N A Λ, X.IsRepresentedBy₃ N A Λ → w = expMean (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (η.scales.mod Λ ⊔ sub (η.emb A)) := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  refine ⟨expMean (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (η.scales.mod Λ ⊔ sub (η.emb A)), fun _ _ _ k => ?_⟩
  obtain ⟨u, rfl, rfl, rfl⟩ := h.exists_perm k
  rw [← expMean_move u]; congr 1 <;> simp

@[irreducible] def weight : ℝ := X.exists_weight.choose

variable {X} in
theorem IsRepresentedBy₃.weight_eq {N A Λ} (h : X.IsRepresentedBy₃ N A Λ) : X.weight = expMean (lat (η.incl (η.old N)) ⊔ sub (η.emb A)) (η.scales.mod Λ ⊔ sub (η.emb A)) := by
  unfold weight; exact X.exists_weight.choose_spec _ _ _ h

def Wide (κ δ : ℝ) (X : η.Metric) : Prop := ∃ N A Λ, X.IsRepresentedBy₃ N A Λ ∧
  ∀ Y ≤ Λ, κ * gens (η.scales.mod Λ) (η.scales.mod Y ⊔ sub (η.emb A)) ≤ gens Λ Y + δ * κ * X.rank

def Maps (c δ : ℝ) (X Y : η.Metric) : Prop := Y.rank = X.rank ∧ ∃ (N A Λ N' A' Λ' : _) (R : η.L.Mod (Unit ⊕ Unit)), X.IsRepresentedBy₃ N A Λ ∧ Y.IsRepresentedBy₃ N' A' Λ' ∧
  gens Λ (R.relPreimage Λ') ≤ c * X.rank ∧ ∀ᶠ t in 𝓝[>] 0,
    lack ((η.scales.mod R).relPreimage (twist t (η.scales.mod Λ') ⊔ sub (η.emb A'))) (twist t (η.scales.mod Λ) ⊔ sub (η.emb A)) ≤ δ * X.rank

def IsRed (V : Sys η.Ω.Res) : Prop := ∃ (N A Λ A' : _) (E : η.L.Sub Unit) (b : Basis Λ E), X.IsRepresentedBy₃ N A Λ ∧ sys (red (η.incl E)) A' = V ∧
  red (η.incl E) ⊓ A' = red ((η.incl b.rel).relPreimage (η.emb A))

end Metric

end
end SteinbergRankThree.Frobenius.Valuation
