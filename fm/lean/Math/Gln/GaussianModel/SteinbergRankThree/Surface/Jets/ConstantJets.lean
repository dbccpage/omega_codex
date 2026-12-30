import Gln.GaussianModel.SteinbergRankThree.Surface.Jets.Defs
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ] {A B X Y : Ω.Sub ι}

namespace Jets

theorem excess_sup_self₁₀ (A B : Ω.Sub ι) : exc (A ⊔ B) B = exc A B := by simp [exc]

theorem excess_sup_right_eq_sub₃ (A B X : Ω.Sub ι) : exc A (B ⊔ X) = exc (A ⊔ B) X - exc B X := by simp [exc, sup_assoc]

theorem excess_inf_of_le₈ (l : A ≤ X) : exc A (B ⊓ X) = exc A B := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm B, ← inf_assoc, inf_eq_left.2 l]

theorem excess_comap_eq (f : Mat ι κ) (A : Ω.Sub ι) (B : Ω.Sub κ) : exc A (B.comap f) = exc (A.map f) B := by
  have a := rk_exact f A
  have b := rk_exact f (A ⊓ B.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

theorem excess_finsetInf_le_sum₉ {I : Type*} (s : Finset I) (A : Ω.Sub ι) (B : I → Ω.Sub ι) : exc A (s.inf B) ≤ ∑ i ∈ s, exc A (B i) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ ..)

theorem le_of_small {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ ε > 0, f ε ≤ g ε) (cf : ContinuousAt f 0 := by fun_prop)
    (cg : ContinuousAt g 0 := by fun_prop) (e : f 0 ≤ g 0 → a ≤ b := by intro h; beta_reduce at h; linarith) : a ≤ b :=
  e (le_of_tendsto_of_tendsto (cf.mono_left nhdsWithin_le_nhds) (cg.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := .Ioi 0) h))

theorem on_emb {Ω' : Lin} [Tensor Ω'] {F : SubField Ω} (σ : PartialFieldEmb F Ω') {R : Set Site} (a : F A) : On R A → On R (σ A) :=
  fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← σ.map_perm g a, e g h]⟩

end Jets

namespace Frame
variable (T : Frame Ω G P) (x : P) (E : Profile G)

theorem K_pow_le : (T.K x E).pow ι ≤ T.space.pow ι := Lin.Sub.pow_mono (T.K_le ..)

theorem K_le_mark : (T.K x E).pow ι ≤ T.mark x E A := le_sup_left

theorem mark_le : T.mark x E A ≤ T.space.pow ι := sup_le (T.K_pow_le ..) inf_le_right

@[gcongr] theorem mark_mono (l : A ≤ B) : T.mark x E A ≤ T.mark x E B := by unfold mark; gcongr

@[simp] theorem mark_bot : T.mark x E (⊥ : Ω.Sub ι) = (T.K x E).pow ι := by simp [mark]

@[simp] theorem mark_top : T.mark x E (⊤ : Ω.Sub ι) = T.space.pow ι := by simp [mark, K_pow_le]

theorem mark_eq : T.mark x E A = (A ⊔ (T.K x E).pow ι) ⊓ T.space.pow ι := by rw [sup_comm, sup_inf_assoc_of_le _ (T.K_pow_le ..), mark]

theorem excess_mark_right (l : Y ≤ T.space.pow ι) : exc Y (T.mark x E A) = exc Y (A ⊔ (T.K x E).pow ι) := by rw [mark_eq, Jets.excess_inf_of_le₈ l]

theorem map_mark_le (f : Mat ι κ) : (T.mark x E A).map f ≤ T.mark x E (A.map f) := by
  have h (Q : Ω.Sub Unit) : (Q.pow ι).map f ≤ Q.pow κ := map_le_iff.2 (pow_le_comap ..)
  rw [mark, Lin.Sub.map_sup]
  exact sup_le_sup (h _) (le_inf (map_mono f inf_le_left) ((map_mono f inf_le_right).trans (h _)))

theorem perm_mark (g) : perm g (T.mark x E A) = (T.move g).mark x E (perm g A) := by simp [mark]

variable {T} (a : On T.sitesᶜ A)
include a

theorem off_indep_space : Indep A T.space := (On.indep_compl T.on_space a).symm

theorem off_indep_K : Indep A (T.K x E) := (On.indep_compl (T.on_K x E) a).symm

theorem mark_comap (f : Mat κ ι) : T.mark x E (A.comap f) = (T.mark x E A).comap f ⊓ T.space.pow κ :=
  (layer_pow_comap (off_indep_K x E a) (T.K_le ..) f).symm

theorem mark_map (f : Mat ι κ) : T.mark x E (A.map f) = (T.mark x E A).map f ⊔ (T.K x E).pow κ :=
  (layer_pow_map (off_indep_space a) f).symm.trans (sup_comm ..)

theorem mark_inf (b : On T.sitesᶜ B) : T.mark x E (A ⊓ B) = T.mark x E A ⊓ T.mark x E B :=
  layer_pow_inf (off_indep_space a) (off_indep_K x E a) (off_indep_space b) (off_indep_K x E b) (T.K_le ..)

theorem mark_sup (b : On T.sitesᶜ B) : T.mark x E (A ⊔ B) = T.mark x E A ⊔ T.mark x E B := layer_pow_sup (off_indep_space a) (off_indep_space b)

end Frame

namespace Surface
open SteinbergRankThree.Frame
variable [Complete Ω] (S : Surface Ω G P) {T : Frame Ω G P} {E : Profile G} (e : S.Fits T E) (x : P) (a : On T.sitesᶜ A)
include e

theorem rk_sub_rk_K : rk T.space - rk (T.K x E) = T.unit * E.area := by rw [← S.exc_K e x, excess_of_ge₂ (T.K_le ..)]

include a

theorem rk_mark : rk (T.mark x E A) = rk ((T.K x E).pow ι) + T.unit * E.area * rk A := by
  rw [mark, rk_layer_pow (off_indep_space a) (off_indep_K x E a) (T.K_le ..), S.rk_sub_rk_K e, rk_pow, mul_comm (rk A)]

theorem excess_mark₂ (b : On T.sitesᶜ B) : exc (T.mark x E A) (T.mark x E B) = T.unit * E.area * exc A B := by
  rw [mark, mark, exc_pow_sup_inf_pow (off_indep_space a) (off_indep_K x E a) (off_indep_space b) (off_indep_K x E b) (T.K_le ..), S.rk_sub_rk_K e, mul_comm]

theorem dist_mark (b : On T.sitesᶜ B) : dist (T.mark x E A) (T.mark x E B) = T.unit * E.area * dist A B := by
  simp only [dist_eq_excess_add_excess, S.excess_mark₂ e x, a, b, mul_add]

theorem excess_mark_kernel : exc (T.mark x E A) ((T.K x E).pow ι) = T.unit * E.area * rk A := by
  simpa using S.excess_mark₂ e x a (B := ⊥) (Class.bot _)

end Surface
end SteinbergRankThree
