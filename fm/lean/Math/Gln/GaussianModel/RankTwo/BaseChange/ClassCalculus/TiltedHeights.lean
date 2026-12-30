import Gln.GaussianModel.RankTwo.BaseChange.Defs
import Gln.GaussianModel.MaassForms.Variety.Degree.Family
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] {A : L.Sub ι} {c : ℝ}

theorem ht_le_iff : Bdl A ∧ GaussianFoundations.ht A ≤ c ↔ ∀ Λ : ℕ, tiltHt Λ A ≤ c := by
  refine ⟨fun h Λ => (tiltHt_le_ht Λ.cast_nonneg h.1).trans h.2, fun h => (Degrees.closed c).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)⟩
  obtain ⟨Λ, l⟩ := exists_nat_gt (c / ε)
  obtain ⟨B, b, -, q⟩ := exists_tiltHt' Λ.cast_nonneg A
  rw [div_lt_iff₀ e] at l
  rw [dist_comm] at q
  exact ⟨B, ⟨b, by linarith [h Λ, show 0 ≤ Λ * dist A B by positivity]⟩, lt_of_mul_lt_mul_left (by linarith [h Λ, ht_nonneg b]) Λ.cast_nonneg⟩

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω (Fin 2)) {N A : Ω.Sub Unit}

theorem _root_.Maass.Variety.exists_indep_packing (κ : Type) [Finite κ] [Nonempty κ] (Y : Ω.Sub ι) : ∃ Φ : Ω.Sub (κ ⊕ Unit), IsPacking Φ ∧ V.const Φ ∧ Indep Y Φ :=
  have ⟨Φ, p, c⟩ := V.packings κ
  have ⟨g, i⟩ := exists_indep Y Φ
  ⟨_, p.perm g, V.const.perm_mem g c, i⟩

theorem emb_pack {Ω' : Lin} [Tensor Ω'] {F : SubField Ω} {Φ : Ω.Sub (ι ⊕ Unit)} {Y} (e : PartialFieldEmb F Ω') (c : F Φ) (y : F Y) : e (pack Φ Y) = pack (e Φ) (e Y) := by
  simp (disch := in_class) [pack]

theorem isPacking_emb {Ω' : Lin} [Tensor Ω'] {F : SubField Ω} {Φ : Ω.Sub (ι ⊕ Unit)} (e : PartialFieldEmb F Ω') (c : F Φ) (p : IsPacking Φ) : IsPacking (e Φ) := by
  refine ⟨⟨e (packBase Φ), ?_⟩, ?_, ?_, ?_⟩
  · simpa [c, F.packBase c] using congrArg (e ·) p.packs.map_fst
  · simpa [c] using congrArg (e ·) p.target
  · simpa (disch := in_class) using congrArg (e ·) p.functional
  · simpa (disch := in_class) using congrArg (e ·) p.injective

theorem ht_pack {k F : SubField Ω} {Φ : Ω.Sub (ι ⊕ Unit)} {Y} (h : Height k F) (p : IsPacking Φ) (c : k Φ) (y : F Y) (i : Indep Y Φ) (b : Bdl (h.emb Y)) :
    GaussianFoundations.ht (h.emb Y) = Nat.card ι * GaussianFoundations.ht (h.emb (pack Φ Y)) := by
  have := p.nonempty
  rw [emb_pack _ (h.le c) y, (isPacking_emb h.emb (h.le c) p).ht_pack (h.neutral c) b (h.indep y (h.le c) i), mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

theorem tilt_family (X : Sys Ω) (i Λ) : V.family.tilt (fun _ => X) i Λ = (V.height i).tilt X Λ := 
  (V.family.lim_const ((V.height i).tilt X (Λ * 1) / 1)).trans (by simp)

theorem bdl_and_height_le_deg_mul_rankModulo {V : Variety Ω (Fin 2)} (x : V.family.Rational fun _ => Maass.sys N A) (i) :
    Bdl ((V.height i).emb (N ⊓ A)) ∧ GaussianFoundations.ht ((V.height i).emb (N ⊓ A)) ≤ V.family.deg (fun _ => Maass.sys N A) i * exc N A := ht_le_iff.2 fun Λ => by
  have ⟨n, a, p⟩ : V.const N ∧ V.field A ∧ _ := Sys.over_sys.1 x.over.exists.choose_spec
  simpa [tilt_family, Height.tilt_sys, V.le n, a, div_le_iff₀ p] using x.tilt_le i Λ

theorem rational_of_subsheaf {V : Variety Ω (Fin 2)} (n : V.const N) (a : V.field A) (p : 0 < exc N A) (s : V.Subsheaf (N ⊓ A)) :
    (V.family.Rational fun _ => Maass.sys N A) ∧ ∀ i, V.family.deg (fun _ => Maass.sys N A) i ≤ GaussianFoundations.ht ((V.height i).emb (N ⊓ A)) / exc N A :=
  Varieties.Over.rational (.of_forall fun _ => Sys.over_sys.2 ⟨n, a, p⟩) fun i Λ => by
    rw [tilt_family, Height.tilt_sys _ (V.le n) a, ← PHom.map_inf _ (V.le n) a]
    gcongr; exact tiltHt_le_ht Λ.cast_nonneg (s.2 i)

end RankTwoForms.Change
