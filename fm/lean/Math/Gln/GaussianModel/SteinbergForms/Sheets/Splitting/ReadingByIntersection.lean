import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.RichFields.Point

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Set

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι : Type} [Finite ι] {S : Set Site} {ε : ℝ}

theorem exists_copies_inf {Q Y : Ω.Sub Unit} (q : k Q) (y : k Y) (s : S.Countable) (o : On Sᶜ Q) (n : ℕ) :
    ∃ D E, k D ∧ k E ∧ On Sᶜ E ∧ rk E = rk Q ^ n ∧
      ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb k Ω') B, On S B → dist (σ D) (σ E ⊔ B) ≤ n * dist (σ Y) (σ Q ⊔ B) := by
  induction n with
  | zero => exact ⟨⊤, ⊤, k.top, k.top, by simp⟩
  | succ n ih =>
    obtain ⟨D, E, d, e, oE, r, h⟩ := ih
    obtain ⟨⟨T, lT, t, oT⟩, U, -, u, oU⟩ := And.intro (On.exists_countable o) (On.exists_countable oE)
    obtain ⟨g, fix, dis⟩ := exists_copy s t (s.union u) (by grind)
    have oQ : On (S ∪ U)ᶜ (perm g Q) := On.mono (On.image oT g) (by grind)
    have q' := k.perm_mem g q
    have oQ' : On Sᶜ (perm g Q) := On.mono oQ (by simp)
    refine ⟨_, _, k.inf d (k.perm_mem g y), k.inf e q', Class.inf _ oE oQ', by rw [(On.indep_compl (On.inr oU) oQ).rk_inf, r, Emb.rk_eq, pow_succ], fun σ B b => ?_⟩
    have := inf_sup_pow (On.indep_compl b (σ.toPPoint.on e oE)).symm (On.indep_compl b (σ.toPPoint.on q' oQ')).symm
    simp only [PartialFieldEmb.toPPoint_apply, pow_unit] at this
    have same : dist (σ (perm g Y)) (σ (perm g Q) ⊔ B) = dist (σ Y) (σ Q ⊔ B) := by
      rw [σ.map_perm g y, σ.map_perm g q, ← (perm g).dist_eq (σ Y), Hom.map_sup, On.fixed b fix]
    grw [σ.map_inf d (k.perm_mem g y), σ.map_inf e q', this, dist_inf_inf, h σ B b, same]; push_cast; linarith

theorem exists_forall_dist_le_two_mul_add_sq (pk : k.HasPackings) {Q Y : Ω.Sub ι} (q : k Q) (y : k Y) (s : S.Countable) (o : On Sᶜ Q) (lt : rk Q < Nat.card ι) (e : 0 < ε) :
    ∃ D, k D ∧ ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb k Ω') B, On S B → dist (σ Y) (σ Q ⊔ B.pow ι) ≤ ε ^ 2 * (Nat.card ι - rk Q) →
      dist (σ D) B ≤ 2 * ε + ε ^ 2 := by
  have pos : (0 : ℝ) < Nat.card ι := (rk_nonneg _).trans_lt lt
  have : Nonempty ι := (Nat.card_pos_iff.1 (mod_cast pos)).1
  obtain ⟨⟨T, t, oY⟩, U, u, oQ⟩ := And.intro (exists_on Y) (exists_on Q)
  obtain ⟨Φ, p, m, oΦ⟩ : ∃ Φ : Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On (S ∪ T ∪ U)ᶜ Φ := by
    obtain ⟨Φ, p, m⟩ := pk ι
    obtain ⟨g, -, o⟩ := exists_perm_off ((s.union t).union u) (Class.top _ (ι := Unit)) Φ
    exact ⟨_, p.perm g, k.perm_mem g m, o⟩
  have rQ := p.rk_pack (On.indep_compl (On.inr oQ) oΦ)
  obtain ⟨c, c0, c1, eq⟩ : ∃ c > 0, c ≤ 1 ∧ rk (pack Φ Q) = 1 - c := ⟨1 - rk (pack Φ Q), by rwa [rQ, gt_iff_lt, sub_pos, div_lt_one pos], by simp, by simp⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 1 ≤ n * (ε * c) ∧ (n - 1) * (ε * c) < 1 :=
    ⟨⌈1 / (ε * c)⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _), (lt_div_iff₀ (by positivity)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity)))⟩
  obtain ⟨D, E, d, mE, -, r, h⟩ := exists_copies_inf (Class.pack _ m q) (Class.pack _ m y) s (Class.pack _ (On.mono oΦ (by grind)) o) n
  refine ⟨D, d, fun σ B b near => ?_⟩
  have pack' {X} (x : k X) : σ (pack Φ X) = pack (σ Φ) (σ X) := by simp (disch := in_class) only [pack, PHom.map_map, PHom.map_inf, PHom.map_comap]
  have p' : IsPacking (σ Φ) := by
    obtain ⟨Ψ, rfl⟩ := k.exists_incl m
    exact (SubField.isPacking_of_emb _ p).hom σ.toSitedFieldEmbedding.toHom
  have o₁ : On _ (σ Φ) := σ.toPPoint.on m oΦ
  have i₁ : Indep (σ Y) (σ Φ) := On.indep_compl (On.inl (On.inr (σ.toPPoint.on y oY))) o₁
  have i₂ : Indep (σ Q) (σ Φ) := On.indep_compl (On.inr (σ.toPPoint.on q oQ)) o₁
  have i₃ : Indep B (σ Φ) := On.indep_compl (On.inl (On.inl b)) o₁
  have one := p'.dist_pack (X' := σ Q ⊔ B.pow ι) i₁ (by indep)
  rw [p'.packs.pack_sup i₂.base (Indep.base (by indep)), p'.packs.pack_pow i₃.symm, pow_unit] at one
  have two : dist (σ Y) (σ Q ⊔ B.pow ι) / Nat.card ι ≤ ε ^ 2 * c := by
    grw [near, show c = 1 - rk Q / Nat.card ι by linarith]; field_simp; rfl
  have small : rk E ≤ ε := by
    rw [r, eq]
    have := (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ c) n) (pow_nonneg (sub_nonneg.2 c1) n)).trans
      (by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith) : _ ≤ (1 : ℝ))
    nlinarith [pow_nonneg (sub_nonneg.2 c1) n]
  have three : dist (σ E ⊔ B) B ≤ ε := by grw [dist_comm, dist_of_le le_sup_right, rk_sup_le, σ.rk_eq mE]; linarith
  grw [dist_triangle _ (σ E ⊔ B), h σ B b, pack' y, pack' q, one, two, three]
  nlinarith [mul_le_mul_of_nonneg_left c1 (sq_nonneg ε)]

end SteinbergForms.Sheets.Split
