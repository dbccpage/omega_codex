import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.RationalMinimisers
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.Foundations.Sites.Binomial

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {E k F F' Ω Ω' : Lin} [Tensor E] [Tensor k] [Tensor F] [Tensor F'] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι]
  {j : SitedFieldEmbedding E k} {c : SitedFieldEmbedding E F} {a : SitedFieldEmbedding k Ω} {b : SitedFieldEmbedding F Ω} {a' : SitedFieldEmbedding k Ω'} {b' : SitedFieldEmbedding F Ω'} {Λ : ℝ}

def ZeroEntropy (k : SubField Ω) (A : Ω.Sub Unit) : Prop :=
  ∀ ⦃q : ℝ⦄, 1 < q → Tendsto (fun m : ℕ => (sys ⊤ A ^ m).hull k (q ^ m) / q ^ m) atTop (𝓝 0)

variable (j c a b) in
structure IsFree : Prop where
  agree {ι : Type} [Finite ι] (X : E.Sub ι) : b (c X) = a (j X)
  imitate {ι : Type} [Finite ι] (A : F.Sub ι) (s : Finset (k.Sub ι)) {ε : ℝ} : 0 < ε → ∃ X, ∀ C ∈ s, dist (exc C (j X)) (exc (a C) (b A)) ≤ ε

namespace Free

theorem exists_off {S : Set Site} (s : S.Countable) (A : F.Sub Unit) (C : k.Sub Unit) : ∃ g, On Sᶜ (perm g A) ∧ On Sᶜ (perm g C) :=
  let ⟨_, t, x, y⟩ := Site.exists_large ((eventually_on A).and (eventually_on C))
  let ⟨g, d⟩ := Site.exists_disjoint t s
  ⟨g, On.compl (On.image x g) d, On.compl (On.image y g) d⟩

theorem exists_words (A : F.Sub Unit) (C : k.Sub Unit) (m : ℕ) : ∃ (B : F.Sub Unit) (Z : ℕ → k.Sub Unit), Antitone Z ∧ sys ⊤ B = sys ⊤ A ^ m ∧
    ∀ {Ω : Lin} [Tensor Ω] (a : SitedFieldEmbedding k Ω) (b : SitedFieldEmbedding F Ω), sys ⊤ (b B) = sys ⊤ (b A) ^ m ∧
      ∀ x, exc (a C) (b A) = x * exc ⊤ A → ∀ i, exc (a (Z i)) (b B) = binTail x m i * exc ⊤ A ^ m := by
  induction m with
  | zero =>
    refine ⟨⊥, fun i => if i = 0 then ⊤ else ⊥, antitone_nat_of_succ_le (by simp), rfl, fun a b => ⟨by simp [Sys.one_def], fun x _ i => ?_⟩⟩
    cases i <;> simp
  | succ m ih =>
    obtain ⟨B, Z, anti, e, h⟩ := ih
    obtain ⟨S, s, oB, oZ⟩ := Site.exists_large ((eventually_on B).and (eventually_countable_forall.2 fun i => eventually_on (Z i)))
    obtain ⟨g, oA, oC⟩ := exists_off s A C
    refine ⟨B ⊔ perm g A, fun i => Z i ⊔ Z (i - 1) ⊓ perm g C, fun _ _ l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by omega))), ?_,
      fun a b => ⟨?_, fun x r i => ?_⟩⟩
    · rw [pow_succ, ← e, ← sys_perm g ⊤ A, Lax.map_top, sys_mul (Class.top _) oB (Class.top _) oA, inf_idem]
    · rw [pow_succ, ← (h a b).1, ← sys_perm g ⊤ (b A), Lax.map_top, ← b.map_perm, sys_mul (Class.top _) (b.on oB) (Class.top _) (b.on oA), inf_idem,
        Hom.map_sup]
    have h := (h a b).2 x r
    have p := excess_inf_sup_of_on_compl₂ (a.on (oZ i)) (b.on oB) (Class.top _) (b.on oA)
    have q := excess_inf_sup_of_on_compl₂ (a.on (oZ (i - 1))) (Class.sup _ (a.on (oZ i)) (b.on oB)) (a.on oC) (b.on oA)
    have l : a (Z i) ≤ a (Z (i - 1)) := a.mono (anti (by omega))
    have u : exc (a (Z (i - 1))) (a (Z i) ⊔ b B) = exc (a (Z (i - 1))) (b B) - exc (a (Z i)) (b B) := by
      simp only [exc, ← sup_assoc, sup_of_le_left l]; ring
    have v : exc (a (perm g C)) (b (perm g A)) = x * exc ⊤ A := by simpa using r
    have w : exc ⊤ (b (perm g A)) = exc ⊤ A := by simp [exc]
    have t : binTail x (m + 1) i = (1 - x) * binTail x m i + x * binTail x m (i - 1) := by cases i <;> simp [binTail_succ]
    rw [inf_top_eq, w, h] at p
    rw [u, v, h, h] at q
    rw [Hom.map_sup, Hom.map_sup, Hom.map_inf, t]
    generalize exc ⊤ A = y at p q
    simp only [exc] at p q ⊢
    rw [sup_assoc _ (b B)] at q
    rw [sup_comm (a (Z i)), sup_assoc]
    linear_combination p + q

end Free

namespace IsFree

theorem map_iff (σ : SitedFieldEmbedding Ω Ω') : IsFree j c (σ.comp a) (σ.comp b) ↔ IsFree j c a b :=
  ⟨fun h => ⟨fun X => σ.eq_iff.1 (h.agree X), fun A s _ p => by simpa using h.imitate A s p⟩,
    fun h => ⟨fun X => σ.eq_iff.2 (h.agree X), fun A s _ p => by simpa using h.imitate A s p⟩⟩

theorem comp (h : IsFree j c a b) {c' : SitedFieldEmbedding E F'} (i : SitedFieldEmbedding F' F) (e : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), i (c' X) = c X) :
    IsFree j c' a (b.comp i) := ⟨fun X => by simp [e, h.agree], fun A => h.imitate (i A)⟩

variable (j) in
theorem upow {I : Type} {𝒰 : Ultrafilter I} (x : SitedFieldEmbedding F (FieldUltrapower 𝒰 E)) (e : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), x (c X) = udiag 𝒰 E X) :
    IsFree j c (udiag 𝒰 k) ((j.upow 𝒰).comp x) := by
  refine ⟨fun X => by simp [e], fun A s ε p => ?_⟩
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq (x A)
  obtain ⟨i, h⟩ := (s.eventually_all.2 fun C _ => Metric.tendsto_nhds.1 (tendsto_exc_ultralimit 𝒰 (fun _ => C) fun i => j (X i)) ε p).exists
  exact ⟨X i, fun C m => by simpa [← e] using (h C m).le⟩

variable [Complete E] [Complete k] [Complete F] [Complete Ω] [Complete Ω'] (h : IsFree j c a b)
include h

omit [Complete F] in
theorem isMinimiser {A R : F.Sub ι} (m : IsMinimiser c.range Λ ⊤ A R) : IsMinimiser a.range Λ ⊤ (b A) (b R) := by
  classical
  have le : (b.comp c).range ≤ a.range := (SitedFieldEmbedding.range_le _).2 fun _ _ X => by simp [h.agree]
  obtain ⟨R, -, rfl⟩ := m.mem
  refine isMinimiser_of_le (Class.top _) m.nonneg (by simp [h.agree]) le_top (le_rawHull fun K r => ?_)
  refine SteinbergRankThree.Entropy.le_excess_add_mul_excess_of_imitations_for_cost le m.nonneg (fun s r ε p => ?_) ?_ r (on_univ K)
  · obtain ⟨X, d⟩ := h.imitate A (s.image (a.invOn ·)) (ε := ε / (Λ + 1)) (by have := m.nonneg; positivity)
    refine ⟨⊤, a (j X), Class.top _, ⟨X, trivial, h.agree X⟩, fun C i => ?_⟩
    obtain ⟨C, -, rfl⟩ := r C i
    have := m.nonneg
    have d := d C (Finset.mem_image.2 ⟨_, i, a.invOn_apply⟩)
    rw [le_div_iff₀ (by positivity)] at d
    rw [dist_add_left, ← smul_eq_mul, ← smul_eq_mul, dist_smul₀, Real.norm_of_nonneg this, Emb.excess_hom_eq]
    linarith [dist_nonneg (x := exc C (j X)) (y := exc (a C) (b A))]
  · rintro _ ⟨X, -, rfl⟩ -
    simpa only [← b.excess_hom_eq, Lax.map_top, SitedFieldEmbedding.comp_apply] using m.cost_minimiser_excess_add_le (c.range_self X)

theorem rawHull_eq (p : 0 ≤ Λ) (A : F.Sub ι) : rawHull a.range Λ ⊤ (b A) = rawHull c.range Λ ⊤ A := by
  have m := Maass.isMinimiser (k := c.range) (Class.top _) p A
  simp only [(h.isMinimiser m).eq, m.eq, ← b.excess_hom_eq, Lax.map_top]

theorem zeroEntropy {A : F.Sub Unit} (z : ZeroEntropy a.range (b A)) : ZeroEntropy c.range A := fun q l => (z l).congr fun m => by
  obtain ⟨B, _, -, e, w⟩ := Free.exists_words A (⊤ : k.Sub Unit) m
  rw [← e, ← (w a b).1, Sys.hull_sys, Sys.hull_sys, h.rawHull_eq (by positivity), ← b.excess_hom_eq, Lax.map_top]

variable (h' : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), b' (c X) = a' (j X))
include h'

theorem exc_le_add_rawHull (p : 0 < Λ) (A : F.Sub ι) (C) : exc (a' C) (b' A) ≤ Λ * exc (a C) (b A) + rawHull c.range Λ ⊤ A / Λ := by
  have m := Maass.isMinimiser (k := c.range) (Class.top _) p.le A
  obtain ⟨R, e⟩ := c.range_apply.1 m.mem
  rw [← e] at m
  refine (excess_triangle₄ _ (b' (c R)) _).trans (add_le_add ?_ ((le_div_iff₀' p).2 (by simpa using m.mul_share_le)))
  grw [h', Emb.excess_hom_eq, ← a.excess_hom_eq, ← h.agree, (h.isMinimiser m).exc_le_mul_exc_sup (a.range_self C) le_top, ← le_sup_left]

theorem exc_le_of_zeroEntropy {A : F.Sub Unit} (z : ZeroEntropy c.range A) (C) : exc (a' C) (b' A) ≤ exc (a C) (b A) := by
  by_contra! l
  have top : exc (a' C) (b' A) ≤ exc ⊤ A := (excess_mono₃ le_top le_rfl).trans (by simp [exc])
  have pos : 0 < exc ⊤ A := by linarith [exc_nonneg (a C) (b A)]
  obtain ⟨x, ex⟩ : ∃ x, exc (a C) (b A) = x * exc ⊤ A := ⟨_, (div_mul_cancel₀ _ pos.ne').symm⟩
  obtain ⟨y, ey⟩ : ∃ y, exc (a' C) (b' A) = y * exc ⊤ A := ⟨_, (div_mul_cancel₀ _ pos.ne').symm⟩
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left (ex ▸ exc_nonneg ..) pos
  have y1 : y ≤ 1 := by nlinarith
  obtain ⟨ε, p, lt⟩ := exists_pos_add_of_lt' (show x < (x + y) / 2 by nlinarith)
  have q : 1 < Real.exp (ε ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  have one := tendsto_binTail_one (p := y) (t := x + ε) (k := fun m => ⌈(x + ε) * m⌉₊) (by linarith) y1 (by linarith)
    (.of_forall fun m => (Nat.ceil_lt_add_one (by positivity)).le)
  refine absurd (le_of_tendsto_of_tendsto' one ((tendsto_pow_atTop_atTop_of_one_lt q).inv_tendsto_atTop.add (z q)) fun m => ?_) (by simp)
  obtain ⟨B, Z, -, e, w⟩ := Free.exists_words A C m
  have key := h.exc_le_add_rawHull h' (Λ := Real.exp (ε ^ 2) ^ m) (by positivity) B (Z ⌈(x + ε) * m⌉₊)
  grw [(w a b).2 x ex, (w a' b').2 y ey, binTail_hoeffding x0 (by linarith) p.le (Nat.le_ceil _)] at key
  refine le_of_mul_le_mul_right (key.trans_eq ?_) (pow_pos pos m)
  have r : exc ⊤ B = exc ⊤ A ^ m := by simpa using congrArg Sys.rank e
  rw [Pi.inv_apply, ← e, Sys.hull_sys, r, show -2 * ε ^ 2 * m = -((2 : ℕ) * (m * ε ^ 2)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul]
  field_simp

variable [IsRich E] (z : ∀ A, ZeroEntropy c.range A)
include z

theorem generic (A : F.Sub ι) (C) : exc (a' C) (b' A) ≤ exc (a C) (b A) := by
  cases isEmpty_or_nonempty ι
  · simp [show C = ⊥ from rk_eq_zero.1 (le_antisymm ((rk_mono le_top).trans (by simp)) (rk_nonneg C)), exc]
  obtain ⟨S, s, oA, oC⟩ := Site.exists_large ((eventually_on A).and (eventually_on C))
  obtain ⟨Φ, p, o⟩ : ∃ Φ : E.Sub (ι ⊕ Unit), IsPacking Φ ∧ On Sᶜ Φ :=
    let ⟨Φ, p, _⟩ := (IsRich.out (k := E)).packings ι
    let ⟨g, o⟩ := exists_on_compl s Φ
    ⟨_, p.perm g, o⟩
  have e := h.exc_le_of_zeroEntropy h' (z (pack (c Φ) A)) (pack (j Φ) C)
  simp only [Hom.map_pack, h.agree, h'] at e
  rwa [((p.hom j.toHom).hom a.toHom).excess_pack_eq_div_card (On.indep_compl (a.on oC) (a.on (j.on o))) (On.indep_compl (b.on oA) (a.on (j.on o))),
    ((p.hom j.toHom).hom a'.toHom).excess_pack_eq_div_card (On.indep_compl (a'.on oC) (a'.on (j.on o))) (On.indep_compl (b'.on oA) (a'.on (j.on o))),
    div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at e

omit h' in
theorem exists_emb (h' : IsFree j c a' b') : ∃ σ : PartialFieldEmb (a.range ⊔ b.range) Ω',
    (∀ {ι : Type} [Finite ι] (C : k.Sub ι), σ (a C) = a' C) ∧ ∀ {ι : Type} [Finite ι] (A : F.Sub ι), σ (b A) = b' A := by
  obtain ⟨σ, p, q⟩ := PartialFieldEmb.exists_sup (a.transfer a') (b.transfer b') (by
    rintro ι _ _ _ ⟨A, -, rfl⟩ ⟨C, -, rfl⟩
    simpa [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm] using (h.generic h'.agree z A C).antisymm (h'.generic h.agree z A C))
  exact ⟨σ, fun C => (p (a.range_self C)).trans (by simp), fun A => (q (b.range_self A)).trans (by simp)⟩

end IsFree
end SteinbergForms
