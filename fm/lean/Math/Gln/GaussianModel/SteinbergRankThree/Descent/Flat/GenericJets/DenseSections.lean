import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

namespace SteinbergRankThree.Descent.Flat

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {Ω : Lin} [Tensor Ω] {k c E : SubField Ω} {N R B Y : Ω.Sub Unit} {s δ Λ θ : ℝ}

structure Reduced (k c E : SubField Ω) (N Y : Ω.Sub Unit) (s δ : ℝ) (M : Ω.Sub Unit) (π : Ω.Map Unit Unit) : Prop where
  const : c M
  map : k π.graph
  le : M ≤ N
  relations : ∃ J, c J ∧ N ≤ M ⊔ J ∧ exc J Y ≤ δ
  sparse {Z} : k Z → rk (M ⊓ π.preimage Z) ≤ s * rk Z + δ
  source : ∃ Z, k Z ∧ M ≤ π.preimage Z ∧ s * rk Z ≤ rk M + δ
  kernel : ∃ Z, E Z ∧ M ⊓ Y ≤ π.preimage Z ∧ s * rk Z ≤ rk (M ⊓ Y) + δ

theorem Reduced.mono {M π} {ε : ℝ} (h : Reduced k c E N Y s δ M π) (l : δ ≤ ε) : Reduced k c E N Y s ε M π :=
  ⟨h.const, h.map, h.le, by grw [← l]; exact h.relations, fun z => by grw [← l]; exact h.sparse z, by grw [← l]; exact h.source,
    by grw [← l]; exact h.kernel⟩

theorem exists_reduced [Complete Ω] (rk₀ : k.Rich) (rc : c.Rich) (kc : k ≤ c) (ke : k ≤ E) (n : c N) (r : k R) (y : E Y) (le : N ≤ R) (s0 : 0 ≤ s)
    (l : 0 ≤ Λ) (t : 0 ≤ θ) (d : 0 ≤ δ)
    (cover : ∀ Z, k Z → Z ≤ R → ∀ L ∈ Set.Icc 0 (2 * Λ), rawHull c L (N ⊓ Z) B ≤ s * rawHull k L Z B + δ)
    (few : s * rawHull k (2 * Λ) R B ≤ rawHull c Λ N B + δ)
    (thick : ∀ J, c J → J ≤ R → exc J Y ≤ θ * (Λ * exc J B) + δ / (1 + s)) (target : exc N Y = s * exc R Y) :
    ∃ M π, Reduced k c E N Y s ((2 * θ + 5) * δ) M π ∧ rk M ≤ 2 * Λ * exc N B := by
  have l2 : 0 ≤ 2 * Λ := by positivity
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k (2 * Λ) R B J := ⟨_, isMinimiser r l2 B⟩
  obtain ⟨K, w⟩ : ∃ K, IsMinimiser c (2 * Λ) N B K := ⟨_, isMinimiser n l2 B⟩
  obtain ⟨M, m, mn, bot, top, rm⟩ := rc.exists_compl_in (le_baseConstantPart w.mem) n
  obtain ⟨C, kC, i⟩ := rk₀.exists_isCompl (le_baseConstantPart j.mem)
  obtain ⟨π, p, ker, -⟩ := rk₀.exists_map (κ := Unit) j.mem kC (rk_add_of_isCompl i)
  have img (X) : rk (π.image X) = exc X J := by rw [← ker, π.rk_image]
  have c₁ := cover R r le_rfl Λ ⟨l, by linarith⟩
  have c₂ := cover R r le_rfl _ ⟨l2, le_rfl⟩
  rw [inf_eq_left.2 le] at c₁ c₂
  have sj : s * (Λ * exc J B) ≤ 2 * δ := by linarith [mul_le_mul_of_nonneg_left (j.tangent l) s0]
  have sk : Λ * exc K B ≤ 2 * δ := by linarith [w.tangent l]
  have size : s * exc R J ≤ rk M + 3 * δ := by
    linarith [mul_le_mul_of_nonneg_left j.corank_le_unnormalisedHull s0, rawHull_le (N := N) (A := B) l w.mem]
  have d₁ : δ / (1 + s) ≤ δ := div_le_self d (by linarith)
  have d₂ : s * (δ / (1 + s)) ≤ δ := by field_simp; linarith
  have td := mul_nonneg t d
  refine ⟨M, π, ?_, rm.trans_le (w.corank_le_unnormalisedHull.trans (unnormalisedHull_le_mul n l2))⟩
  refine ⟨m, p, mn, ⟨K, w.mem, top.ge.trans (sup_le (inf_le_left.trans le_sup_right) le_sup_left), ?_⟩, fun {Z} z => ?_,
    ⟨π.image R, p.image r, Lin.Map.image_le_iff.1 (by gcongr; exact mn.trans le), by rw [img]; linarith⟩,
    π.image (R ⊓ Y), Class.HasMap.image (ke p) (E.inf (ke r) y), Lin.Map.image_le_iff.1 (by gcongr; exact mn.trans le), ?_⟩
  · linarith [thick K w.mem (w.le.trans le), mul_le_mul_of_nonneg_left sk t]
  · have z' : k (R ⊓ π.preimage Z) := k.inf r (p.preimage z)
    have a := w.excess_le_rawHull (c.inf m (kc (p.preimage z))) (inf_le_left.trans mn)
    have b : rawHull c (2 * Λ) (M ⊓ π.preimage Z) B ≤ rawHull c (2 * Λ) (N ⊓ (R ⊓ π.preimage Z)) B :=
      unnormalisedHull_mono l2 le_rfl (by order) le_rfl
    have e : exc (R ⊓ π.preimage Z) J ≤ rk Z := img _ ▸ rk_mono (Lin.Map.image_le_iff.2 inf_le_right)
    rw [excess_eq_rank_sub_rank_inf₂, show M ⊓ π.preimage Z ⊓ K = ⊥ by order, rk_bot] at a
    linarith [cover _ z' inf_le_left _ ⟨l2, le_rfl⟩, mul_le_mul_of_nonneg_left ((rawHull_le (A := B) l2 j.mem).trans (add_le_add e le_rfl)) s0]
  · have e : exc (R ⊓ Y) J = exc R J - exc R Y + exc J Y := by
      have := j.le
      simp only [excess_eq_rank_sub_rank_inf₂]; rw [show R ⊓ Y ⊓ J = J ⊓ Y by order, inf_eq_right.2 j.le]; ring
    rw [img, e]
    linarith [mul_le_mul_of_nonneg_left (thick J (kc j.mem) j.le) s0, mul_le_mul_of_nonneg_left sj t, excess_eq_rank_sub_rank_inf₂ M Y, excess_mono₃ mn (le_refl Y)]

end SteinbergRankThree.Descent.Flat
