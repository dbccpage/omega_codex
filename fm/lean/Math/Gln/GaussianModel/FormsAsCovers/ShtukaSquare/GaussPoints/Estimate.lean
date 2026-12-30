import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Grid
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Schwarz

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations GaussianFoundations.Galois Maass Finset Filter
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {q D D' N N' δ h C : ℝ} {T T' : Set Site}

theorem IsPencil.of_member {Z : Qbar → L.Sub ι} {Y} (m : (line W).Member T (q * D) (q * h) Z Y) (c : T.Countable) (e : corank₃ (Z 0) = q) (D0 : 0 < D) (N0 : 0 < N)
    (l : D * h ≤ δ ^ 2 * N) : IsPencil W q D N δ Z := by
  have q0 := e ▸ corank_nonneg₃ (Z 0)
  refine ⟨T, Y, ∅, c, m.on_value, m.bdl, m.ht_le, by rw [corank₃, m.rk_eq 0, ← corank₃, e, sub_self, abs_zero]; positivity, by simpa using N0.le,
    fun c _ => (m.near c (by positivity)).trans ?_⟩
  rw [mul_assoc]; gcongr; field_simp; linarith

theorem member_sup {Z : Qbar → L.Sub ι} {Y} (m : (line W).Member T D h Z Y) {X : L.Sub Unit} (o : On T' X) (d : Disjoint T T') :
    (line W).Member (T ∪ T') ((1 - rk X) * D) ((1 - rk X) * h) (fun c => Z c ⊔ X.pow ι) (Y ⊔ ((line W).emb X).pow ι) := by
  have n := (line W).neutral X
  have a := m.on
  have b := (line W).emb.on o
  have i : Indep Y ((line W).emb X) := by sites
  have z : 0 ≤ 1 - rk X := by simpa using rk_le_card X
  refine ⟨by sites, fun c => by sites [m.on_value c], Class.sup _ m.bdl (Class.pow _ n.1), ?_, mul_nonneg z m.nonneg, fun c θ p => ?_⟩
  · rw [ht_sup_pow m.bdl n.1 i, n.2]; simpa using mul_le_mul_of_nonneg_left m.ht_le z
  · grw [Hom.map_sup, Lax.map_pow, distAt_eq ((line W).posDiv c p), dist_red_sup_le ((line W).posDiv c p) i (by sites [(line W).emb.on (m.on_value c)]), Emb.rk_eq,
      m.near c p, mul_assoc]

variable {n M B : ℕ} [HasField n] {p : Nat.Primes} {𝕜 : Residue W p} {Y Z : Cycle n 𝕜 σ}

theorem Grid.estimate {β} (G : Grid Y Z β M B) (many : M ^ Fintype.card σ ≤ C * Fintype.card G.P) {d : Depth W p} {ε ε' : Root p} (Λ : Lifts p σ δ)
    {A : (σ → Qbar) → (σ → Qbar) → L.Sub ι} (first : ∀ b, Λ.Ruled W ε q D N (A · b)) (second : ∀ a, Λ.Ruled W ε' q D' N' (A a)) (q0 : 0 < q)
    (f : Fits d ε M D N δ) (f' : Fits d ε' B D' N' δ) (few : M ≤ δ * p) (few' : B ≤ δ * p) (X : L.Sub ι) :
    𝔼 j, 𝔼 i, 𝔼 k, 𝔼 i', d.defect q (A (ε.point (Λ.lift (G.dir j) i) (Λ.u i)) (ε'.point (Λ.lift (G.slide j k) i') (Λ.u i'))) X ≤
      C * 𝔼 b, 𝔼 i', 𝔼 a, 𝔼 i, d.defect q (A (ε.point (Λ.lift a i) 0) (ε'.point (Λ.lift b i') 0)) X + (C + 1) * (Fintype.card σ * (61 * δ)) := by
  have M0 := f.side_pos; have B0 := f'.side_pos; have d0 := f.pos
  have : Nonempty G.P := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun z => many.not_gt (by rw [z, Nat.cast_zero, mul_zero]; positivity))
  have slide j a : 𝔼 k, 𝔼 i', d.defect q (A a (ε'.point (Λ.lift (G.slide j k) i') (Λ.u i'))) X ≤
      𝔼 b, 𝔼 i', d.defect q (A a (ε'.point (Λ.lift b i') 0)) X + Fintype.card σ * (61 * δ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_le_iff₀' (by positivity)]
    exact (second a).sum_le q0 f' X few' (G.box j)
  have dir b : 𝔼 j, 𝔼 i, d.defect q (A (ε.point (Λ.lift (G.dir j) i) (Λ.u i)) b) X ≤
      C * (𝔼 a, 𝔼 i, d.defect q (A (ε.point (Λ.lift a i) 0) b) X + Fintype.card σ * (61 * δ)) := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (mod_cast Fintype.card_pos), mul_right_comm]
    exact ((first b).sum_le q0 f X few G.simple).trans
      (mul_le_mul_of_nonneg_right many (add_nonneg (expect_mem fun _ => expect_mem fun _ => d.defect_mem q0 ..).1 (by positivity)))
  refine (expect_le_expect fun j _ => expect_le_expect fun i _ => slide j _).trans ?_
  have := expect_le_expect (s := univ) fun b _ => expect_le_expect (s := univ) fun i' _ => dir (ε'.point (Λ.lift b i') 0)
  simp only [mul_add, expect_add_distrib, Fintype.expect_const, ← mul_expect] at this ⊢
  rw [← expect_product', expect_comm, expect_congr rfl fun _ _ => expect_comm ..]
  simp only [expect_product]; linarith

end FormsAsCovers.Blur.Gauss
