import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.ThinCells
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.ProductCount

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Finset Lin.Sub FormsAsCovers.Blur.Gauss

variable {ι σ α : Type} [Finite ι] [Fintype σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} (d : Depth W p) {S T : Set Site} {q r ρ Λ D h : ℝ}

theorem Thin.isPencil_sup {Z : (σ → Qbar) → L.Sub Unit} (t : Thin W T .univ q D h 0 Z) (c : T.Countable) {A : L.Sub ι} (o : On Tᶜ A) (D0 : 0 < D) {N δ : ℝ} (N0 : 0 < N)
    (l : Nat.card ι * (D * h) ≤ Gauss.corank₃ A * δ ^ 2 * N) (x e) : IsPencil W (q * Gauss.corank₃ A) D N δ fun c => A ⊔ (Z (x + c • e)).pow ι := by
  obtain ⟨Y, on, bd, size, r, near⟩ := t.out (x := x) trivial e
  obtain ⟨S, c', s⟩ := exists_on A
  have q0 := t.nonneg.1; have a0 := Gauss.corank_nonneg₃ A
  have : q ≤ 1 - rk Y := Pencil.Line.le_of_forall_mul (h := q * h) fun θ p => by
    have := le_of_abs_le ((abs_rk_sub_le ..).trans (near 0 trivial θ p))
    simp only [Spec.rk_eq, Emb.rk_eq, zero_smul, add_zero] at this
    linarith [(t.rank (x := x) trivial).1]
  have i := (On.indep_compl on ((line W).emb.on o)).symm
  refine ⟨S ∪ T, (line W).emb A ⊔ Y.pow ι, ∅, c'.union c, fun _ => Class.sup _ (On.inl s) (On.inr (Class.pow _ (t.on _))), Class.sup _ ((line W).neutral A).1 (Class.pow _ bd), ?_, ?_,
    by simp [N0.le], fun c _ => ?_⟩
  · rw [ht_sup_pow ((line W).neutral A).1 bd i, ((line W).neutral A).2, Emb.rk_eq]
    have := mul_le_mul_of_nonneg_left size a0
    simp only [Gauss.corank₃] at this ⊢; linarith
  · rw [corank_sup_pow i, r.antisymm this, Gauss.corank₃, Emb.rk_eq, ← Gauss.corank₃, sub_self, abs_zero]; positivity
  grw [distAt_eq ((line W).posDiv c (by positivity)), Hom.map_sup, Lax.map_pow, red_sup_pow i, red_sup_pow (On.indep_compl ((line W).emb.on (t.on _)) ((line W).emb.on o)).symm,
    dist_sup_sup, dist_self, zero_add, dist_pow, near c trivial _ (by positivity)]
  field_simp; linarith

theorem excess_red_sup_pow_eq_corank_mul {X A : L.Sub ι} {K : L.Sub Unit} (x : On Tᶜ X) (a : On Tᶜ A) (k : On T K) :
    exc (d.red X) (d.red (A ⊔ K.pow ι)) = Gauss.corank₃ K * exc (d.red X) (d.red A) := by
  rw [← compl_compl T] at k
  have u := corank_sup_red_pow_of_compl d (on_redAt a) k; have v := corank_sup_red_pow_of_compl d (Class.sup _ (on_redAt x) (on_redAt a)) k
  simp only [red_sup_pow' d a k, exc, ← sup_assoc, Gauss.corank₃] at u v ⊢; linarith

theorem siegel {A : α → L.Sub ι} {B K : α → L.Sub Unit} {N N' C : L.Sub ι} {P X₀ : L.Sub Unit} (apart : Disjoint S T) (a : ∀ ω, On S (A ω)) (n : On S N) (n' : On S N')
    (k : ∀ ω, On T (K ω)) (b : ∀ ω, On (S ∪ T)ᶜ (B ω)) (o : On (S ∪ T)ᶜ P) (c : On Tᶜ C) (x : On Sᶜ X₀) (q0 : 0 < q) (r0 : 0 < r)
    (rank : ∀ ω, |Gauss.corank₃ (A ω) - 1| ≤ 1 / 16 ∧ Gauss.corank₃ (K ω) = r ∧ Gauss.corank₃ (B ω) ∈ Set.Icc (15 / 16 * q) q)
    (few : exc ⊤ X₀ ≤ ρ) (zero : ∀ ω, exc X₀ (B ω ⊔ K ω) ≤ q * r / 16) (many : ∀ X, exc N X ≤ Λ → ∃ ω, d.miss (A ω ⊔ (K ω).pow ι) X ≤ r / 16)
    (holds : ∀ ω, exc (d.red C) (d.red (A ω ⊔ (B ω).pow ι)) + d.miss (B ω) P ≤ 9 / 16 * q) :
    q / 16 * Λ ≤ exc (d.red (N ⊓ P.pow ι)) (d.red C ⊔ d.red N') + rk N' * ρ := by
  have unit (X : L.Sub Unit) : 1 - rk X = Gauss.corank₃ X := by simp [Gauss.corank₃]
  refine (greedy d (V := d.red C ⊔ d.red (X₀.pow ι)) (q := 17 / 16 * r) (On.inl n) o (by positivity) (by positivity) fun X l => ?_).trans ?_
  · obtain ⟨ω, miss⟩ := many X l
    obtain ⟨ra, rk', lo, hi⟩ := rank ω
    rw [abs_le] at ra
    have off := On.mono (k ω) apart.subset_compl_left
    have eq : Gauss.corank₃ (A ω ⊔ (K ω).pow ι) = r * Gauss.corank₃ (A ω) := by rw [corank_sup_pow (On.indep_compl (a ω) off), unit, rk']
    refine ⟨A ω ⊔ (K ω).pow ι, B ω, Class.sup _ (On.inl (a ω)) (On.inr (Class.pow _ (k ω))), b ω, by rw [eq]; nlinarith, ?_⟩
    have u : exc (d.red C) (d.red (A ω ⊔ (K ω).pow ι ⊔ (B ω).pow ι)) = r * exc (d.red C) (d.red (A ω ⊔ (B ω).pow ι)) := by
      rw [sup_right_comm, excess_red_sup_pow_eq_corank_mul d c (Class.sup _ (On.mono (a ω) apart.subset_compl_right) (Class.pow _ (On.mono (b ω) (by simp)))) (k ω), rk']
    have v : exc (X₀.pow ι) (A ω ⊔ (K ω).pow ι ⊔ (B ω).pow ι) = Gauss.corank₃ (A ω) * exc X₀ (B ω ⊔ K ω) := by
      have on : On Sᶜ (B ω ⊔ K ω) := Class.sup _ (On.mono (b ω) (by simp)) off
      rw [sup_right_comm, sup_assoc, ← pow_sup, exc, sup_left_comm, ← pow_sup, GaussianFoundations.rk_sup_pow (On.indep_compl (a ω) (Class.sup _ x on)),
        GaussianFoundations.rk_sup_pow (On.indep_compl (a ω) on), exc, Gauss.corank₃]; ring
    have a0 := Gauss.corank_nonneg₃ (A ω); have b0 := Gauss.corank_nonneg₃ (B ω)
    grw [excess_sup_le₂, u, Spec.excess_spec_le _ (X₀.pow ι), v, zero, miss, eq]
    refine le_of_eq_of_le (b := r * (exc (d.red C) (d.red (A ω ⊔ (B ω).pow ι)) + Gauss.corank₃ (A ω) * (q / 16 + d.miss (B ω) P) + Gauss.corank₃ (B ω) / 16 + 17 / 256 * q)) (by ring) ?_
    rw [mul_left_comm]; gcongr
    nlinarith [holds ω, d.miss_nonneg (A := B ω) (C := P), exc_nonneg (d.red C) (d.red (A ω ⊔ (B ω).pow ι))]
  have := rk_nonneg N'
  grw [excess_triangle₄ _ (d.red C ⊔ d.red N'), excess_sup_sup, excess_self₃, zero_add, Spec.excess_spec_le _ N', exc_pow_eq_rk_mul_one_sub (On.indep_compl n' x), unit, corank_eq_exc_top, few]

end FormsAsCovers.Blur.Thick.Slides
