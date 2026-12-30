import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Frame

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots Shrinks)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {Q : Problem K (m + 1) G} {R : Room L}

theorem le_of_killed {n : ℕ} {π : Fin n → Bop K} {e D C k x : Bop K} {Z : Set Site} {r θ cost : ℝ} (blocks : Stage.Blocks Z π) (rank : ∀ i, (π i).rank = r) (pe : IsProj e) (oe : e.On Z)
    (pD : IsProj D) (pC : IsProj C) (oD : D.On Zᶜ) (oC : C.On Zᶜ) (DC : D * C = 0) (CD : C * D = 0) (pk : IsProj k) (s : Shrinks x cost) (t0 : 0 ≤ θ)
    (narrow : ∀ i, Deep θ (π i * D * (k * x))) (wide : Deep θ (e * C * (k * x))) : θ * (n * r * D.rank + e.rank * C.rank - (1 - k).rank) ≤ cost := by
  have op : (∑ i, π i).On Z := .sum fun i _ => blocks.on i
  have d := disjoint_compl_right (a := Z)
  have a : (∑ i, π i) * D * (e * C) = 0 := by rw [(oe.commute oD d).symm.mul_mul_mul_comm, DC, mul_zero]
  have b : e * C * ((∑ i, π i) * D) = 0 := by rw [(op.commute oC d).symm.mul_mul_mul_comm, CD, mul_zero]
  have p := blocks.proj_sum.mul pD (op.commute oD d); have q := pe.mul pC (oe.commute oC d)
  have proj : IsProj ((∑ i, π i) * D + e * C) := ⟨p.deep.add q.deep, by simp only [add_mul, mul_add, a, b, p.idem, q.idem, add_zero, zero_add]⟩
  have deep : Deep θ (((∑ i, π i) * D + e * C) * k * x) := by
    rw [mul_assoc _ k, add_mul, Finset.sum_mul, Finset.sum_mul]; exact .add (.sum fun i _ => narrow i) wide
  have sum := Bop.rank_add_of_orthogonal p.idem q.idem a b
  rw [op.rank_mul oD d, oe.rank_mul oC d, blocks.rank_sum] at sum
  simp only [rank, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at sum
  generalize (∑ i, π i) * D + e * C = E at proj deep sum
  have := Bop.len_le_add θ E (E * k)
  grw [← mul_one_sub, proj.deep.len_mul_left (t := θ) (1 - k), pk.compl.len t0, proj.len t0, sum] at this
  linarith [s.le_len_mul (E * k) θ, deep.len]

omit [SteinbergRankThree.Datum] in
theorem narrow_count {f o θ v r x y : ℝ} (f0 : 0 < f) (f₁ : 16 * f ≤ ε) (f₂ : 16 * f < 1) (o0 : 0 < o) (t0 : 0 < θ) (v0 : 0 < v) (one : 1 ≤ f * o * θ) (r1 : r ≤ 1)
    (h : (1 - 5 * f) * θ * x ≤ (o * θ + 1) * y) (y0 : 0 ≤ y) (k : (1 - f) * ((1 - f) * r - f) * (o * θ) * (f * v) ≤ (1 + f) * (x + f * (o * θ)) * (f * v)) : (r - ε) * θ ≤ y := by
  obtain l | r0 := le_or_gt r (16 * f); · nlinarith
  have p := mul_pos o0 t0; have f5 : 0 ≤ 1 - 5 * f := by linarith
  replace k := le_of_mul_le_mul_right k (mul_pos f0 v0)
  grw [← show (1 + f) * (r - 4 * f) ≤ (1 - f) * ((1 - f) * r - f) by nlinarith [mul_pos f0 f0, mul_pos (mul_pos f0 f0) (r0.trans' (by positivity : 0 < 16 * f))], mul_assoc] at k
  grw [← show (r - 5 * f) * (o * θ) ≤ x by linarith [le_of_mul_le_mul_left k (by linarith)]] at h
  refine le_of_mul_le_mul_left (a := (1 + f) * (o * θ)) ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (show (1 + f) * (r - ε) ≤ (1 - 5 * f) * (r - 5 * f) by nlinarith) (mul_pos p t0).le]

omit [SteinbergRankThree.Datum] in
theorem wide_count {n d p x r s C : ℝ} (d0 : 0 < d) (d3 : 0 ≤ 1 - 3 * d) (gain : 20 * d ≤ p * x) (hp : p ∈ Icc 0 1) (n4 : 4 ≤ n) (small : C ≤ d * n) (r1 : r ≤ 1) (s1 : s ≤ 1) :
    ¬(1 - 3 * d) * (n * p * r + (1 - d) * (n + 4) * s - (n + 4) * (s + 2 * d)) ≤ n * ((r - x) * p + d) + C := by
  have n0 : 0 < n := by linarith
  have dn := mul_pos d0 n0; have : 0 < d * (n + 4) := by positivity
  linarith [mul_le_mul_of_nonneg_left gain n0.le, mul_le_mul_of_nonneg_left s1 (mul_nonneg d3 this.le), mul_pos d0 this, mul_le_mul_of_nonneg_left n4 d0.le,
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hp.1 r1).trans hp.2) dn.le]

theorem exists_clean {x : Roots ℂ_[ℓ]} (h : Roots.log x ≠ 0) : ∃ A : Leaf.Annulus, ∀ y, ‖y - x‖₊ ≤ Leaf.pw A.depth → y ∈ A.set 0 := by
  obtain ⟨r, q, small⟩ := Roots.exists_le_norm ℂ_[ℓ] (half_pos (nnnorm_pos.2 h))
  obtain ⟨d, -, l⟩ := Leaf.Potential.exists_btwn (lt_min (show (0 : NNReal) < ⟨r, q.le⟩ from q) one_pos)
  replace l := lt_min_iff.1 l
  refine ⟨⟨x, d, ∅, mod_cast Leaf.powNeg_lt_one_iff.1 l.2, _, half_pos (norm_pos_iff.2 h), fun y a _ => le_of_not_ge fun k =>
    (small (y - x) ((y - x).nnnorm_log_le.trans' ?_)).not_gt (a.trans_lt l.1)⟩, fun _ h => ⟨by simpa, by simp⟩⟩
  rw [← NNReal.coe_le_coe]; simp; linarith [norm_le_insert (Roots.log y) (Roots.log x)]

theorem mean_nonneg {Y} (t : AffinoidFractionData b R A Y) (X : L.Listing (gauss m) {c}) (i S θ) : 0 ≤ mean t X i S θ := by
  simpa using mean_le (t := t) (i := i) (S := S) (T := S) (θ := θ) (θ' := θ) (u := 0) (v := 1) fun _ => .inl (by simp [Bop.len_nonneg])

theorem exists_stocked {r : ℝ} (s : Stock L b.home) (pμ : 0 < μ) (holds : A.Holds μ c) (p : 0 < r) : HoldsForStageData b A Q fun {R Y} _ => (stocked Y s c).NeBot ∧ R.cut.rank ≤ r := by
  refine ⟨r, p, (show Interior A (coords m) (s.reach {c} ∩ _) from ⟨μ, pμ, (s.bounded _).subset inter_subset_left, 1, one_pos, inter_subset_right⟩).eventually.mono
    fun _ sub Y l _ R _ small _ => .of_forall fun _ => ⟨comap_neBot fun T h => ?_, small⟩⟩
  obtain ⟨X, ⟨unit, stock⟩, h, zone⟩ := ((s.out (V := {c}) (by simp)).and_eventually ((eventually_inf_principal.1 h).and <| lists_le <|
    on_pieces (p := fun z => z ∈ A.zone μ (coords m) 1) <| generic_zone holds)).exists
  exact ⟨⟨X, fun j z i => l (sub ⟨(stock j).2 i, zone j z i⟩)⟩, h ⟨unit, (stock · |>.1)⟩⟩

end SteinbergForms.Filling.Chow
