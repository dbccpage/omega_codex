import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.ChartDivision

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Filter Flat
open scoped NNReal

variable [Datum] {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]

theorem Flat.nef_diagonalProximity (γ : GL (Fin 3) ℚ_[ℓ]) : Half.Nef ⊥ fun z : Hs × Hs => canon z.1 ^ 2 * canon z.2 ^ 2 * diagonalProximity (γ • z.1) z.2 := by
  obtain ⟨j, f, -, e⟩ := Ideals.exists_unit γ
  convert (((f ⊥).1.comp isFn_fst).nef.pow 2).mul (toric_twoPeak.nef.comp (φ := fun z : Hs × Hs => (γ • z.1, z.2)) (by is_fn)) using 2 with z
  simp only [Pi.mul_apply, Pi.pow_apply, e z.1, diagonalProximity]
  have := canon_ne_zero (γ • z.1); have := canon_ne_zero z.2
  field_simp

namespace Branch
variable (e : Branch P Δ H)

theorem exists_charts {ω : P → ℝ≥0} {g} (x : Half.Nef ⊥ (ω * graphsOf e.a e.b (support e.ψ) logGap g))
    (y : ∀ δ, Half.Nef ⊥ fun z => ω z * (diagonalProximity (unitMat δ • e.a.leaf z) (e.b.leaf z) ^ 12 / graphsOf e.a e.b (support e.ψ) twist g z)) (R) :
    ∃ s : Finset (P → Cl), (∀ z ∈ region P R, maxNorm s z = ω z) ∧
      ∀ θ ∈ s, IsFn ⊥ θ ∧ ∀ (σ : Scale) (i : σ) (𝕜), HasDivision 𝕜 (region P R) ω θ e.slide.Level (e.weight i g) := by
  classical
  obtain ⟨s, a, x⟩ := x R
  choose t b y using fun δ => y δ R
  obtain ⟨F, f⟩ := Flat.exists_finset e.a e.b e.edge.compact (isCompact_singleton (x := g)) R
  have l {δ} (m : Lam.shift (e.a.base g) (e.b.base g) δ ∈ support e.ψ) {θ} (n : θ ∈ t δ) (z) (r : z ∈ region P R) :
      ‖θ z‖₊ * spread (unitMat δ • e.a.leaf z) (e.b.leaf z) ≤ ω z := by
    grw [(Finset.le_sup (f := fun g : P → Cl => ‖g z‖₊) n).trans (y δ r).le, mul_assoc, div_mul_eq_mul_div]
    refine mul_le_of_le_one_right' (div_le_one_of_le₀ (le_trans (b := twist _ _) (le_sup_of_le_right (mul_comm ..).le) ?_) zero_le)
    obtain ⟨ε, d⟩ := exists_nearest e.a e.b e.edge.sparse g z
    rw [d.graphsOf le_rfl twist_eq_one]
    obtain rfl | n := eq_or_ne δ ε
    · rw [ite_eq_left m]
    · rw [twist_eq_one (d δ n m)]; split; exacts [one_le_twist .., le_rfl]
  refine ⟨s ∪ {δ ∈ F | Lam.shift (e.a.base g) (e.b.base g) δ ∈ support e.ψ}.biUnion t, fun z r => ?_, ?_⟩; swap
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    rintro θ (m | ⟨δ, m, n⟩)
    · exact ⟨a θ m, fun σ i 𝕜 => e.hasDivision_off i ⟨(a θ m).mono bot_le, fun z r => x r ▸ Finset.le_sup (f := fun g : P → Cl => ‖g z‖₊) m⟩ _⟩
    · exact ⟨b δ θ n, fun σ i 𝕜 => e.hasDivision_near i m.2 ((b δ θ n).mono bot_le) (l m.2 n)⟩
  replace f : graphsOf e.a e.b (support e.ψ) logGap g z = _ := f _ (fun _ n _ _ => ite_eq_right n) (by simp +contextual [logGap_of_far]) g rfl z r
  rw [maxNorm, Finset.sup_union, Finset.sup_biUnion, ← maxNorm, x r, Pi.mul_apply]
  refine le_antisymm (sup_le (mul_le_of_le_one_right' (f.trans_le (Finset.prod_le_one fun _ _ => by split <;> simp))) (Finset.sup_le fun δ m =>
    Finset.sup_le fun θ n => (le_mul_of_one_le_right' (one_le_spread ..)).trans (l (Finset.mem_filter.1 m).2 n z r))) ?_
  by_cases o : graphsOf e.a e.b (support e.ψ) logGap g z = 1
  · simp [o]
  obtain ⟨δ, n, o⟩ := Finset.exists_ne_one_of_prod_ne_one (f.symm.trans_ne o)
  obtain ⟨m, o⟩ := ite_ne_right_iff.1 o
  replace o := (logGap_le_one ..).lt_of_ne o
  refine le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_filter.2 ⟨n, m⟩) (le_of_le_of_eq ?_ (y δ r).symm))
  simp [(nearest_of_logGap e.edge.sparse m o).graphsOf le_rfl twist_eq_one, twist, diagonalProximity_eq_one ((gap_le_logGap ..).trans_lt o), spread_of_logGap o]

theorem exists_division [IsLamination P Δ H] (e : Branch P Δ H) {p : Polarisation P Δ} (x : e.a.TameCanon p) (y : e.b.TameCanon p) :
    ∃ ν ∈ powers H p, ∀ μ : Line P Δ H, (μ - ν).Nef → ∀ R g, ∃ (n : ℕ) (θ : Fin n → P → Cl), (∀ c, IsFn ⊥ (θ c)) ∧
      (∀ z ∈ region P R, Finset.univ.sup (‖θ · z‖₊) = μ.ω g z) ∧
        ∀ (σ : Scale) (i : σ) (𝕜 c), HasDivision 𝕜 (region P R) (μ.ω g) (θ c) e.slide.Level (e.weight i g) := by
  have m := measurableSet_support e.edge.measurable
  have v := isVertical_graphsOf e.a e.b m e.edge.compact twist_pos twist_smul twist_eq_one isTrop_twist
  obtain ⟨κ, -, t, k⟩ := exists_nef_graphsOf e.a e.b p m e.edge.compact e.edge.sparse
  obtain ⟨ν, a, b⟩ := (t x y).neg.exists_nef
  obtain ⟨ν', a', b'⟩ := (((Line.Tame.add x y).nsmul 12).add (tame_vert p fun g z => Real.logb ℓ (graphsOf e.a e.b (support e.ψ) twist g z))).neg.exists_nef
  refine ⟨_, add_mem a a', fun μ n R g => ?_⟩
  have N {μ : Line P Δ H} : μ.Nef → Half.Nef ⊥ (μ.ω g) := fun ⟨W, e⟩ => e ▸ W.nef g
  have Z (μ : Line P Δ H) (z) := (μ.ω_pos g z).ne'
  refine (e.exists_charts (ω := μ.ω g) (g := g) ?_ (fun δ => ?_) R).elim fun s ⟨u, w⟩ =>
    ⟨_, fun c => s.equivFin.symm c, fun c => (w _ (Subtype.prop _)).1, fun z r => u z r ▸ eq_of_forall_ge_iff fun C => ?_,
      fun σ i 𝕜 c => (w _ (Subtype.prop _)).2 σ i 𝕜⟩
  · convert (N ((n.add b).add a'.1)).mul (k _ le_rfl g) using 1; ext z : 1
    simp only [sub_eq_add_neg, Line.ω_add, Line.ω_neg, Pi.mul_apply]
    have := Z ν z; have := Z ν' z; have := Z κ z; field_simp
  · convert (N ((n.add b').add a.1)).mul (((nef_diagonalProximity (unitMat δ)).comp (e.a.isFn.prodMk e.b.isFn)).pow 12) using 2 with z
    have r (n : ℕ) (ν : Line P Δ H) : (n • ν).ω g z = ν.ω g z ^ n := by induction n <;> simp [succ_nsmul, pow_succ, *]
    have t : (vert Δ fun g z => Real.logb ℓ (graphsOf e.a e.b (support e.ψ) twist g z)).ω g z = graphsOf e.a e.b (support e.ψ) twist g z := by
      rw [Line.ω, log_vert v, rpow_logb (graphsOf_pos _ _ twist_pos ..)]
    simp only [sub_eq_add_neg, Line.ω_add, Line.ω_neg, r, Map.ω_line, ω_line, t, Pi.mul_apply, Pi.pow_apply, show Lam.polarisation.ω = canon ^ 2 from rfl]
    have := Z ν z; have := Z ν' z; have := canon_ne_zero (e.a.leaf z); have := canon_ne_zero (e.b.leaf z); field_simp
  · simp [maxNorm, s.equivFin.surjective.forall]

end Branch
end SteinbergRankThree.Bundles
