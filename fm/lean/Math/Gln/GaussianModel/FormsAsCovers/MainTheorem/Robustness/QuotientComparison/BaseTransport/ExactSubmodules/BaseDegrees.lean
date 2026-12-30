import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BaseFunctionValues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Powers Finset
open Grand.Limit (Divisors)
open scoped Grand.Volume
local notation "Cvx" => Grand.Limit.IsConvex
variable {P P₀ : Type} [Divisors P] [FormsAsCovers.Graph.Meets 1 P₀] {d : ℕ} {X : Model P d} {L : Lin} [World L] [Arith L] {W : Counted P₀} {A : W.Atlas}
  {pull : (P₀ → ℝ) → P → ℝ} {𝔽 : CoverField L} {𝓣 : 𝔽.Two} (holds : W.Holds 𝓣) (f : A.model.Lower X pull) {E : Submodule ℚ W.E}

theorem eventually_isBase (stock : ∀ ψ ∈ E, AbsorbsExponent A holds ψ) {val : P → Val W.E} (eq : ∀ ψ p, pull (W.val · ψ) p = val p ψ) : ∀ᶠ H in Fibres.polars P, ∀ {Z : Deg H}, Cvx Z.1 →
    (∃ C > (0 : ℝ), Z.1 ∈ Set.Icc 0 (C • H.1)) → (∀ ψ, ∃ C, ∀ p, val p ψ ≤ C * Z.1 p) →
    (∀ θ > 0, ∃ s : Finset E, ∀ p, (∀ ψ ∈ s, val p ψ.1 ≤ Z.1 p) ∧ ∃ ψ ∈ s, Z.1 p ≤ val p ψ.1 + θ * H.1 p) →
      Robustness.Along.IsBase (Y := X.self) Z f (bareHom holds f).toRingHom.range (within A E) := by
  have sup {α : Type} {n} (s : Finset α) (ne) (φ : α → A.model.E n) (p) : pull (fun q => s.sup' ne (A.model.val n q <| φ ·)) p = s.sup' ne (fun j => val p (φ j).1) := by
    obtain ⟨q, e⟩ | e := f.isPull.apply p <;> simp only [← eq, e, sup'_const]; rfl
  have few (n : ℕ) : Countable (A.model.E n) := inferInstanceAs (Countable (A.piece n).V)
  filter_upwards [eventually_countable_forall.2 fun x : Σ n r, Fin (r + 1) → A.model.E n => Fibres.polars_mem (Tests.Space.mem_div (Y := convex _)
    (f.isPull.convex (sup'_induction univ_nonempty (fun j q => A.model.val x.1 q (x.2.2 j)) (p := Cvx) (fun _ a _ => Divisors.sup_mem a) fun _ _ =>
      Divisors.unit_mem (A.model.unit _ _))))] with H deg Z cZ ⟨C, C0, pos, le⟩ dom inner
  refine ⟨hasMatrices_bare holds f stock, cZ, ⟨C, C0, pos, le⟩, ?_, fun x x0 θ θ0 => ?_⟩
  · obtain ⟨s, ne, e⟩ := (A.model.chart 0).polytope
    choose D low using dom
    refine ⟨max 1 (s.sup' ne (D ·.1)), by positivity, fun p => ?_⟩
    rw [Model.first, e]
    exact (sup s ne id p).trans_le (sup'_le _ _ fun φ m => (low _ p).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (s.le_sup' (D ·.1) m)) (pos p)))
  obtain ⟨⟨δ, δ0, small⟩, η, η0, tiny⟩ := And.intro (exists_pos_mul_lt (half_pos θ0) x) (exists_pos_mul_lt (half_pos θ0) C)
  obtain ⟨r, r0, lo, hi⟩ : ∃ r : ℚ, (0 : ℝ) ≤ r ∧ x - η ≤ r ∧ r ≤ x := let ⟨r, a, b⟩ := exists_rat_btwn (sub_lt_self x η0); ⟨max r 0, by push_cast; grind⟩
  obtain ⟨s, near⟩ := inner δ δ0
  obtain ⟨n, mem⟩ := (eventually_all.2 fun ψ : s => (stock _ ψ.1.2).1).exists
  let φ : Fin (#s + 1) → A.model.E n := Fin.cons 0 fun j => r • ⟨_, mem (s.equivFin.symm j)⟩
  have value (p j) : val p (φ (.succ j)).1 = r * val p (s.equivFin.symm j).1.1 := map_rat_smul (val p) r _
  refine ⟨n, _, φ, fun q => univ.sup' univ_nonempty (A.model.val n q <| φ ·), ⟨Fin.cases (zero_mem _) fun j => E.smul_mem r (s.equivFin.symm j).1.2, fun q =>
    ⟨(exists_mem_eq_sup' ..).imp fun _ e => e.2.symm, Set.forall_mem_range.2 fun j => le_sup' (A.model.val n q <| φ ·) (mem_univ j)⟩,
    fun q => (map_zero (A.model.val n q)).ge.trans (le_sup' (A.model.val n q <| φ ·) (mem_univ 0))⟩, by convert deg ⟨n, _, φ⟩; exact (Finset.sup'_apply univ_nonempty (fun j q => A.model.val n q (φ j)) _).symm, ?_, ?_⟩ <;>
    intro p <;> simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sup]
  · exact sub_nonneg.2 (sup'_le _ _ fun j _ => j.cases ((map_zero (val p)).trans_le (mul_nonneg x0 (pos p))) fun j => (value p j).trans_le
      ((mul_le_mul_of_nonneg_left ((near p).1 _ (s.equivFin.symm j).2) r0).trans (mul_le_mul_of_nonneg_right hi (pos p))))
  obtain ⟨ψ, m, l⟩ := (near p).2
  have top := le_sup' (fun j => val p (φ j).1) (mem_univ (s.equivFin ⟨ψ, m⟩).succ)
  rw [value, Equiv.symm_apply_apply] at top
  replace le : Z.1 p ≤ C * H.1 p := le p
  have H0 := nonneg_of_mul_nonneg_right ((pos p).trans le) C0
  linarith only [top, mul_le_mul_of_nonneg_left l r0, mul_le_mul_of_nonneg_right lo (pos p), mul_le_mul_of_nonneg_left le η0.le, mul_le_mul_of_nonneg_right hi (mul_nonneg δ0.le H0),
    mul_le_mul_of_nonneg_right (add_le_add small.le tiny.le) H0]

end FormsAsCovers.Summit.Prime.Term
