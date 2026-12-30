import Gln.GaussianModel.MaassForms.RichFields.RichSubfields
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.RankTwo.Square.Kernels.Jets
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Square Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {P : SubField L} {I : Type} {l : Filter I} {σ : I → Posn} {η : ℝ}
  {A : I → Posn → L.Sub Unit} {Y : I → L.Sub Unit} {T : Set Site}

variable (P) in
structure Spans (F : Q.Factor) (η H : ℝ) (σ : Posn) (U Y : L.Sub Unit) : Prop where
  mem : P U
  bdl : Bdl U
  low : ht U ≤ H
  fills {ψ} : Square.Profile ψ → 0 < mass ψ → H * mass ψ ≤ F.width → rk Y - η ≤ F.jets ψ U ⊥
  follows : F.jets (strip σ H⁻¹ H⁻¹) U Y ≤ η

theorem eventually_rk [Q.Crossings] [Q.Rationals] {σ : I → ℝ} (k : Θ.field ≤ P) (r : Q.Rational P l σ A) (p : 0 < η) :
    ∀ᶠ i in l, ∀ s : Posn, σ i ≤ s.1 → ∀ t : Posn, σ i ≤ t.1 → rk (A i s) ≤ rk (A i t) + η := by
  have laws := Rationals.out (Q := Q) k r.tendsto
  filter_upwards [laws.generic r (laws.map (0 : Mat Unit Unit) r) _ (half_pos p)] with i h s a t b
  have a := h s a; have b := h t b
  simp [abs_le] at a b; linarith

theorem exists_spans [Q.Crossings] [Q.Functions] [Q.Interpolation] [Q.Rationals] (k : Θ.field ≤ P) (r : Q.Rational P l (fun i => (σ i).1) A)
    (near : Tendsto (fun i => dist (A i (σ i)) (Y i)) l (𝓝 0)) (c : T.Countable) (o : ∀ i, On T (Y i)) (p : 0 < η) :
    ∀ᶠ i in l, ∃ S₀ : Set Site, S₀.Countable ∧ ∀ (F : Q.Factor) (S : Set Site), S.Countable → Disjoint (S₀ ∪ S) F.sites → exp (η * (σ i).1) ≤ F.width →
      ∃ U, On (T ∪ Sᶜ) U ∧ Spans P F η (exp (η * (σ i).1)) (σ i) U (Y i) := by
  obtain ⟨C, interpolate⟩ := Interpolation.out (Q := Q)
  obtain ⟨ε, e, e₁, e₂, e₃⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 3 by simp)).and ((eventually_le_nhds (show 0 < η / 5 by positivity)).and
    (eventually_le_nhds (show 0 < η / boxDim by positivity)))).exists_gt
  filter_upwards [r.near ε e, near.eventually_le_const e, r.tendsto.eventually_ge_atTop 0,
    eventually_rk k r e, (tendsto_exp_atTop.comp (r.tendsto.const_mul_atTop e)).eventually_ge_atTop 2,
    ((tendsto_exp_atTop.comp (r.tendsto.const_mul_atTop e)).const_mul_atTop (pow_pos e C)).eventually_ge_atTop 1] with i ⟨B, b, close⟩ near pos generic two big
  obtain ⟨S₀, c₀, o₀⟩ := b.isFn.sites
  refine ⟨S₀ ∪ T, c₀.union c, fun F S cS d wide => ?_⟩
  have off t : On F.sitesᶜ (B t) := by sites [o₀ t]
  have y : On F.sitesᶜ (Y i) := by sites [o i]
  have room : exp (ε * (σ i).1) ≤ ε ^ C * exp (η * (σ i).1) := by
    refine (le_mul_of_one_le_left (exp_pos _).le big).trans ?_
    rw [Function.comp, mul_assoc, ← exp_add, ← add_mul]; gcongr; linarith
  obtain ⟨U, m, u, low, -, uniform, follows⟩ := interpolate Unit P B _ _ ε F k b.isFn b.costs (exp_pos _) e (by simp; linarith) (by grw [room, wide]) off
  obtain ⟨g, T', fixes, -, -, fresh, on⟩ := exists_perm_fresh (c.union F.countable) cS U
  have same φ {Z : L.Sub Unit} (z : On T Z) : F.jets φ (perm g U) Z = F.jets φ U Z := by
    rw [← F.jets_perm (fun s h => fixes s (.inr h)) U, On.fixed z fun s h => fixes s (.inl h)]
  refine ⟨perm g U, by sites, P.perm_mem g m, Invariant.bdl_perm g u, ?_, fun {ψ} q n w => ?_, ?_⟩
  · exact (Invariant.ht_perm g u).trans_le (le_of_mul_le_mul_left (low.trans room) (by positivity))
  · have rank : rk (Y i) - 4 * ε ≤ grk B := ge_of_tendsto ((Functions.tendsto_rk b.isFn).mono_left Posn.atTop_le_cocompact) <|
      (Posn.eventually_ge_atTop (σ i).1).mono fun t h => by
        have x := (abs_rk_sub_le ..).trans (close t h); have y := (abs_rk_sub_le ..).trans near
        rw [abs_le] at x y; linarith [generic _ le_rfl t h]
    have := (abs_le.1 (uniform 0 ψ .zero q (by grw [← w, ← mul_assoc, ← room, ← b.one_le]; simp))).1
    rw [same _ (On _).bot, Factor.jets, le_div_iff₀ n]
    simp at this ⊢; nlinarith
  · have thin : (exp (η * (σ i).1))⁻¹ ∈ Set.Ioc 0 (exp (ε * (σ i).1))⁻¹ := ⟨by positivity, by gcongr; linarith⟩
    have short : (exp (η * (σ i).1))⁻¹ ≤ volOf (exp (ε * (σ i).1))⁻¹ := by
      grw [← pow_le_volOf (by positivity) (inv_le_one_of_one_le₀ b.one_le), inv_pow, ← exp_nat_mul, ← mul_assoc]
      gcongr; exact (le_div_iff₀' (by positivity)).1 e₃
    grw [same _ (o i), F.jets_le_add_excess (profile_strip thin.1.le) U (off (σ i)) y, excess_le_dist₂, dist_triangle_left _ _ (A i (σ i)), near, close _ le_rfl,
      Rationals.jets_le b off u follows (by gcongr; nlinarith) ⟨thin.1, short⟩ thin two]
    linarith

end RankTwoForms.Arithmetic.Stepanov
