import Gln.GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField
import Gln.GaussianModel.QuaternionForms.ModularCurves.Main

noncomputable section
namespace QuaternionForms.OpsIn.PresentsCover
open GaussianFoundations Integers Set Function Filter Topology MeasureTheory Translations
open GaussianFoundations.Motives (GalQ Qbar IsFrobenius)
open GaussianFoundations.SlidingFunctions (FrobeniusSystemProperties Motive IsFrobAt normOf)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Λ : Lin} [World Λ] [Sheaves Λ] [Places Λ] [Large Λ] {Θ : Integers.Theta Λ} {φ : OpsIn K Λ}
  {F : Motives.Frobenii Θ.primes} (h : φ.PresentsCover Θ.cover α) (T : FrobeniusSystemProperties Θ F)
include h T

theorem gives {ℓ} [Fact ℓ.Prime] {S : SlidingFunctions.System ⊥ ℓ} {ι} (U : Motive S ι) {a : ℕ → ℂ} (small : ∃ᶠ q : ℕ in atTop, q.Prime ∧ ‖a q‖ < q - 1)
    (rel : ∀ᶠ 𝔮 in cofinite, ∀ σ, IsFrobAt 𝔮 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, z ^ 2 - a (normOf 𝔮) * z + normOf 𝔮 = 0) : α.Gives a := by
  obtain ⟨Z, M, k⟩ := T.extensions
  obtain ⟨⟨E, e⟩, th⟩ := k Z M le_rfl
  obtain ⟨w, π, R⟩ := (th E e).one U
  have big : ∀ᶠ p in atTop, ∀ 𝔮 σ, normOf 𝔮 = p → IsFrobAt 𝔮 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, z * (a p - z) = p ∧ ‖z‖ = (p : ℝ) ^ (w / 2 : ℝ) :=
    (Nat.cofinite_eq_atTop ▸ (Finite.image normOf (rel.and (Fourth.basics.good ⊥ ℓ S).2.1)).eventually_cofinite_notMem).mono fun p n 𝔮 σ e f z m => by
      obtain ⟨r, g⟩ := by_contra fun k => n ⟨𝔮, k, e⟩
      exact e ▸ ⟨by linear_combination -r σ f z m, R.weight 𝔮 σ g f z m⟩
  have all (σ : GalQ) : σ ∈ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp
  obtain rfl : w = 1 := by
    obtain ⟨p, ⟨hp, l⟩, big⟩ := (small.and_eventually big).exists
    obtain ⟨𝔮, e, f⟩ := SlidingFunctions.Systems.exists_degree_one hp (Motives.exists_isFrobenius hp).choose_spec (all _)
    obtain ⟨z, m⟩ := (Multiset.card_pos_iff_exists_mem (s := (U.ρ ⟨(Motives.exists_isFrobenius hp).choose, all _⟩).charpoly.roots)).1
      (by simpa [IsAlgClosed.card_roots_eq_natDegree] using U.irreducible.1)
    obtain ⟨x, y⟩ := big 𝔮 _ e f z m
    replace x : ‖z‖ * ‖a p - z‖ = p := by simpa using congrArg norm x
    have one : (1 : ℝ) < p := mod_cast hp.one_lt
    have near := abs_lt.1 (((abs_norm_sub_norm_le z (z - a p)).trans_eq (by simp)).trans_lt l)
    rw [norm_sub_rev] at near
    have lo := (Real.rpow_lt_rpow_left_iff (y := 0) (z := w / 2) one).1 (by rw [← y, Real.rpow_zero]; nlinarith [norm_nonneg (a p - z)])
    have hi := (Real.rpow_lt_rpow_left_iff (y := w / 2) (z := 1) one).1 (by rw [← y, Real.rpow_one]; nlinarith [norm_nonneg (a p - z)])
    exact le_antisymm (Int.le_of_lt_add_one (by rify; linarith)) (show 0 < w by rify; linarith)
  let c : Z →ₜ* E.above ⊥ := ⟨Z.phase.codRestrict _ fun z => ⟨Z.pos_phase z, all _⟩, Z.continuous_phase.subtype_mk _⟩
  obtain ⟨X, ψ, k⟩ := h.exists_extension E.toCover
  refine ⟨Z, X, _, π.comp c, U.irreducible.1, fun t => (congrArg π (Subtype.ext (show Z.phase _ = 1 by simp [Z.phase_apply, ← Z.real_add]))).trans (map_one π),
    k.frobenius (π.comp c) (open scoped Matrix.Norms.Operator in
      Galois.noSmallSubgroups_of_injective (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective) (fun p g x => ?_) ?_⟩
  · rw [Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]; exact id
  filter_upwards [(T.ideals E ⊥).place, (T.ideals E ⊥).roots R, Nat.Primes.coe_nat_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ big)] with p place roots big
  filter_upwards [place, roots, E.period p] with v ⟨𝔮, g, s⟩ roots per
  obtain ⟨n, least, norm, eq, σ, f, -⟩ := id s
  obtain rfl : n = 1 := le_antisymm (least.2 ⟨one_pos, all _⟩) least.1.1
  rw [pow_one] at norm eq
  obtain rfl : g = c (E.θ (p, v)) := Subtype.ext eq
  refine ⟨_, per, E.pos_θ _, ?_⟩
  rw [show (π.comp c _).1.charpoly.roots = _ from roots 𝔮 _ σ s f, Multiset.forall_mem_map_iff, norm]
  intro z m
  have e := (big 𝔮 σ norm f z m).1
  have sq : (√p : ℂ) ^ 2 = p := mod_cast Real.sq_sqrt p.1.cast_nonneg
  have : (p : ℂ) ≠ 0 := mod_cast p.2.ne_zero
  rw [Int.cast_one, ← Real.sqrt_eq_rpow]
  generalize (√p : ℂ) = r at sq; generalize (p : ℂ) = q at e sq this; clear * - e sq this; grind

theorem hypothesis : α.Hypothesis := by
  refine ⟨?_, fun W n => ?_⟩
  · obtain ⟨Z, M, k⟩ := T.extensions
    obtain ⟨⟨E, -⟩, -⟩ := k Z M le_rfl
    obtain ⟨N, r⟩ := Motives.GaloisCurveConstruction.exists_quotient E.toCover (Z' := .prod GalQ)
      ⟨ContinuousMonoidHom.prod (B := Multiplicative ℝ) ⟨Z.posHom, Z.continuous_pos⟩ E.galois, fun z => let ⟨g, e⟩ := E.surjective z.2
        ⟨Z.real (z.1.toAdd - Z.pos g) * g, Prod.ext (show Z.pos (_ * g) = z.1.toAdd by simp) (show E.galois (_ * g) = _ by simpa)⟩, fun _ => rfl⟩
    obtain ⟨X, ψ, k⟩ := h.exists_extension N
    refine ⟨X, fun U _ o => ?_⟩
    have : DiscreteTopology (GalQ ⧸ U) := QuotientGroup.discreteTopology o
    refine k.frobenius (M := GalQ ⧸ U) (.comp ⟨QuotientGroup.mk' U, QuotientGroup.continuous_mk⟩ (Flow.snd GalQ)) ⟨{1}, (isOpen_discrete _).mem_nhds rfl, fun _ l => le_bot_iff.1 l⟩
      (fun p => QuotientGroup.forall_mk.2 fun g x ⟨σ, f, e⟩ => ⟨_, f.conj g, by simp [e]⟩) ?_
    filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ SlidingFunctions.Systems.inertia_le_of_isOpen o)] with p le
    filter_upwards [E.period p, E.isFrobenius p] with v per ⟨σ, f, m⟩
    exact ⟨_, r.period per, E.pos_θ _, σ, f, QuotientGroup.eq.2 (le p.2 m)⟩
  obtain ⟨S, t⟩ := Motives.exists_isTate 2 W n
  have same : ∀ᶠ p : ℕ in atTop, p.Prime → ¬↑p ∣ W.Δ ∧ frobTrace W p = Motives.frobeniusTrace W p := (eventually_gt_atTop W.Δ.natAbs).mono fun p l hp =>
    have := Fact.mk hp
    have d := Int.natCast_dvd.not.2 (Nat.not_dvd_of_pos_of_lt (by simpa) l); ⟨d, (Motives.Series.trace_eq W d).symm⟩
  have hasse : ∀ᶠ p : ℕ in atTop, p.Prime → |frobTrace W p| < p - 1 := by
    filter_upwards [same, eventually_gt_atTop 6] with p a b hp
    rw [(a hp).2]
    exact abs_lt_of_sq_lt_sq ((Motives.hasse hp (by omega) (a hp).1).trans_lt (by nlinarith)) (by omega)
  obtain ⟨_, _, U, rel⟩ := Modular.exists_motive (ρ := S.ρ.1) S.ρ.2 one_ne_zero (a := (frobTrace W ·)) (C := 2) <| (S.pure.and (hasse.and same)).mono fun p ⟨k, l, e⟩ hp =>
    ⟨fun _ => (k hp).unramified, frobTrace W p, by simp [← Matrix.diagonal_intCast]; nlinarith [l hp], by simp [Matrix.map_intCast, Matrix.diagonal_intCast], fun g f => by
      have := (S.ρ g).aeval_self_charpoly
      rw [(k hp).charpoly f, t.χ] at this
      simp [Matrix.map_intCast, Matrix.diagonal_intCast] at this ⊢
      exact sub_eq_zero.1 (.trans (by rw [sq, add_comm, add_sub_right_comm, (e hp).2]) this)⟩
  exact h.gives T U (((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually hasse).mono fun p ⟨hp, l⟩ =>
    ⟨hp, by simpa using (Int.cast_lt (R := ℝ)).2 (l hp)⟩) rel

theorem hasSpin (p : Nat.Primes) : α.HasSpin p := by
  have := h.integral
  obtain ⟨a, N, w, d, n, small, _, _, _, _, U, rel⟩ := Modular.hasSteinberg p.2
  exact (h.gives T U small rel).hasSpin w (by simp) fun | _, rfl => ⟨d, n⟩

end QuaternionForms.OpsIn.PresentsCover
