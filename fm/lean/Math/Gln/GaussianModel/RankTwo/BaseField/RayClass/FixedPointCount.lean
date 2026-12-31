import Gln.GaussianModel.RankTwo.BaseField.RayClass.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Chebotarev

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MulAction MeasureTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Maass.Legs hiding Splits
variable {Z : Flow} {S : Subgroup Z} {X X' : Type}

theorem real_mem (o : IsOpen (S : Set Z)) (t) : Z.real t ∈ S :=
  ((IsClopen.preimage ⟨S.isClosed_of_isOpen o, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩).ge (Set.mem_univ t)

theorem finiteIndex (o : IsOpen (S : Set Z)) : S.FiniteIndex := by
  have := QuotientGroup.discreteTopology o
  refine S.finiteIndex_iff_finite_quotient.2 <| Set.finite_univ_iff.1 <| (Z.isCompact_ker.image QuotientGroup.continuous_mk).finite_of_discrete.subset ?_
  rintro ⟨z⟩ -
  exact ⟨z * Z.real (-Z.pos z), by simp, QuotientGroup.mk_mul_of_mem _ (real_mem o _)⟩

theorem isOpen_ker (o : IsOpen (S : Set Z)) : IsOpen ((toPermHom Z (Z ⧸ S)).ker : Set Z) :=
  have := finiteIndex o
  S.normalCore_eq_ker ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ (S.normalCore_isClosed (S.isClosed_of_isOpen o))

theorem pos_of_isConj {u w : Z} (h : IsConj u w) : Z.pos w = Z.pos u := by obtain ⟨g, rfl⟩ := isConj_iff.1 h; simp

theorem smul_coset {u g : Z} : u • (g : Z ⧸ S) = g ↔ g⁻¹ * u * g ∈ S := by rw [eq_comm, mul_assoc]; exact QuotientGroup.eq

def fixed (σ : Equiv.Perm X) : ℕ := Nat.card {x // σ x = x}

@[simp] theorem fixed_one : fixed (1 : Equiv.Perm X) = Nat.card X := by simp [fixed]
theorem fixed_conj (g σ : Equiv.Perm X) : fixed (g * σ * g⁻¹) = fixed σ := (Nat.card_congr (g.subtypeEquiv (by simp))).symm

theorem fixed_isConj {G : Type} [Group G] (α : G →* Equiv.Perm X) {u w} (h : IsConj u w) : fixed (α w) = fixed (α u) := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h; simp [fixed_conj]

theorem fixed_eq {G : Type} [Group G] [Finite X] [Nonempty X] [Finite X'] (α : G →* Equiv.Perm X) (β : G →* Equiv.Perm X')
    (trans : ∀ x y, ∃ g, β g x = y) (le : ∀ g, fixed (α g) ≤ fixed (β g)) (g) : fixed (α g) = fixed (β g) := by
  classical
  let Γ := (α.prod β).range
  let := Fintype.ofFinite Γ
  have sum (Y : Type) [Finite Y] [MulAction Γ Y] : ∑ γ : Γ, Nat.card (MulAction.fixedBy Y γ) = Nat.card (orbitRel.Quotient Γ Y) * Nat.card Γ := by
    have := Fintype.ofFinite Y
    simpa only [Fintype.card_eq_nat_card] using sum_card_fixedBy_eq_card_orbits_mul_card_group Γ Y
  let : MulAction Γ X := .compHom _ ((MonoidHom.fst ..).comp Γ.subtype)
  let : MulAction Γ X' := .compHom _ ((MonoidHom.snd ..).comp Γ.subtype)
  have := (pretransitive_iff_subsingleton_quotient Γ X').1 ⟨fun x y => (trans x y).elim fun g h => ⟨⟨_, g, rfl⟩, h⟩⟩
  have : Nonempty (orbitRel.Quotient Γ X) := .map Quotient.mk'' ‹_›
  refine (le g).eq_of_not_lt fun l => (Finset.sum_lt_sum (s := .univ) (f := fun γ : Γ => fixed γ.1.1) (g := fun γ => fixed γ.1.2)
    (by rintro ⟨_, g, rfl⟩ -; exact le g) ⟨⟨_, g, rfl⟩, by simp, l⟩).not_ge ?_
  exact (sum X').trans_le ((sum X).ge.trans' (Nat.mul_le_mul_right _ ((Finite.card_le_one_iff_subsingleton.2 ‹_›).trans Nat.card_pos)))

variable {L : Lin} [World L] [Sheaves L] [Places L] {F : Type} [Field F] [NumberField F] {div : Place F → L.Div} {D : PrimeDivisors L Nat.Primes}

theorem most_selects (f : Factors D div) {Q : PrimePlace L → Prop} (h : ∀ᶠ x in most D, Q x) :
    ∀ᶠ x in most D, ∀ 𝔭 ∈ primesAbove F x.1, ∃ v, Selects D div x.1 v 𝔭 ∧ Q (x.1, v) := most_iff.1 fun ℓ => by
  refine tendsto_nhds_bot_mono (by simpa using ENNReal.Tendsto.const_mul (a := .ofReal (Module.finrank ℚ F)) (most_iff.2 h ℓ) (.inr (by simp))) ?_
  filter_upwards [eventually_primesIn f.placesOver_selects ℓ] with P k
  simp only [window_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun p m => ?_
  rw [mul_left_comm]; gcongr
  by_cases! n : ∀ 𝔭 ∈ primesAbove F p, ∃ v, Selects D div p v 𝔭 ∧ Q (p, v)
  · exact le_trans (measure_mono (t := ∅) fun _ h => h n) (by simp)
  obtain ⟨𝔭, a, n⟩ := n
  refine prob_le_one.trans (le_trans ?_ (mul_le_mul' le_rfl ((k p m 𝔭 a).ge.trans (measure_mono n))))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), mul_div_cancel₀ _ (mod_cast Module.finrank_pos.ne'), ENNReal.one_le_ofReal]
  exact (logb_pnorm_mem a).1

theorem eventually_degOne {Q : DegOne F → Prop} : (∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : DegOne F, pnorm 𝔭.1 = p → Q 𝔭) ↔ ∀ᶠ 𝔭 in cofinite, Q 𝔭 := by
  simp only [eventually_cofinite, not_forall]
  exact ⟨fun h => ((h.biUnion fun p _ => (primesAbove F p).finite_toSet).preimage Subtype.val_injective.injOn).subset fun 𝔭 n =>
    Set.mem_biUnion (x := (⟨_, 𝔭.2⟩ : Nat.Primes)) ⟨𝔭, rfl, n⟩ (mem_primesAbove_of_eq rfl),
    fun h => (h.image fun 𝔭 => (⟨_, 𝔭.2⟩ : Nat.Primes)).subset fun p ⟨𝔭, e, n⟩ => ⟨𝔭, n, Subtype.ext e⟩⟩

theorem pnorm_eq {𝔭 : DegOne F} {p} (m : 𝔭.1 ∈ primesAbove F p) : pnorm 𝔭.1 = p := by
  obtain ⟨f, -, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 m)
  exact (Nat.prime_dvd_prime_iff_eq 𝔭.2 p.2).1 (𝔭.2.dvd_of_dvd_pow e.dvd)

theorem withDensity_eq (f : Factors D div) : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭, pnorm 𝔭 = p → ∀ s,
    volume.withDensity (fun v => .ofReal (order ((Module.finrank ℚ F : ℝ) • div 𝔭) v)) s =
      Module.finrank ℚ F * placesOver D p (s ∩ {v | Selects D div p v 𝔭}) := f.ae_selects_iff.mono fun p h 𝔭 e s => by
  rw [← Measure.restrict_apply' measurableSet_selects, ← smul_eq_mul, ← Measure.smul_apply, placesOver, restrict_withDensity measurableSet_selects,
    ← withDensity_indicator measurableSet_selects, ← withDensity_smul' _ _ (by simp)]
  refine congrFun (congrArg _ (withDensity_congr_ae ?_)) s
  filter_upwards [h, order_smul (f.nonneg 𝔭) (Module.finrank ℚ F).cast_nonneg] with v h k
  by_cases s : Selects D div p v 𝔭
  · simp [k, s, s.order_eq, e, Real.logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt), ENNReal.ofReal_mul]
  simp [k, s, (not_lt.1 (mt (h.1 𝔭 (mem_primesAbove_of_eq e)) s)).antisymm (order_nonneg ..)]

variable [HasCopies L] {Θ : Integers.Theta L} (N : Cover Θ Z)

theorem period_unique (lie : Z.Lie) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ w ∈ N.act.periods x.2, Z.pos u = Z.pos w → u = w := by
  obtain ⟨V, v, h⟩ := lie
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 v
  filter_upwards [Square.small_inertia N p] with x k u a w b e
  let G := Square.periodGroup N x.2
  exact div_eq_one.1 ((h (G ⊓ Z.ker) fun g m => s (k g m.1 1 G.one_mem (by simpa using m.2))).le ⟨G.div_mem a b, by simp [e]⟩)

theorem fixed_eq_of_most [Finite X] [Nonempty X] [Finite X'] (α : Z →* Equiv.Perm X) (β : Z →* Equiv.Perm X') (a : IsOpen (α.ker : Set Z))
    (b : IsOpen (β.ker : Set Z)) (trans : ∀ x y, ∃ g, β g x = y)
    (h : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → fixed (α u) ≤ fixed (β u)) (z) : fixed (α z) = fixed (β z) := by
  have ker : IsOpen ((α.ker ⊓ β.ker : Subgroup Z) : Set Z) := a.inter b
  refine fixed_eq α β trans (fun z => ?_) z
  obtain ⟨r, p, ball⟩ := Metric.isOpen_iff.1 ker 1 (one_mem _)
  obtain ⟨Y, f, M, lie, δ, d, back, near⟩ := Square.exists_lie_near N p
  obtain ⟨t, y, w, ⟨u, le, l⟩, c, l'⟩ := (M.dense_periods lie (Q := fun y => ∃ u, fixed (α u) ≤ fixed (β u) ∧ dist (f u) y < δ) (by
    filter_upwards [h, most_le_likely near, most_le_likely N.exists_period] with x h near ⟨u, m, e⟩ y k e'
    exact ⟨u, h u m e, near u m y k (e.trans e'.symm)⟩) (f z) d).exists
  obtain ⟨_, c, l⟩ := back z (u * Z.real (-t)) w c ((dist_triangle _ (y * Y.real (-t)) _).trans (by simp; linarith))
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  have m := @ball (u * Z.real (-t) / (g * z * g⁻¹)) (by rwa [Metric.mem_ball, ← dist_mul_right _ _ (g * z * g⁻¹), div_mul_cancel, one_mul])
  have e {X : Type} (γ : Z →* Equiv.Perm X) (a : γ (Z.real (-t)) = 1) (b : γ (u * Z.real (-t) / (g * z * g⁻¹)) = 1) : fixed (γ z) = fixed (γ u) := by
    simp only [map_div, map_mul, map_inv, a, mul_one, div_eq_one] at b; rw [b, fixed_conj]
  rwa [e α (real_mem ker _).1 m.1, e β (real_mem ker _).2 m.2]

end RayClassTheory
