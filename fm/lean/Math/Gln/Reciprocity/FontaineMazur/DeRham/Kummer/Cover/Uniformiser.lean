import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.RingOfCovers
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.OrbitPolynomial
import Gln.PadicHodgeTheory.PeriodRings.ResidueWittField

noncomputable section

open Polynomial PeriodRingTheory Filter Topology

namespace FontaineMazurTheory.DeRham.Kummer

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝐈" => inertia ℤ_[ℓ] ℚ_[ℓ]
local notation "𝐖" => invariants (PadicAlgClosureIntegers₄ ℓ) (inertia ℤ_[ℓ] ℚ_[ℓ])
local notation "𝐂" => CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]

instance isLocalRing_padicAlgClIntegers : IsLocalRing (PadicAlgClosureIntegers₄ ℓ) := isLocalRing_algClosureIntegers

instance isIntegrallyClosed_padicAlgClIntegers : IsIntegrallyClosed (PadicAlgClosureIntegers₄ ℓ) :=
  .of_isIntegrallyClosedIn _ (AlgebraicClosure ℚ_[ℓ])

theorem natCast_padicAlgClIntegers_ne_zero : (ℓ : PadicAlgClosureIntegers₄ ℓ) ≠ 0 := fun h =>
  Nat.cast_ne_zero (R := AlgebraicClosure ℚ_[ℓ]).2 (Fact.out : ℓ.Prime).ne_zero (congrArg Subtype.val h)

theorem not_isUnit_natCast_padicAlgClIntegers : ¬IsUnit (ℓ : PadicAlgClosureIntegers₄ ℓ) := Fact.out

theorem exists_dvd_pow_padicAlgClIntegers {a d : PadicAlgClosureIntegers₄ ℓ} (ha : ¬IsUnit a) (hd : d ≠ 0) : ∃ n, d ∣ a ^ n := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ‖toC ℤ_[ℓ] ℚ_[ℓ] d‖) (by simpa using hd)
    (not_isUnit_algClosureIntegers.1 ha)
  exact ⟨n, algClosureIntegers_dvd (by simpa using hn.le)⟩

theorem eq_zero_of_pow_dvd_padicAlgClIntegers {a d : PadicAlgClosureIntegers₄ ℓ} (ha : ¬IsUnit a) (h : ∀ n, a ^ n ∣ d) : d = 0 := by
  by_contra ne
  obtain ⟨n, hn⟩ := exists_dvd_pow_padicAlgClIntegers ha ne
  exact ha (isUnit_of_dvd_one ((mul_dvd_mul_iff_left ne).1
    (by simpa using (mul_dvd_mul_right hn a).trans (pow_succ a n ▸ h (n + 1)))))

theorem finite_conjugates (a : PadicAlgCl ℓ) : (Set.range fun g : GalK ℚ_[ℓ] => g a).Finite :=
  (rootSet_finite (minpoly ℚ_[ℓ] a) _).subset <| Set.range_subset_iff.2 fun g =>
    mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), by simp [aeval_algHom_apply]⟩

theorem finite_orbit_padicAlgClosureIntegers (a : PadicAlgClosureIntegers₄ ℓ) : (Set.range fun g : GalK ℚ_[ℓ] => g • a).Finite :=
  ((finite_conjugates a.1).preimage Subtype.val_injective.injOn).subset <|
    Set.range_subset_iff.2 fun g => ⟨g, rfl⟩

theorem isOpen_stabilizer_padicAlgClIntegers (a : PadicAlgClosureIntegers₄ ℓ) :
    IsOpen (MulAction.stabilizer (GalK ℚ_[ℓ]) a : Set (GalK ℚ_[ℓ])) := by
  convert stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) a.1 using 1
  exact Set.ext fun _ => Subtype.ext_iff

theorem smul_toCompletion_of_fixed {g : GalK ℚ_[ℓ]} {a : PadicAlgClosureIntegers₄ ℓ} (h : g • a = a) :
    g • toC ℤ_[ℓ] ℚ_[ℓ] a = toC ℤ_[ℓ] ℚ_[ℓ] a :=
  (smul_toCompletion ..).trans (congrArg (fun a : PadicAlgClosureIntegers₄ ℓ => toC ℤ_[ℓ] ℚ_[ℓ] a) h)

theorem exists_unramified_near (a : PadicAlgClosureIntegers₄ ℓ) : ∃ w ∈ 𝐖, ¬IsUnit (a - w) := by
  have ha := norm_toCompletion_le_one_iff (O := ℤ_[ℓ]).2 a.2
  obtain ⟨y, hy, near⟩ := exists_kap_near' (p := ℓ) _ ha
  obtain ⟨c, hc, ax⟩ := ax ℓ ℤ_[ℓ] ℚ_[ℓ]
  obtain ⟨w, hw, le⟩ := ax 𝐈 (sharp ℓ (PadicAlgClosureIntegers₄ ℓ) 𝐂 y) (1 / 2 / c) (by positivity) fun g hg => by
    rw [← sharp_smul, mem_kap.1 hy g hg, sub_self, norm_zero]; positivity
  have lt := norm_sub_lt_trans near (le.trans_lt (by field_simp; norm_num))
  refine ⟨⟨w, norm_toCompletion_le_one_iff.1 ?_⟩, fun g hg => Subtype.ext (hw ⟨g, hg⟩), not_isUnit_algClosureIntegers.2 (by simpa using lt)⟩
  simpa using (norm_sub_le_max _ _).trans (max_le ha lt.le)

theorem dvd_of_unramified {a : PadicAlgClosureIntegers₄ ℓ} (mem : a ∈ 𝐖) (ha : ¬IsUnit a) : (ℓ : PadicAlgClosureIntegers₄ ℓ) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ne
  · simp
  obtain ⟨z, hz, e⟩ := exists_norm_eq_fixed (p := ℓ) (U := ⊤) isOpen_univ (c := toC ℤ_[ℓ] ℚ_[ℓ] a)
    (by simpa using ne) fun g hg => smul_toCompletion_of_fixed (mem g hg.2)
  obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[ℓ]) z).2 fun g => hz g trivial
  rw [not_isUnit_algClosureIntegers, ← e] at ha
  obtain ⟨z, rfl⟩ := (discreteAbsoluteValue_le_one_iff ℤ_[ℓ] ℚ_[ℓ]).1 ((norm_toCompletion_algebraMap ..).symm.trans_le ha.le)
  have nonunit : ¬IsUnit z := fun h =>
    not_isUnit_algClosureIntegers (x := algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ) z).2 ha (h.map _)
  refine dvd_trans ?_ (algClosureIntegers_dvd (y := algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ) z) e.ge)
  simpa using _root_.map_dvd (algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ))
    ((PadicInt.norm_lt_one_iff_dvd z).1 (PadicInt.not_isUnit_iff.1 nonunit))

theorem unramified_le (U : Subgroup (GalK ℚ_[ℓ])) : 𝐖 ≤ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈) :=
  fun _ h g hg => h g hg.2

structure IsUniformiser (U : Subgroup (GalK ℚ_[ℓ])) (π : PadicAlgClosureIntegers₄ ℓ) : Prop where
  mem : π ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈)
  not_isUnit : ¬IsUnit π
  dvd : ∀ a ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈), ¬IsUnit a → ∃ b ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈), a = π * b

variable {U : Subgroup (GalK ℚ_[ℓ])} {π : PadicAlgClosureIntegers₄ ℓ}

theorem mem_invariants_of_mul {a b : PadicAlgClosureIntegers₄ ℓ} (ne : a ≠ 0) (ha : a ∈ invariants (PadicAlgClosureIntegers₄ ℓ) U)
    (h : a * b ∈ invariants (PadicAlgClosureIntegers₄ ℓ) U) : b ∈ invariants (PadicAlgClosureIntegers₄ ℓ) U := fun g hg =>
  mul_left_cancel₀ ne (by rw [← h g hg, smul_mul', ha g hg])

theorem exists_isUniformiser (hU : IsOpen (U : Set (GalK ℚ_[ℓ]))) : ∃ π, IsUniformiser U π := by
  obtain ⟨π, fixed, ne, lt, h⟩ := exists_unif (p := ℓ) (O := ℤ_[ℓ]) U hU
  lift π to PadicAlgClosureIntegers₄ ℓ using norm_toCompletion_le_one_iff.1 lt.le
  have mem : π ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈) := fun g hg => Subtype.ext (fixed g hg.1)
  refine ⟨π, mem, not_isUnit_algClosureIntegers.2 lt, fun a ha nonunit => ?_⟩
  obtain ⟨b, rfl⟩ : π ∣ a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨n, hn⟩ := h (toC ℤ_[ℓ] ℚ_[ℓ] a) (by simpa using ha0) fun g hg => smul_toCompletion_of_fixed (ha g hg)
    have pos : 0 < ‖toC ℤ_[ℓ] ℚ_[ℓ] π‖ := by simpa using ne
    rw [not_isUnit_algClosureIntegers, hn, zpow_lt_one_iff_right_of_lt_one₀ pos lt] at nonunit
    exact algClosureIntegers_dvd (hn.trans_le (by simpa using zpow_le_zpow_right_of_le_one₀ (m := 1) pos lt.le nonunit))
  exact ⟨b, mem_invariants_of_mul (by simpa using ne) mem ha, rfl⟩

namespace IsUniformiser

variable (h : IsUniformiser U π) {a : PadicAlgClosureIntegers₄ ℓ} (ha : a ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ inertia ℤ_[ℓ] ℚ_[ℓ]))
include h ha

theorem exists_expansion (n : ℕ) : ∃ P : 𝐖[X], ∃ b ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈),
    a = P.eval₂ (Subring.subtype _) π + π ^ n * b := by
  induction n with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ n ih =>
    obtain ⟨P, b, hb, e⟩ := ih
    obtain ⟨w, hw, near⟩ := exists_unramified_near b
    obtain ⟨b', hb', e'⟩ := h.dvd _ (sub_mem hb (unramified_le U hw)) near
    refine ⟨P + monomial n ⟨w, hw⟩, b', hb', ?_⟩
    rw [eval₂_add, eval₂_monomial, Subring.subtype_apply]
    linear_combination e + π ^ n * e'

theorem fixed {g : GalK ℚ_[ℓ]} (hg : g ∈ 𝐈) (e : g • π = π) : g • a = a := by
  refine sub_eq_zero.1 (eq_zero_of_pow_dvd_padicAlgClIntegers h.not_isUnit fun n => ?_)
  obtain ⟨P, b, -, rfl⟩ := h.exists_expansion ha n
  rw [smul_add, smul_eval₂_invariants hg, smul_mul', smul_pow', e]
  exact ⟨g • b - b, by ring⟩

theorem exists_eq : ∃ P : 𝐖[X], P.eval₂ (Subring.subtype _) π = a := by
  obtain ⟨τ, d, hτ⟩ := exists_isOrbitPoly 𝐈 finite_orbit_padicAlgClosureIntegers π
  obtain ⟨n, q, hq⟩ := exists_dvd_pow_padicAlgClIntegers h.not_isUnit hτ.ne_zero
  obtain ⟨P, b, hb, rfl⟩ := h.exists_expansion ha n
  have mem := mem_invariants_of_mul hτ.ne_zero (fun g hg => by
    rw [← hτ.derivative_eq, smul_eval₂_invariants hg.2, h.mem g hg]) (hq ▸ pow_mem h.mem n)
  obtain ⟨P', e⟩ := hτ.exists_eq (q * b) fun _ => h.fixed (mul_mem mem hb)
  exact ⟨P + P', by rw [eval₂_add, e, hq, mul_assoc]⟩

end IsUniformiser

theorem exists_isAlgebraic_fixing (a : PadicAlgCl ℓ) :
    ∃ b : PadicAlgCl ℓ, IsAlgebraic ℚ b ∧ ∀ g : GalK ℚ_[ℓ], g b = b → g a = a := by
  obtain ⟨r, pos, far⟩ := Metric.isOpen_iff.1
    ((finite_conjugates a).diff (t := {a})).isClosed.isOpen_compl a (by simp)
  have int : IsIntegral ℚ_[ℓ] a := Algebra.IsIntegral.isIntegral a
  obtain ⟨ε, hε, small⟩ : ∃ ε > (0 : ℝ),
      (((minpoly ℚ_[ℓ] a).natDegree + 1) * ε) ^ ((minpoly ℚ_[ℓ] a).natDegree : ℝ)⁻¹ * max ‖a‖ 1 < r := by
    refine Eventually.exists_gt (ContinuousAt.eventually_lt ?_ continuousAt_const ?_)
    · exact (ContinuousAt.rpow_const (by fun_prop) (.inr (by positivity))).mul continuousAt_const
    · simpa [(minpoly.natDegree_pos int).ne'] using pos
  obtain ⟨P, monic, deg, near⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := ℚ) (Padic.denseRange_ratCast ℓ) (minpoly.monic int) hε
  obtain ⟨b, root, lt⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval ℚ_[ℓ] a)
    (minpoly.monic int) (monic.map _) (by rw [natDegree_map, deg]) near (IsAlgClosed.splits _)
  refine ⟨b, ⟨P, monic.ne_zero, by simpa using (mem_aroots.1 root).2⟩, fun g hg => ?_⟩
  by_contra ne
  refine far (a := g a) ?_ ⟨⟨g, rfl⟩, ne⟩
  have e : ‖g (a - b)‖ = ‖a - b‖ := (spectralNorm_eq_of_equiv g _).symm
  rw [mem_ball_iff_norm, show g a - a = g (a - b) - (a - b) by rw [map_sub, hg]; ring]
  exact (norm_sub_le_max _ _).trans_lt (by rw [e, max_self]; exact lt.trans small)

theorem exists_extension {Q : Type} [CommRing Q] [MonicsSplit Q] (hU : IsOpen (U : Set (GalK ℚ_[ℓ])))
    (f : invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈) →+* Q) :
    ∃ g : PadicAlgClosureIntegers₄ ℓ →+* Q, ∀ a : invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈), g a = f a := by
  obtain ⟨b, hb⟩ := (Algebraic.countable ℚ (PadicAlgCl ℓ)).exists_eq_range ⟨0, isAlgebraic_zero⟩
  let V : ℕ → Subgroup (GalK ℚ_[ℓ]) := Nat.rec U fun n V => V ⊓ MulAction.stabilizer (GalK ℚ_[ℓ]) (b n)
  have hV (n : ℕ) : IsOpen (SetLike.coe (V n)) := by
    induction n with
    | zero => exact hU
    | succ n h => exact h.inter (stabilizer_isOpen_of_isIntegral (b n))
  have le (n) : invariants (PadicAlgClosureIntegers₄ ℓ) (V n ⊓ 𝐈) ≤ invariants (PadicAlgClosureIntegers₄ ℓ) (V (n + 1) ⊓ 𝐈) :=
    fun _ h g hg => h g ⟨hg.1.1, hg.2⟩
  refine exists_extension_of_chain (A := fun n => invariants (PadicAlgClosureIntegers₄ ℓ) (V n ⊓ 𝐈)) (monotone_nat_of_le_succ le)
    (fun a => ?_) (fun n f => ?_) f
  · obtain ⟨c, alg, h⟩ := exists_isAlgebraic_fixing a.1
    obtain ⟨n, rfl⟩ := hb.subset alg
    exact ⟨n + 1, fun g hg => Subtype.ext (h g hg.1.2)⟩
  obtain ⟨π, hπ⟩ := exists_isUniformiser (hV (n + 1))
  obtain ⟨τ, d, hτ⟩ := exists_isOrbitPoly (V n ⊓ 𝐈) finite_orbit_padicAlgClosureIntegers π
  obtain ⟨c, root⟩ : ∃ c, τ.eval₂ f c = 0 := by
    nontriviality Q
    simp_rw [← eval_map]
    refine MonicsSplit.exists_root (hτ.monic.map f) ?_
    rw [hτ.monic.natDegree_map, Ne, hτ.monic.natDegree_eq_zero]
    exact fun e => by simpa [e] using hτ.root
  refine (exists_extension_of_root (le n) ⟨π, hπ.mem⟩ (fun a ha => ?_) hτ.dvd f root).imp fun _ => And.left
  obtain ⟨P, e⟩ := hπ.exists_eq ha
  exact ⟨P.map (Subring.inclusion (unramified_le _)), (eval₂_map ..).trans e⟩

theorem exists_smul_eq (closed : IsClosed (U : Set (GalK ℚ_[ℓ]))) (f : PadicAlgClosureIntegers₄ ℓ →+* PadicAlgClosureIntegers₄ ℓ)
    (h : ∀ a ∈ invariants (PadicAlgClosureIntegers₄ ℓ) U, f a = a) : ∃ σ ∈ U, ∀ a, f a = σ • a := by
  let f' : PadicAlgClosureIntegers₄ ℓ →ₐ[ℤ_[ℓ]] PadicAlgClosureIntegers₄ ℓ := ⟨f, fun a => h _ fun g _ => Subtype.ext (g.commutes a)⟩
  let σ : GalK ℚ_[ℓ] := .ofBijective (galLift ℚ_[ℓ] _ _ f') (Algebra.IsAlgebraic.algHom_bijective _)
  have e (a : PadicAlgClosureIntegers₄ ℓ) : σ a = f a := galLift_algebraMap_apply ℚ_[ℓ] _ _ f' a
  refine ⟨σ, (InfiniteGalois.fixingSubgroup_fixedField ⟨U, closed⟩).le fun ⟨x, hx⟩ => ?_,
    fun a => Subtype.ext (e a).symm⟩
  obtain ⟨c, ne, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ_[ℓ] ℚ_[ℓ] _).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have lin (g : GalK ℚ_[ℓ]) : g (c • x) = c • g x := g.toLinearMap.map_smul (c : ℚ_[ℓ]) x
  have := e ⟨_, int⟩
  rw [h _ fun g hg => Subtype.ext ((lin g).trans (congrArg _ (hx ⟨g, hg⟩))), lin] at this
  exact smul_right_injective _ (r := (c : ℚ_[ℓ])) (by simpa using ne) this

end FontaineMazurTheory.DeRham.Kummer
