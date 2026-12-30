import Gln.GaussianModel.RankTwo.Square.Zeros.Parseval
import Gln.GaussianModel.RankTwo.Square.Zeros.EulerProductComparison
import Gln.GaussianModel.RankTwo.Square.Zeros.HeckeCharacters
import Gln.GaussianModel.RankTwo.Square.Zeros.SumOverZeros
import Gln.GaussianModel.RankTwo.Square.Crossings.NormalClosureQuotient
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Statement FewZeros Filter MeasureTheory UnitAddTorus
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L}

theorem Integers.Theta.Over.exists_hecke (O : Θ.Over) : ∃ C ≥ 0, ∀ k : CharacterIndex₂, ∃ φ : Hecke ClassFld,
    (∀ᶠ 𝔭 in cofinite, φ.χ 𝔭.1.asIdeal = turnChar k (O.proj (O.part.Fr 𝔭)).2) ∧
    ∀ X ≥ (1 : ℝ), (∀ i, |(k.1 i : ℝ)| ≤ X) → ∀ s, ‖s‖ ≤ X → φ.logCond s ≤ C * (1 + Real.log X) := by
  let gen : Fin datum.d ⊕ AddChar RayClass ℂ → CharacterIndex₂ := Sum.elim (fun i => (Pi.single i 1, 1)) (0, ·)
  choose χ turn using fun i => O.hecke ⟨fun σ => ⟨turnChar (gen i) σ.2, mem_sphere_zero_iff_norm.2 (by simp)⟩, Circle.ext (AddChar.map_zero_eq_one _),
    fun _ _ => Circle.ext (AddChar.map_add_eq_mul ..)⟩ (.subtype_mk (by fun_prop) _)
  choose ψ same using fun i => HeckeCharacters₂.exists_matches (χ i)
  have ray : ∀ᶠ 𝔭 in cofinite, ∃ p : RayPrime, p.degOne = 𝔭 ∧ O.posn (O.part.Fr 𝔭) = p.frob := by
    filter_upwards [(datum.cofinite.preimage Subtype.val_injective.injOn).compl_mem_cofinite,
      ((eventually_cofinite.1 O.position_frobenius).image RayPrime.degOne).compl_mem_cofinite] with 𝔭 a b
    let p := RayPrime.equiv.symm ⟨𝔭.1, not_not.1 fun n => a ⟨𝔭.2, n⟩⟩
    exact ⟨p, rfl, not_not.1 fun n => b ⟨p, n, rfl⟩⟩
  have cop i : ∀ᶠ 𝔭 : Ideles.DegOne ClassFld in cofinite, IsCoprime 𝔭.1.asIdeal (ψ i).𝔪 :=
    mem_of_superset ((Ideal.finite_factors (ψ i).ne_bot).preimage Subtype.val_injective.injOn).compl_mem_cofinite fun _ => HeckeCharacters₂.coprime_iff.2
  refine (exists_products ψ).imp fun C => .imp_right fun h k => (h (Sum.elim k.1 (Pi.single k.2 1))).imp fun φ =>
    .imp (fun e => ?_) fun h X o l => h X o (Sum.forall.2 ⟨l, fun c => by by_cases e : c = k.2 <;> simp [e] <;> linarith⟩)
  filter_upwards [ray, eventually_all.2 cop] with 𝔭 ⟨p, eq, f⟩ c
  simp only [e _ 𝔭.1.ne_bot c, fun i => ((same i).prime (c i)).symm, O.proj_coe, f]; subst eq
  have t i : (χ i (Ideles.primeClass p.degOne.1) : ℂ) = turnChar (gen i) p.frob.2 := congrArg Subtype.val (turn i p)
  simp only [t, Fintype.prod_sum_type, gen, Sum.elim_inl, Sum.elim_inr, turnChar_apply, mFourier_single]
  simp [mFourier, AddCircle.toCircle_zsmul, Pi.single_apply]

namespace Square
variable (Q : Square Θ) {S : Spectrum Q.O.Z} (s : Cross.Solved Q.normal.big.square Q.normal.big.κTotal S)

include s in
theorem likely_stab_big : ∀ᶠ x in GaussianFoundations.Integers.likely Q.O.old.primes, ∀ u ∈ Q.O.N.act.periods x.2, Q.O.Z.pos u = Real.log x.1 → Q.normal.big.stab x.2 = .zpowers u := by
  have := Q.normal.copies
  let c := Q.normal.big
  obtain ⟨r, r0, small⟩ := Orbits.exists_small Q.O.part.lie
  have k := (Q.O.Z.isCompact_setOf_pos_mem_Icc (-(2 * r)) (2 * r)).diff (Metric.isOpen_ball (x := 1) (ε := r))
  obtain ⟨δ, d, far⟩ := k.exists_forall_le' (c.continuous.dist (continuous_const (y := c.A 1))).continuousOn
    fun g m => dist_pos.2 (c.injective.ne fun e => m.2 (by simpa [e]))
  have mem u : Q.O.N.field (c.A u) := Q.normal.field_eq ▸ fieldOf_self _ u
  filter_upwards [GaussianFoundations.Integers.eventually_forall_dist k c.continuous (Y := c.A 1) (fun u => Q.O.N.unramified (mem u) (mem 1)) d] with x h u m pos
  replace m := Q.mem_stab_big m
  have p := GaussianFoundations.Integers.log_prime_pos x.1
  obtain ⟨τ, l, e⟩ := Orbits.exists_period (H := c.stab x.2) (by positivity) (Orbits.no_short small le_rfl fun u m l => by_contra fun n => by
    have := h u ⟨abs_le.1 l, n⟩
    rw [← c.mem_stab.1 m _ (c.alg_code 1)] at this
    exact (far u ⟨abs_le.1 l, n⟩).not_gt (by simpa using this)) fun b => by rw [b, Subgroup.mem_bot] at m; simp [← pos, m] at p
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e ▸ m)
  obtain ⟨q, eq⟩ := GaussianFoundations.Crossings.exists_prime (c := c) (v := x.2) (e ▸ Q.O.Z.hasLength_zpowers (by linarith))
  rw [Flow.pos_zpow, eq] at pos
  obtain rfl := GaussianFoundations.Crossings.prime_eq (p := x.1) (q := q) (n := n) one_ne_zero (by simp [pos])
  obtain rfl : n = 1 := mod_cast (mul_eq_right₀ p.ne').1 pos
  rwa [zpow_one]

include s in
theorem exists_frobenius_big : ∃ N θ, Frobenius Q.normal.big.κTotal N θ ∧ ∀ k (φ : Hecke ClassFld),
    (∀ᶠ 𝔭 in cofinite, Q.O.subgroupCharacter k (Q.O.part.Fr 𝔭) = φ.χ 𝔭.1.asIdeal) → ∀ᶠ p : ℕ in atTop, p.Prime → (Q.O.induced (turnRep k)).char (θ p) = φ.coeff p := by
  have := Q.normal.copies
  obtain ⟨_, θ, pos, cls, -⟩ := HasFrobenius.out Q.O.N Q.O.part.lie
  obtain ⟨N, h⟩ := eventually_atTop.1 (GaussianFoundations.Integers.eventually_prime (GaussianFoundations.Integers.exists_of_likely (cls.and (Q.likely_stab_big s))))
  refine ⟨N, θ, fun p prime l => ⟨pos p, fun j q => ?_⟩, fun k φ same => ?_⟩
  · obtain ⟨v, ⟨u, m, c⟩, e⟩ := h p l prime
    have eq := (RayClassTheory.pos_of_isConj c).trans (pos p)
    have o : 0 < Q.O.Z.pos u := eq ▸ Real.log_pos (mod_cast prime.one_lt)
    have e : Q.normal.big.periods (Q.normal.big.place v) = _ := e u m eq
    rw [(c.pow j).conjugatesOf_eq, ← eq]
    exact s.frobenius o (e ▸ Cross.orbits_point (Q.normal.big.place v) (e ▸ Q.O.Z.hasLength_zpowers o)) q
  refine (GaussianFoundations.Integers.eventually_prime ((Q.O.part.sum_induced pos cls).and (RayClassTheory.eventually_degOne.2 same))).mono fun p h prime => ?_
  obtain ⟨sum, same⟩ := h prime
  have := Fintype.ofFinite (RayClassTheory.Ones ClassFld p)
  rw [Q.O.char_induced_turn, ← finsum_eq_sum_of_fintype, ← sum (Q.O.subgroupCharacter k) (fun _ => Q.O.wave_eq_zero_of_notMem k)
    fun _ m _ => (Q.O.wave_mul_of_mem k m).trans (Q.O.subgroupCharacter_mul k m).symm, finsum_eq_sum_of_fintype]
  refine Finset.sum_nbij (·.1.1.asIdeal) (fun v _ => Hecke.mem_ofNorm.2 v.2) (fun v _ w _ e => by ext1; ext1; ext1; exact e) (fun 𝔞 m => ?_) fun v _ => same v v.2
  obtain rfl := Hecke.mem_ofNorm.1 m
  exact ⟨⟨⟨⟨𝔞, Ideal.isPrime_of_irreducible_absNorm prime, mt Ideal.absNorm_eq_zero_iff.2 prime.ne_zero⟩, prime⟩, rfl⟩, by simp, rfl⟩

theorem exists_zeros : ∃ C ≥ 0, ∃ n : CharacterIndex₂ → ℝ → ℕ, (∀ χ, Counted C fun k => n (k, χ)) ∧ ∀ φ B, OpenProfile φ →
    (∀ χ (F : Finset ((Fin datum.d → ℤ) × ℝ)), ∑ x ∈ F, n (x.1, χ) x.2 * ‖transform φ (x.1, χ) x.2‖ ^ 2 ≤ B) → Q.Tame φ ∧ Q.E φ ≤ rayNum * B := by
  classical
  have := GaussianFoundations.Zeros.riemann Main.riemann
  obtain ⟨S, s⟩ := Q.arith.solved
  obtain ⟨N, θ, frob, coeff⟩ := Q.exists_frobenius_big s
  obtain ⟨A, a, count⟩ := exists_count ClassFld (Fintype.card ((Q.O.Z ⧸ Q.O.part.S) × Unit))
  choose C c ψ same cond using Q.O.exists_hecke
  choose τ wave using Q.O.exists_wave_eq_exp_mul_turnChar
  choose ι _ ρ irr sum using fun k => (Q.O.induced (turnRep k)).char_eq_sum
  replace irr k i : (ρ k i).char ∈ Irr Q.O.Z := ⟨_, irr k i, rfl⟩
  choose f n obeys mult prime using fun k => exists_obeys s.crosses s.gives s.integral frob _ (irr k) (sum k)
  refine ⟨A * C, by positivity, fun k t => n k (τ k - t), fun χ j X x l T t F near => ?_, fun φ B o le => ?_⟩
  · let k : CharacterIndex₂ := (j, χ)
    have := count ((ψ k).twist (τ k)) (obeys k).formula (by
      filter_upwards [eventually_ge_atTop N, coeff k ((ψ k).twist (τ k)) ((same k).mono fun 𝔭 e => by
        rw [wave k _ (Q.O.part.Fr 𝔭).2, Hecke.twist_χ, e, Q.O.part.pos_Fr, Complex.natCast_log,
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 𝔭.2.ne_zero), mul_comm, mul_comm (_ * _)])] with p l h q
      simpa [h q] using prime k p q l 1 one_pos) (τ k - T) (F.image (τ k - ·)) (by simpa [abs_sub_comm T] using near)
    rw [Finset.sum_image sub_right_injective.injOn] at this
    grw [this, mul_assoc, ← cond k X x l (-(T * Complex.I)) (by simpa)]
    simp [Hecke.logCond, Hecke.level, Hecke.twist_shift, sub_mul, neg_add_eq_sub]
  replace le (F : Finset (CharacterIndex₂ × ℝ)) : ∑ x ∈ F, n x.1 (τ x.1 - x.2) * ‖transform φ x.1 x.2‖ ^ 2 ≤ rayNum * B := by
    rw [← F.sum_fiberwise (·.1.2), ← nsmul_eq_mul, rayNum, ← AddChar.card_eq]
    refine Finset.sum_le_card_nsmul _ _ _ fun χ _ => (le χ ({x ∈ F | x.1.2 = χ}.image fun x => (x.1.1, x.2))).trans_eq' ?_
    rw [Finset.sum_image fun _ a _ b => by clear * - a b; grind]
    exact Finset.sum_congr rfl fun x m => by rw [← (Finset.mem_filter.1 m).2]
  generalize rayNum * B = B at le ⊢
  have p : GaussianFoundations.Zeros.IsOpenProfile (Q.O.pull φ) := have o := Q.O.isOpenProfile_pull o; ⟨o.1, o.2, o.3, o.4⟩
  have pos χ t : 0 ≤ S.m χ t := (eq_or_ne ..).elim Eq.ge fun z => zero_le_one.trans (S.one_le z)
  let w k (π : (Q.O.Z → ℂ) × ℝ) := (∑ i, if π.1 = (ρ k i).char then S.m π.1 π.2 else 0) * ‖transform φ k (π.2 + τ k)‖ ^ 2
  have w0 k π : 0 ≤ w k π := by have := pos π.1 π.2; positivity
  have split π : HasSum (w · π) (S.m π.1 π.2 * normSq π.1 π.2 (Q.O.pull φ)) := by
    by_cases z : S.m π.1 π.2 = 0; · simp [w, z]
    obtain ⟨σ, -, e⟩ := S.irr z
    refine ((e ▸ Q.O.hasSum_normSq σ o π.2).mul_left _).congr_fun fun k => ?_
    simp only [Q.O.trace_wave_pull_eq_transform k (wave k) o.profile, Q.O.norm_projector, sum, Finset.sum_apply, map_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop), e]
    simp only [w, Irr.orthonormal (S.irr z) (irr k _), Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have key (F : Finset ((Q.O.Z → ℂ) × ℝ)) : ∑ π ∈ F, S.m π.1 π.2 * normSq π.1 π.2 (Q.O.pull φ) ≤ B := by
    refine hasSum_le_of_sum_le (hasSum_sum fun π _ => split π) fun K => (le ((K ×ˢ F.image Prod.snd).image fun x => (x.1, x.2 + τ x.1))).trans' ?_
    rw [Finset.sum_image fun _ _ _ _ => by grind, Finset.sum_product]
    refine Finset.sum_le_sum fun k _ => (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun π _ _ => w0 k π).trans ?_
    simp only [Finset.sum_product_right, w, ← Finset.sum_mul]
    gcongr with t
    rw [mult, Finset.sum_comm]; gcongr
    simp only [Finset.sum_ite_eq']; split_ifs <;> simp [pos]
  have f := s.gives.fin p (summable_of_sum_le (fun π => (split π).nonneg (w0 · π)) key)
  have t := (Q.tame_iff_big o).2 f
  have : 2 * Q.E φ ≤ B := t.E_eq_big ▸ hasSum_le_of_sum_le (s.gives.hasSum f) key
  exact ⟨t, by linarith [t.E_nonneg]⟩

end RankTwoForms.Square
