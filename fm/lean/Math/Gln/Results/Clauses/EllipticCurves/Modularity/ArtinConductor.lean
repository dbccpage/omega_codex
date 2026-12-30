import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.NumberFieldRamificationGroups
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.WeilDeligneTrivialLFactor
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.GrothendieckWeilDeligne
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Elliptic

theorem exists_cubic {R : Type} [CommRing R] (z : R) (n : ℕ) : ∃ r, (1 + z) ^ n = 1 + n * z + n.choose 2 * z ^ 2 + z ^ 3 * r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨n.choose 2 + r + z * r, ?_⟩
    rw [pow_succ, h, show (n + 1).choose 2 = n + n.choose 2 by rw [Nat.choose_succ_succ', Nat.choose_one_right]]
    push_cast
    ring

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_pow_eq {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R] (odd : ℓ ≠ 2) (m : ℕ) :
    ∀ b : R, ∃ c, (1 + ℓ * b) ^ m = 1 + ℓ * (m * b * (1 + ℓ * c)) := by
  induction m using induction_on_primes with
  | zero => exact fun b => ⟨0, by simp⟩
  | one => exact fun b => ⟨0, by simp⟩
  | prime_mul p a hp ih =>
    have step (b : R) : ∃ c, (1 + ℓ * b) ^ p = 1 + ℓ * (p * b * (1 + ℓ * c)) := by
      obtain ⟨r, hr⟩ := exists_cubic (ℓ * b) p
      by_cases e : ℓ = p
      · subst e
        obtain ⟨t, ht⟩ := hp.dvd_choose_self two_ne_zero (lt_of_le_of_ne hp.two_le odd.symm)
        refine ⟨t * b + b ^ 2 * r, ?_⟩
        rw [hr, ht]
        push_cast
        ring
      · have unit : IsUnit (p : ℤ_[ℓ]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 e))
        obtain ⟨u, hu⟩ := (unit.map (algebraMap ℤ_[ℓ] R)).exists_right_inv
        rw [map_natCast] at hu
        exact ⟨u * (p.choose 2 * b + ℓ * b ^ 2 * r), by linear_combination hr - ℓ ^ 2 * b * (p.choose 2 * b + ℓ * b ^ 2 * r) * hu⟩
    intro b
    obtain ⟨c, hc⟩ := ih b
    obtain ⟨d, hd⟩ := step (a * b * (1 + ℓ * c))
    refine ⟨c + d + ℓ * c * d, ?_⟩
    rw [pow_mul', hc, hd]
    push_cast
    ring

theorem isNilpotent_of_pow (odd : ℓ ≠ 2) {B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {m : ℕ} (pos : 0 < m)
    (h : IsNilpotent ((1 + ℓ * B) ^ m - 1)) : IsNilpotent (ℓ * B) := by
  obtain ⟨c, hc⟩ := exists_pow_eq (R := Polynomial ℤ_[ℓ]) odd m Polynomial.X
  have e := congrArg (Polynomial.aeval B) hc
  simp only [map_pow, map_add, map_mul, map_one, map_natCast, Polynomial.aeval_X] at e
  have comm : Commute B (Polynomial.aeval B c) := by
    simpa using (Commute.all Polynomial.X c).map (Polynomial.aeval B)
  generalize Polynomial.aeval B c = C at e comm
  have unit : IsUnit (1 + ℓ * C) := by
    have : (1 + ℓ * C).det = 1 - ℓ * (-(C 0 0 + C 1 1 + ℓ * (C 0 0 * C 1 1 - C 0 1 * C 1 0))) := by
      rw [← nsmul_eq_mul, det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne]
      simp only [nsmul_eq_mul]
      ring
    rw [isUnit_iff_isUnit_det, this]
    exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left PadicInt.p_nonunit)
  have c2 : Commute (ℓ * B) (1 + ℓ * C) :=
    (Commute.one_right _).add_right ((Nat.cast_commute _ _).mul_left ((Nat.cast_commute _ _).symm.mul_right comm))
  rw [e, add_sub_cancel_left, show (ℓ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) * (m * B * (1 + ℓ * C)) = (m : ℤ_[ℓ]) • (ℓ * B * (1 + ℓ * C)) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_assoc, mul_assoc, (Nat.cast_commute ℓ _).left_comm]] at h
  obtain ⟨n, hn⟩ := h
  rw [smul_pow, c2.mul_pow] at hn
  exact ⟨n, (unit.pow n).mul_left_eq_zero.1 ((smul_eq_zero.1 hn).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pos.ne')))⟩

theorem exponent_of_trivial {x : WeilDeligneTheory.Pt} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ 2} {a : ℕ} (h : IsArtinExponent V a)
    (triv : ∀ g : x.W, g.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → V.ρ g = 1) : (V.N = 0 → a = 0) ∧ (V.N ≠ 0 → a = 1) := by
  obtain ⟨⟨N, lev⟩, eq⟩ := h
  have e := eq N lev
  have le := (WeilDeligneTheory.weil.le x).1
  have zero : TotallyRealModularity.EllipticConductor.artin x N (WeilDeligneTheory.ch V.ρ) = 0 := by
    rw [TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity.artin_congr (θ := WeilDeligneTheory.ch V.ρ) (θ' := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ).trace) fun g hg =>
      (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (le hg)).trans (congrArg Matrix.trace (triv ⟨g, le hg⟩ hg)), TotallyRealModularity.EllipticConductor.artin]
    simp
  have top : V.inv = ⊤ := eq_top_iff.2 fun u _ => (TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor.mem_inv V u).2 fun g hg => by rw [triv g hg, one_mulVec]
  have ker : V.invN = LinearMap.ker V.N.mulVecLin := by rw [WeilDeligneTheory.WeilDeligneRep₂.invN, top, top_inf_eq]
  have two : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  rw [zero, top, ker, finrank_top, two] at e
  have sum : a + Module.finrank ℂ (LinearMap.ker V.N.mulVecLin) = 2 := by
    have : ((a + Module.finrank ℂ (LinearMap.ker V.N.mulVecLin) : ℕ) : ℂ) = (2 : ℕ) := by
      rw [Nat.cast_add, e]
      ring
    exact_mod_cast this
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [k, mulVecLin_zero, LinearMap.ker_zero, finrank_top, two] at sum
    omega
  · have lt := Submodule.finrank_lt (s := LinearMap.ker V.N.mulVecLin) fun t =>
      k (Matrix.mulVec_injective (funext fun u => (LinearMap.congr_fun (LinearMap.ker_eq_top.1 t) u).trans (zero_mulVec u).symm))
    have ne : Module.finrank ℂ (LinearMap.ker V.N.mulVecLin) ≠ 0 := fun t =>
      V.nil.not_isUnit (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 t)))
    omega

theorem st_conductor : St_conductor := fun k _ v ℓ _ σ V a h => by
  refine ⟨fun triv => ?_, fun W _ H ⟨e, ρ, tate, hH⟩ odd away wd bot L _ _ _ _ P prime lies card => ?_⟩
  · have := exponent_of_trivial (x := WeilDeligneTheory.ptV k v) h fun g hg => (congrArg σ.toRingHom.mapMatrix (triv g hg)).trans (map_one _)
    have iff : (V.map σ.toRingHom).N = 0 ↔ V.N = 0 := map_eq_zero_iff σ.mapMatrix σ.mapMatrix.injective
    exact ⟨fun z => this.1 (iff.2 z), fun z => this.2 (mt iff.1 z)⟩
  obtain ⟨N, lev, le, swan⟩ := TotallyRealModularity.EllipticConductor.swanConductorTransport_holds k k (RingEquiv.refl k) W v ℓ L P Fact.out prime lies card
  have pl : AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v = v := (AutomorphicRepresentationsGL.Over.eq (σ := RingEquiv.refl k) fun _ => Iff.rfl).symm
  have same : W.map ((RingEquiv.refl k).symm : k →+* k) = W := rfl
  rw [pl] at lev swan
  rw [same] at le swan
  have ovr : EllipticTateModule.IsEllipticCurveOver k (W.map (algebraMap k CharactersWithLocalConditions.Qb)) := ⟨inferInstance, W.a₁.2, W.a₂.2, W.a₃.2, W.a₄.2, W.a₆.2, (W.map (algebraMap k CharactersWithLocalConditions.Qb)).isUnit_Δ.ne_zero⟩
  have off : (ℓ : CharactersWithLocalConditions.Zb) ∉ (WeilDeligneTheory.ptV k v).P := fun m => away (by
    have ov : (WeilDeligneTheory.ptV k v).P.under (𝓞 k) = v.asIdeal := (WeilDeligneTheory.ptV k v).ov
    rwa [← ov, Ideal.under_def, Ideal.mem_comap, map_natCast])
  have awd := WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV k v) wd
  have weil := (WeilDeligneTheory.weil.le (WeilDeligneTheory.ptV k v)).1
  have val (g) (mem : g ∈ (WeilDeligneTheory.ptV k v).W) : WeilDeligneTheory.ch (V.map σ.toRingHom).ρ g = ((V.map σ.toRingHom).ρ ⟨g, mem⟩).trace := WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ mem
  have triv (g : (WeilDeligneTheory.ptV k v).W) (i : g.val ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P) (mem : g.val ∈ CharactersWithLocalConditions.Gal N) : V.ρ g = 1 := by
    obtain ⟨N', fin, smooth⟩ := V.smooth
    obtain ⟨m, m0, hm⟩ := TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor.pow_mem_gal fin g.val
    have nil := (ReciprocityAllWeights.LocalGlobalCompatibility.Away.eq_one_iff awd (g ^ m) (pow_mem i m)).1 (smooth (g ^ m) (pow_mem i m) hm)
    refine (ReciprocityAllWeights.LocalGlobalCompatibility.Away.eq_one_iff awd g i).2 ?_
    obtain ⟨s, hs⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict i.2
    have pow (j : ℕ) : (s ^ j).restrictScalars ℚ = (g ^ j).val := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, pow_succ, Subgroup.coe_mul, ← ih, ← hs]; rfl
    have dvd := ((((EllipticTateModule.L.existenceProperty k _ ovr).2.2.2.2 ℓ).2 e ρ tate).2.2.1 1 g i.2).1 (by
      rw [pow_one]
      exact fun y => mem ⟨y.1, le y.2⟩)
    choose D hD using dvd
    have one : (ρ g).val - 1 = ℓ * Matrix.of D := by
      ext i j : 2
      rw [hD, pow_one, ← nsmul_eq_mul, ← nsmul_eq_mul]
      rfl
    have inv : (ρ g)⁻¹.val = 1 + ℓ * -(Matrix.of D * (ρ g)⁻¹.val) := by
      rw [mul_neg, ← mul_assoc, ← one, sub_mul, Units.mul_inv, one_mul]
      abel
    generalize -(Matrix.of D * (ρ g)⁻¹.val) = B at inv
    have inj : Function.Injective ((algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).mapMatrix (m := Fin 2)) := Matrix.map_injective TotallyRealModularity.TateModuleCompatibility.cl_inj
    have form : (H s).val = ((algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).mapMatrix (1 + ℓ * B : Matrix (Fin 2) (Fin 2) ℤ_[ℓ])).transpose := by
      rw [hH, hs, inv]
      rfl
    rw [← pow, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, map_pow, Units.val_pow_eq_pow_val, form, ← transpose_pow, ← transpose_one (α := PadicAlgCl ℓ), ← transpose_sub,
      isNilpotent_transpose_iff, ← map_pow, ← map_one (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).mapMatrix, ← map_sub, IsNilpotent.map_iff inj] at nil
    rw [← hs, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, form, map_add, map_one, transpose_add, transpose_one, add_sub_cancel_left, isNilpotent_transpose_iff]
    exact (isNilpotent_of_pow odd (Nat.pos_of_ne_zero m0) nil).map _
  have level : IsLevel (V.map σ.toRingHom) N := ⟨lev, fun g i mem => (congrArg σ.toRingHom.mapMatrix (triv g i mem)).trans (map_one _)⟩
  have count := (TotallyRealModularity.EllipticConductor.cntOf EllipticTateModule.L.existenceProperty TotallyRealModularity.EllipticConductor.ramF (WeilDeligneTheory.ptV k v) N _ ℓ e ρ σ (WeilDeligneTheory.ch (V.map σ.toRingHom).ρ) lev odd off ovr tate le
    ⟨_, (V.map σ.toRingHom).smooth, rfl⟩ (fun g hg t ht => by
      rw [val g (weil hg), val _ (mul_mem (weil hg) (weil ht.1))]
      exact congrArg Matrix.trace ((map_mul (V.map σ.toRingHom).ρ ⟨g, weil hg⟩ ⟨t, weil ht.1⟩).trans (by rw [level.2 ⟨t, weil ht.1⟩ ht.1 ht.2, mul_one])))
    (fun g hg => by
      obtain ⟨s, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := k) hg.2
      refine (val _ (weil hg)).trans ((AddMonoidHom.map_trace σ.toRingHom (V.ρ ⟨_, weil hg⟩)).symm.trans (congrArg σ ?_))
      refine (ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace awd ⟨_, weil hg⟩).symm.trans (congrArg Matrix.trace ?_)
      exact ((ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict s).trans (hH s)).trans (TotallyRealModularity.TateModuleCompatibility.gen_dual_val₃ ρ _).symm)
    (TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor.sum_zero _ bot lev.1 fun g hg => level.2 g hg.1 hg.2)).1
  have eq := h.2 N level
  rw [count, WeilDeligneTheory.WeilDeligneRep₂.invN, bot, bot_inf_eq, add_sub_cancel_right, ← swan] at eq
  exact_mod_cast eq

end MainClauses.ArithmeticGeometry.Elliptic
