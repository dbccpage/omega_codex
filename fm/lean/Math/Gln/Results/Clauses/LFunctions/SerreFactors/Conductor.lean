import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TwoCharacterSums
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Discriminant

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter Complex

namespace MainClauses.ArithmeticGeometry.Factor

def HasExponent (q : ℕ) (f : ℂ → ℂ) (m : ℤ) : Prop := f 0 ≠ 0 ∧ f (-1) = f 0 * (q : ℂ) ^ m

theorem HasExponent.unique {q : ℕ} {f : ℂ → ℂ} {m n : ℤ} (lt : 1 < q) (h : HasExponent q f m) (k : HasExponent q f n) : m = n := by
  have e : (q : ℂ) ^ m = (q : ℂ) ^ n := mul_left_cancel₀ h.1 (h.2.symm.trans k.2)
  have e' : (q : ℝ) ^ m = (q : ℝ) ^ n := ofReal_injective (by push_cast; exact e)
  have one : (1 : ℝ) < q := by exact_mod_cast lt
  exact zpow_right_injective₀ (by linarith) one.ne' e'

theorem re_le_of_pow {r m : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (pos : 0 < m) (h : M ^ m = 1) : M.trace.re ≤ r := by
  rcases Nat.eq_zero_or_pos r with rfl | p
  · simp
  have : Nonempty (Fin r) := ⟨⟨0, p⟩⟩
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (re_le_norm _).trans ((norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 fun y hy => ?_).trans ?_))
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    have := spectrum.pow_mem_pow M m (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz))
    rw [h, spectrum.one_eq] at this
    exact (Complex.norm_eq_one_of_pow_eq_one this pos.ne').le
  · rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, nsmul_one]

theorem detOn_smul {r : ℕ} {M M' : Matrix (Fin r) (Fin r) ℂ} {U : Submodule ℂ (Fin r → ℂ)} (keeps : ∀ v ∈ U, M.mulVecLin v ∈ U)
    (inv : M' * M = 1) : ∃ d ≠ 0, ∀ c : ℂ, WeilDeligneTheory.detOn (c • M) U = c ^ Module.finrank ℂ U * d := by
  refine ⟨LinearMap.det (M.mulVecLin.restrict keeps), fun zero => LinearMap.det_eq_zero_iff_ker_ne_bot.1 zero ?_, fun c => ?_⟩
  · refine LinearMap.ker_eq_bot'.2 fun u hu => Subtype.ext ?_
    have : M *ᵥ u.1 = 0 := congrArg Subtype.val hu
    rw [← one_mulVec u.1, ← inv, ← mulVec_mulVec, this, mulVec_zero]
    rfl
  · have k : ∀ v ∈ U, (c • M).mulVecLin v ∈ U := fun v hv => by
      rw [mulVecLin_apply, smul_mulVec]
      exact U.smul_mem c (keeps v hv)
    rw [← LinearMap.det_smul]
    exact (dif_pos k).trans (congrArg LinearMap.det (LinearMap.ext fun u => Subtype.ext (smul_mulVec c M u.1)))

variable {x : WeilDeligneTheory.Pt} {r : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r)

theorem exists_isLevel : ∃ N, IsLevel V N := by
  obtain ⟨N₀, fin, triv⟩ := V.smooth
  have := x.fd
  obtain ⟨N, a, le, gal⟩ := SolubleTowers.TwoCharacterSums.clo (N₀ ⊔ x.k) inferInstance
  exact ⟨N, ⟨a, gal _ (le_sup_right.trans le)⟩, fun g i mem => triv g i fun y => mem ⟨y.1, (le_sup_left.trans le) y.2⟩⟩

theorem exponent_at (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) {N} (h : IsLevel V N) : ∃ a : ℕ,
    (a : ℂ) = TotallyRealModularity.EllipticConductor.artin x N (WeilDeligneTheory.ch V.ρ) + Module.finrank ℂ V.inv - Module.finrank ℂ V.invN ∧
    HasExponent x.q (WeilDeligneTheory.WeilDeligneRep₂.eps x V (WeilDeligneTheory.psi x)) (a + r * WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x)) := by
  have le := (WeilDeligneTheory.weil.le x).1
  have val (g) (mem : g ∈ x.W) : WeilDeligneTheory.ch V.ρ g = (V.ρ ⟨g, mem⟩).trace := WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ mem
  obtain ⟨b, eq, c, ne, shape⟩ := art x N r (WeilDeligneTheory.ch V.ρ) h.1 ⟨V.ρ, V.smooth, rfl⟩ fun g hg t ht => by
    rw [val g (le hg), val _ (mul_mem (le hg) (le ht.1))]
    exact congrArg Matrix.trace ((map_mul V.ρ ⟨g, le hg⟩ ⟨t, le ht.1⟩).trans (by rw [h.2 ⟨t, le ht.1⟩ ht.1 ht.2, mul_one]))
  have pos : 0 ≤ b := by
    have : 0 ≤ (TotallyRealModularity.EllipticConductor.artin x N (WeilDeligneTheory.ch V.ρ)).re := by
      rw [TotallyRealModularity.EllipticConductor.artin, div_natCast_re]
      refine div_nonneg (finsum_induction (fun z : ℂ => 0 ≤ z.re) le_rfl (fun _ _ => add_nonneg) fun g => ?_) (Nat.cast_nonneg _)
      have := h.1.1
      obtain ⟨m, p, mem⟩ := WeilDeligneTheory.exists_pow_Gal N g.out
      have k := re_le_of_pow p ((map_pow V.ρ ⟨g.out, le g.out.2⟩ m).symm.trans (h.2 _ (pow_mem g.out.2 m) mem))
      have one : WeilDeligneTheory.ch V.ρ 1 = r := (val 1 (one_mem _)).trans ((congrArg Matrix.trace (map_one V.ρ)).trans (by simp))
      rw [one, val _ (le g.out.2), ← ofReal_natCast, re_ofReal_mul, sub_re, natCast_re]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 k)
    rw [eq, intCast_re] at this
    exact_mod_cast this
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le pos
  obtain ⟨mem, -, lt, -⟩ := WeilDeligneTheory.weil.phi x
  have q0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have fr : V.Fr = V.ρ ⟨_, mem⟩ := WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ mem
  have inv : V.ρ (⟨_, mem⟩ : x.W)⁻¹ * V.ρ ⟨_, mem⟩ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨d, d0, hd⟩ := detOn_smul (U := V.inv) (WeilDeligneTheory.P.st_inv' V ⟨_, mem⟩) inv
  obtain ⟨d', d0', hd'⟩ := detOn_smul (U := V.invN) (fun v hv => ⟨WeilDeligneTheory.P.st_inv' V ⟨_, mem⟩ v hv.1, by
    have zero : V.N *ᵥ v = 0 := hv.2
    have := congrArg (· *ᵥ v) (V.rel ⟨_, mem⟩)
    simp only [← mulVec_mulVec, zero, mulVec_zero, smul_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ q0)⟩) inv
  obtain ⟨j, hj⟩ : ∃ j, Module.finrank ℂ V.inv = Module.finrank ℂ V.invN + j := Nat.exists_eq_add_of_le (Submodule.finrank_mono inf_le_left)
  have at0 : WeilDeligneTheory.WeilDeligneRep₂.eps x V (WeilDeligneTheory.psi x) 0 = c * ((-1) ^ j * (d / d')) := by
    rw [WeilDeligneTheory.WeilDeligneRep₂.eps, shape, fr, hd, hd', hj, mul_zero, neg_zero, cpow_zero, mul_one, pow_add]
    field_simp
  refine ⟨b + j, by rw [eq, hj]; push_cast; ring, by rw [at0]; simp [ne, d0, d0'], ?_⟩
  have cast : (-((((b : ℤ) : ℝ) + r * (WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) : ℝ) : ℝ) * (-1 : ℂ))) = ((b + r * WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) : ℤ) : ℂ) := by
    push_cast
    ring
  rw [at0, WeilDeligneTheory.WeilDeligneRep₂.eps, shape, fr, hd, hd', hj, cast, cpow_intCast, neg_neg, cpow_one, pow_add, neg_pow (x.q : ℂ) j,
    show ((b + j : ℕ) + r * WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) : ℤ) = b + r * WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) + j by push_cast; ring, zpow_add₀ q0 _ j, zpow_natCast]
  have : (-(x.q : ℂ)) ^ Module.finrank ℂ V.invN ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 q0)
  generalize (-(x.q : ℂ)) ^ Module.finrank ℂ V.invN = y at this
  field_simp

theorem isArtinExponent (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) {a : ℕ} (h : HasExponent x.q (WeilDeligneTheory.WeilDeligneRep₂.eps x V (WeilDeligneTheory.psi x)) (a + r * WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x))) :
    IsArtinExponent V a := ⟨exists_isLevel V, fun _ k => by
  obtain ⟨b, eq, e⟩ := exponent_at V art k
  obtain rfl : a = b := by
    have := h.unique (WeilDeligneTheory.weil.phi x).2.2.1 e
    omega
  exact eq⟩

theorem conductor (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) : ArtinConductor := fun F _ ℓ _ σ r R D w T C η Λ h done => by
  have ex (v) : ∃ a : ℕ, HasExponent (WeilDeligneTheory.ptV F v).q (D.eps v) (a + r * TotallyRealModularity.nP v) := by
    obtain ⟨⟨V, k⟩, eq⟩ := h.finite v
    obtain ⟨N, l⟩ := exists_isLevel (x := WeilDeligneTheory.ptV F v) (V.map σ.toRingHom)
    rw [(eq V k).2]
    exact (exponent_at _ art l).imp fun _ => And.right
  choose a ha using ex
  have lt (v) : 1 < (WeilDeligneTheory.ptV F v).q := (WeilDeligneTheory.weil.phi _).2.2.1
  have norm (v) : (WeilDeligneTheory.ptV F v).q = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi _).2.2.2
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, D.eps v = 1 ∧ TotallyRealModularity.nP v = 0 := by
    have fin := (eventually_cofinite.1 done.rootNumber.1).union (TotallyRealModularity.ConductorDiscriminantProduct.finite_nP_ne_zero F)
    exact ⟨fin.toFinset, fun v no => ⟨by_contra fun k => no (fin.mem_toFinset.2 (.inl k)), by_contra fun k => no (fin.mem_toFinset.2 (.inr k))⟩⟩
  have zero (v) (no : v ∉ S) : a v = 0 := by
    have := (ha v).unique (n := 0) (lt v) (by rw [(hS v no).1]; exact ⟨one_ne_zero, by simp⟩)
    rw [(hS v no).2] at this
    omega
  refine ⟨a, S.finite_toSet.subset fun v k => by_contra fun no => k (zero v no), fun v V k =>
    isArtinExponent _ art (((h.finite v).2 V k).2 ▸ ha v), ?_⟩
  obtain ⟨μ, -, -, pos, unit, -⟩ := done.completes
  have C0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 pos.ne'
  have e (s) : ∏ᶠ v, D.eps v s = ∏ v ∈ S, D.eps v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v k => by_contra fun no => k (congrFun (hS v no).1 s)
  have e0 := done.rootNumber.2 0
  have e1 := done.rootNumber.2 (-1)
  rw [e, sub_zero] at e0
  rw [e, Finset.prod_congr rfl fun v _ => (ha v).2, Finset.prod_mul_distrib, ← mul_assoc, ← e0, sub_neg_eq_add, cpow_add _ _ C0, cpow_one,
    ← mul_assoc] at e1
  have key := mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.1 (unit.trans_ne one_ne_zero)) fun k => C0 (cpow_eq_zero_iff _ _ |>.1 k).1) e1
  have real : C = ∏ v ∈ S, ((WeilDeligneTheory.ptV F v).q : ℝ) ^ (a v + r * TotallyRealModularity.nP v : ℤ) := ofReal_injective (by
    rw [ofReal_prod]
    simp only [ofReal_zpow, ofReal_natCast]
    exact key)
  have disc := TotallyRealModularity.ConductorDiscriminantProduct.disc_psi F
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v k => by_contra fun no => k (by simp [(hS v no).2])] at disc
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v k => by_contra fun no => k (by simp [zero v no]), real, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs, ← disc, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have q0 : ((WeilDeligneTheory.ptV F v).q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := lt v; omega)
  rw [Real.rpow_intCast, zpow_add₀ q0, zpow_natCast, mul_comm (r : ℤ), _root_.zpow_mul, zpow_natCast, ← norm, Nat.cast_pow, mul_comm]

end MainClauses.ArithmeticGeometry.Factor
