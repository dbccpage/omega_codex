import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoTraces
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant EichlerShimuraIwahori.BcrisInvariantsFrobeniusDegree
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusModuloOpenSubgroup
variable {p : ℕ} [Fact p.Prime]
theorem fr_n {n : ℕ} (n0 : 0 < n) : ∃ Fr : Γ p, ∀ x : Fl p, x ^ p ^ n = x → σF Fr x = x ^ p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, y, hN, N0, hy, hb⟩ := TotallyRealModularity.FontaineLaffaille.e.ex_root (p := p) n0
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, hr⟩ := TotallyRealModularity.FontaineLaffaille.e.core N0 hy hb
  obtain ⟨Fr, hFr⟩ := hc (ω ^ p) (hr p (by
    have : tm (y ^ p) = φA (tm y) := (PadicHodge.frobenius_teichmuller_ainf₂ y).symm
    rw [this, aeval_algHom_apply, hF, map_zero]))
  have hFr' : σF Fr y = y ^ p := (hg Fr p).2 hFr
  refine ⟨Fr, fun x hx => ?_⟩
  by_cases x0 : x = 0
  · rw [x0, map_zero, zero_pow hp.ne_zero]
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨j, -, rfl⟩ := hy.eq_pow_of_pow_eq_one (ξ := x) (mul_right_cancel₀ x0 (by
    rw [← pow_succ, hN, hx, one_mul]))
  rw [map_pow, hFr', ← pow_mul, ← pow_mul, mul_comm]
theorem pow_prime_pow_mul_eq_self₆ {x : Fl p} {n : ℕ} (h : x ^ p ^ n = x) (k : ℕ) : x ^ p ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]
theorem ex_fr {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    ∃ (F : ℕ) (_ : NeZero F) (d : Γ p → ZMod F) (Fr : Γ p), (∀ a b, d (a * b) = d a + d b) ∧
      (∀ g, g ∈ H ⊔ PadicHodge.Z.InertiaSubgroup₂ p ↔ d g = 0) ∧ d Fr = 1 ∧ HasFrobeniusDegree H Fr 1 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨F, _, d, z, hadd, hsur, hmem, pz, fb, hz⟩ := TotallyRealModularity.FontaineLaffaille.e.deg_ex (H := H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)
    (Subgroup.isOpen_mono le_sup_left ho) (fun g hg => (le_sup_right : PadicHodge.Z.InertiaSubgroup₂ p ≤ _) hg)
  obtain ⟨Fr, h1⟩ := hsur 1
  refine ⟨F, ‹_›, d, Fr, hadd, hmem, h1, fun x hx hH => ?_⟩
  obtain ⟨n, n0, xn⟩ := hx
  have F0 : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  have q1 : 0 < p ^ F - 1 := by have := Nat.one_lt_pow F0.ne' hp.one_lt; omega
  have zq : z ^ p ^ F = z := by
    have : p ^ F = p ^ F - 1 + 1 := by omega
    conv_lhs => rw [this, pow_succ, pz.pow_eq_one, one_mul]
  obtain ⟨G, hG⟩ := fr_n (p := p) (Nat.mul_pos n0 F0)
  have gz : σF G z = z ^ p := hG z (by rw [mul_comm, pow_prime_pow_mul_eq_self₆ zq])
  have gx : σF G x = x ^ p := hG x (pow_prime_pow_mul_eq_self₆ xn _)
  have fz : σF Fr z = z ^ p := by
    have : z ^ p ^ (1 : ZMod F).val = z ^ p ^ 1 := TotallyRealModularity.FontaineLaffaille.e.pow_pow_eq_of_natCast_eq zq (by simp)
    rw [hz Fr, h1, this, pow_one]
  have i : Fr⁻¹ * G ∈ H ⊔ PadicHodge.Z.InertiaSubgroup₂ p := by
    rw [hmem]
    have fu : σF (Fr⁻¹ * G) z = z := σF_injective Fr (by rw [← σF_mul, mul_inv_cancel_left, gz, fz])
    have zu := hz (Fr⁻¹ * G)
    rw [fu] at zu
    have vlt := ZMod.val_lt (d (Fr⁻¹ * G))
    generalize hv : (d (Fr⁻¹ * G)).val = v at zu vlt
    have z0 : z ≠ 0 := pz.ne_zero q1.ne'
    have hpv : 0 < p ^ v := pow_pos hp.pos _
    have e1 : z ^ (p ^ v - 1) = 1 := mul_right_cancel₀ z0 (by
      rw [← pow_succ, Nat.sub_add_cancel hpv, one_mul]; exact zu.symm)
    have dv := pz.dvd_of_pow_eq_one _ e1
    have lt : p ^ v - 1 < p ^ F - 1 := by
      have := Nat.pow_lt_pow_right hp.one_lt vlt
      omega
    have e0 : p ^ v - 1 = 0 := Nat.eq_zero_of_dvd_of_lt dv lt
    have v0 : v = 0 := by
      by_contra h
      have := Nat.one_lt_pow h hp.one_lt
      omega
    exact (ZMod.val_eq_zero _).1 (hv.trans v0)
  have st : ∀ u ∈ H ⊔ PadicHodge.Z.InertiaSubgroup₂ p, σF u x = x := fun u hu => by
    let V : Subgroup (Γ p) := ⟨⟨⟨{g | σF g x = x}, fun {a b} (s : _ = _) (t : _ = _) => by
      change _ = _; rw [σF_mul, t, s]⟩, σF_one _⟩, fun {g} (s : _ = _) => σF_injective g (by
        rw [← σF_mul, mul_inv_cancel, σF_one, s])⟩
    refine (sup_le (fun h hh => hH h hh) fun g hg => ?_ : H ⊔ PadicHodge.Z.InertiaSubgroup₂ p ≤ V) hu
    exact (PadicHodge.Z.deg_iff g).1 hg x ⟨n, n0, xn⟩
  have := st _ i
  rw [σF_mul] at this
  have e := congrArg (σF Fr) this
  rw [← σF_mul, mul_inv_cancel, σF_one, gx] at e
  simpa using e.symm
theorem prim {k T ι : Type} [Field k] [CommRing T] [Algebra k T] [Fintype ι] [DecidableEq ι] {e : ι → T}
    (o : OrthogonalIdempotents e) (n0 : ∀ i, e i ≠ 0) {V : Submodule k T} [FiniteDimensional k V]
    (hV : ∀ i, e i ∈ V) (hc : Module.finrank k V ≤ Fintype.card ι) {x : T} (hx : x ∈ V) (i : ι) : ∃ c : k, x * e i = c • e i := by
  have ind : LinearIndependent k e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (· * e j) hc
    simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at this
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [o.ortho hb, smul_zero]) (by simp), (o.idem j).eq] at this
    exact (smul_eq_zero.1 this).resolve_right (n0 j)
  have le : Submodule.span k (Set.range e) ≤ V := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hV i)
  have eq : Submodule.span k (Set.range e) = V := Submodule.eq_of_le_of_finrank_le le (by
    rwa [finrank_span_eq_card ind])
  rw [← eq] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
  refine ⟨c i, ?_⟩
  simp only [Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [o.ortho hb, smul_zero]) (by simp), (o.idem i).eq]
theorem finrank_maxUnramified_le_index (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {Z : Subgroup (Γ p)} (hf : Z.index ≠ 0) (hH : K.fixingSubgroup ≤ Z) (hZ : Z ≤ (PeriodModulesAndTowers.MaximalUnramifiedSubfield K).fixingSubgroup) :
    Module.finrank ℚ_[p] (PeriodModulesAndTowers.MaximalUnramifiedSubfield K) ≤ Z.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hf) (Subgroup.index_dvd_of_le hZ)
theorem inertia_le_fixingSubgroup_kur (K : PadicCoeffField p) : PadicHodge.Z.InertiaSubgroup₂ p ≤ (PeriodModulesAndTowers.MaximalUnramifiedSubfield K).fixingSubgroup := fun g hg => by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  refine IntermediateField.adjoin_induction ℚ_[p] (p := fun y _ => g y = y) ?_ ?_ ?_ ?_ ?_ ha
  · rintro x ⟨-, m, m0, hm, e⟩
    exact TotallyRealModularity.FontaineLaffaille.v.inertia_apply_eq_self_of_teichmuller hg ⟨m, hm, e⟩
  · intro c; exact g.commutes c
  · intro y z _ _ h h'; rw [map_add, h, h']
  · intro y _ h; rw [map_inv₀, h]
  · intro y z _ _ h h'; rw [map_mul, h, h']
theorem exists_idempotents_invariants_bcris {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) : ∃ (r : ℕ) (ε : BQ p), (∀ g ∈ H, CoefficientLinearGaloisAction g ε = ε) ∧
    (∀ i < r, ∀ j < r, i ≠ j → (CoefficientLinearFrobenius p ^ i) ε * (CoefficientLinearFrobenius p ^ j) ε = 0) ∧ (∑ i ∈ Finset.range r, (CoefficientLinearFrobenius p ^ i) ε = 1) ∧
    ∀ x : BQ p, (∀ g ∈ H, CoefficientLinearGaloisAction g x = x) → ∃ c : Qp p, x * ε = c • ε := by
  classical
  obtain ⟨F, _, d, Fr, hadd, hmem, h1, hD⟩ := ex_fr ho
  have oZ : IsOpen ((H ⊔ PadicHodge.Z.InertiaSubgroup₂ p : Subgroup (Γ p)) : Set (Γ p)) := Subgroup.isOpen_mono le_sup_left ho
  have F0 : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  have d1 : d 1 = 0 := by simpa using hadd 1 1
  have di : ∀ g, d g⁻¹ = - d g := fun g => eq_neg_of_add_eq_zero_left (by rw [← hadd, inv_mul_cancel, d1])
  have dp : ∀ i : ℕ, d (Fr ^ i) = i := fun i => by
    induction i with
    | zero => simpa using d1
    | succ i ih => rw [pow_succ, hadd, ih, h1]; simp
  have : (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p).Normal := ⟨fun z hz g => (hmem _).2 (by
    rw [hadd, hadd, di, (hmem z).1 hz]; ring)⟩
  have := (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p).quotient_finite_of_isOpen oZ
  have := Fintype.ofFinite (Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p))
  obtain ⟨e, he1, he2⟩ := PadicHodge.Z.idem_B (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p) oZ le_sup_right
  have qe : ∀ g h : Γ p, (g : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) = h ↔ d g = d h := fun g h => by
    rw [QuotientGroup.eq, hmem, hadd, di, neg_add_eq_zero]
  have inv : ∀ q, ∀ g ∈ H, CoefficientLinearGaloisAction g (e q) = e q := fun q g hg => by
    have : (g : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) = 1 := (QuotientGroup.eq_one_iff g).2 (le_sup_left (a := H) hg)
    have h2 := he2 g q
    rw [this, one_mul] at h2
    exact h2
  have step : ∀ q, CoefficientLinearFrobenius p (e q) = e ((Fr : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) * q) := fun q => by
    have := frobenius_pow_galois_of_hasFrobeniusDegree ho (inv q) hD
    rw [pow_zero, pow_one] at this
    exact this.symm.trans (he2 Fr q)
  have it : ∀ (i : ℕ) q, (CoefficientLinearFrobenius p ^ i) (e q) = e ((Fr : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) ^ i * q) := fun i q => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgHom.mul_apply, ih, step, pow_succ', mul_assoc]
  have cq : ∀ i : ℕ, (Fr : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) ^ i = ((Fr ^ i : Γ p) : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) := fun i => rfl
  let β : Fin F → Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p) := fun i => (Fr : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) ^ i.val
  have nat_inj : ∀ i j : ℕ, i < F → j < F → (i : ZMod F) = j → i = j := fun i j hi hj h => by
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  have bi : Function.Bijective β := by
    refine ⟨fun i j h => Fin.ext (nat_inj _ _ i.2 j.2 ?_), fun q => ?_⟩
    · have := (qe _ _).1 ((cq _).symm.trans (h.trans (cq _)))
      rwa [dp, dp] at this
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨⟨(d g).val, ZMod.val_lt _⟩, (cq _).trans ((qe _ _).2 ?_)⟩
      rw [dp]; simp
  have n0 : ∀ q, e q ≠ 0 := fun q h0 => by
    have all : ∀ q', e q' = 0 := fun q' => by
      obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (q' * q⁻¹)
      have := he2 t q
      rw [h0, map_zero] at this
      rw [this]
      congr 1
      change _ = (t : Γ p ⧸ (H ⊔ PadicHodge.Z.InertiaSubgroup₂ p)) * q
      rw [ht, inv_mul_cancel_right]
    have := he1.complete
    rw [Finset.sum_eq_zero fun i _ => all i] at this
    have := nt (p := p)
    exact zero_ne_one ‹(0 : BQ p) = 1›
  obtain ⟨K, _, rfl⟩ := BreuilKisin.GaloisInvariantsOfPeriods.ex_K ho
  have R := PeriodModulesAndTowers.regCris (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K inferInstance
  have := R.dom
  obtain ⟨_, _⟩ := PeriodModulesAndTowers.FontainePeriodRegularity.ex_alg R.unit
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := Qp p) (B := Bcris p)
  have := PeriodModulesAndTowers.FontainePeriodRegularity.tower (p := p) (A := Qp p) (B := Bcris p)
  obtain ⟨β', e₀, C⟩ := PeriodModulesAndTowers.FontainePeriodRegularity.regular_basis_aux R (Module.Free.chooseBasis ℚ_[p] (Qp p))
  refine ⟨F, e 1, inv 1, fun i hi j hj hij => ?_, ?_, fun x hx => ?_⟩
  · rw [it, it, mul_one, mul_one]
    refine he1.toOrthogonalIdempotents.ortho fun h => hij ?_
    exact congrArg Fin.val (bi.injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  · rw [Finset.sum_range]
    simp only [it, mul_one]
    exact (bi.sum_comp e).trans he1.complete
  · have fd : FiniteDimensional (Qp p) (Submodule.span (Qp p) (Set.range fun j => algebraMap (Bcris p) (BQ p) (e₀ j))) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range _)
    refine prim he1.toOrthogonalIdempotents n0 (V := Submodule.span (Qp p) (Set.range fun j => algebraMap (Bcris p) (BQ p) (e₀ j)))
      (fun q => C.spE _ fun g => inv q g g.2) ?_ (C.spE x fun g => hx g g.2) 1
    rw [finrank_span_eq_card C.linearIndependent_algebraMap_basis, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact finrank_maxUnramified_le_index K Subgroup.index_ne_zero_of_finite le_sup_left
      (sup_le (IntermediateField.fixingSubgroup_antitone (PeriodModulesAndTowers.PeriodRingRegularity.maximalUnramifiedSubfield_le K)) (inertia_le_fixingSubgroup_kur K))
end EichlerShimuraIwahori.FrobeniusModuloOpenSubgroup
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant EichlerShimuraIwahori.BcrisInvariantsFrobeniusDegree EichlerShimuraIwahori.FrobeniusModuloOpenSubgroup
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusIterateAction
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem sg_fq_comm (g : Γ p) (x : BQ p) : CoefficientLinearGaloisAction g (CoefficientLinearFrobenius p x) = CoefficientLinearFrobenius p (CoefficientLinearGaloisAction g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => exact congrArg (a ⊗ₜ ·) (W.galois_frobenius_comm_bcris g b)
theorem sg_fq_pow_comm (g : Γ p) (i : ℕ) (x : BQ p) : CoefficientLinearGaloisAction g ((CoefficientLinearFrobenius p ^ i) x) = (CoefficientLinearFrobenius p ^ i) (CoefficientLinearGaloisAction g x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', AlgHom.mul_apply, sg_fq_comm, ih, AlgHom.mul_apply]
theorem map_sum' {ι a b : Type} (g : BQ p →ₐ[Qp p] BQ p) (s : Finset ι) (F : ι → Matrix a b (BQ p)) :
    (∑ i ∈ s, F i).map g = ∑ i ∈ s, (F i).map g := Matrix.ext fun i j => by simp [Matrix.sum_apply]
variable {H : Subgroup (Γ p)} {ρ : LRep p n}
theorem invariant_matrix_map_frobenius_pow {W : Matrix (Fin n) (Fin n) (BQ p)} {g : Γ p} (h : act σB ρ g W = W) (i : ℕ) :
    act σB ρ g (W.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p)) = W.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p) := by
  have h0 : cM (ρ g).val * W.map (CoefficientLinearGaloisAction g) = W := h
  have e : (W.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p)).map (CoefficientLinearGaloisAction g) = (W.map (CoefficientLinearGaloisAction g)).map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p) := Matrix.ext fun a b => sg_fq_pow_comm g i _
  change cM (ρ g).val * (W.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p)).map (CoefficientLinearGaloisAction g) = _
  rw [e]
  conv_lhs => rw [← mc (CoefficientLinearFrobenius p ^ i) (ρ g).val, ← mm, h0]
theorem ex (hF : FixPhi p) (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (hr : ResidueFieldDegreeDivides H f) (hc : Crys H ρ) : ∃ A, HasFrobeniusMatrix H ρ f A := by
  obtain ⟨hρ, W, hW⟩ := hc
  have ho := hρ.1
  obtain ⟨r, ε, e1, e2, e3, e4⟩ := exists_idempotents_invariants_bcris ho
  have fx : ∀ x, (∀ g ∈ H, CoefficientLinearGaloisAction g x = x) → (CoefficientLinearFrobenius p ^ f) x = x := fun x hx => by
    rw [AlgHom.coe_pow]; exact (hF H f ho hr).1 x hx
  let E : ℕ → BQ p := fun i => (CoefficientLinearFrobenius p ^ i) ε
  let Wi : ℕ → Matrix (Fin n) (Fin n) (BQ p) := fun i => W.val.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p)
  let Vi : ℕ → Matrix (Fin n) (Fin n) (BQ p) := fun i => W⁻¹.val.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p)
  have WV : ∀ i, Wi i * Vi i = 1 := fun i => by
    change W.val.map _ * W⁻¹.val.map _ = 1
    rw [← mm, ← Units.val_mul, mul_inv_cancel, Units.val_one, m1]
  have hA : W.val.map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = W.val * (W⁻¹.val * W.val.map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p)) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  generalize hA' : W⁻¹.val * W.val.map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = A' at hA
  have inv : ∀ i j, ∀ g ∈ H, CoefficientLinearGaloisAction g (A' i j) = A' i j := fun i j g hg => by
    have := coord hW (col_mem (fun g hg => invariant_matrix_map_frobenius_pow (hW g hg) f) j) hg i
    rw [← hA']
    exact this
  choose M hM using fun i j => e4 (A' i j) (inv i j)
  have hE : ε • A' = ε • cM M := Matrix.ext fun i j => by
    change ε * A' i j = ε * algebraMap (Qp p) (BQ p) (M i j)
    rw [mul_comm, hM, mul_comm, Algebra.smul_def, mul_comm]
  have sm : ∀ i, E i • A'.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p) = E i • cM M := fun i => by
    have := congrArg (Matrix.map · (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p)) hE
    simp only [map_smul'] at this
    exact this.trans (congrArg _ (mc _ M))
  have Ef : ∀ i, (CoefficientLinearFrobenius p ^ f) (E i) = E i := fun i => fx _ fun g hg => by
    change CoefficientLinearGaloisAction g ((CoefficientLinearFrobenius p ^ i) ε) = _
    rw [sg_fq_pow_comm, e1 g hg]
  have idem : ∀ i < r, E i * E i = E i := fun i hi => by
    have := congrArg (E i * ·) e3
    simp only [Finset.mul_sum, mul_one] at this
    rwa [Finset.sum_eq_single i (fun j hj hji => e2 i hi j (Finset.mem_range.1 hj) hji.symm)
      (fun h => absurd (Finset.mem_range.2 hi) h)] at this
  have WV' : (∑ i ∈ Finset.range r, E i • Wi i) * (∑ i ∈ Finset.range r, E i • Vi i) = 1 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => E i • (1 : Matrix (Fin n) (Fin n) (BQ p))) fun i hi => ?_,
      ← Finset.sum_smul, e3, one_smul]
    rw [Matrix.mul_sum, Finset.sum_eq_single i (fun j hj hji => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e2 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hji.symm, zero_smul])
      (fun h => absurd hi h), Matrix.smul_mul, Matrix.mul_smul, smul_smul, idem i (Finset.mem_range.1 hi), WV]
  refine ⟨M, ⟨_, _, WV', mul_eq_one_comm.1 WV'⟩, fun g hg => ?_, ?_⟩
  · change cM (ρ g).val * (∑ i ∈ Finset.range r, E i • Wi i).map (CoefficientLinearGaloisAction g) = _
    rw [map_sum', Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : CoefficientLinearGaloisAction g (E i) = E i := by
      change CoefficientLinearGaloisAction g ((CoefficientLinearFrobenius p ^ i) ε) = _
      rw [sg_fq_pow_comm, e1 g hg]
    have a2 : cM (ρ g).val * (Wi i).map (CoefficientLinearGaloisAction g) = Wi i := invariant_matrix_map_frobenius_pow (hW g hg) i
    rw [map_smul', a1, Matrix.mul_smul, a2]
  · rw [matrix_map_frobenius_iterate]
    change (∑ i ∈ Finset.range r, E i • Wi i).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = (∑ i ∈ Finset.range r, E i • Wi i) * cM M
    rw [map_sum', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : (Wi i).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = Wi i * A'.map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p) := by
      have : (Wi i).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = (W.val.map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p)).map (CoefficientLinearFrobenius p ^ i : BQ p →ₐ[Qp p] BQ p) := by
        change (W.val.map _).map _ = _
        rw [Matrix.map_map, Matrix.map_map]
        congr 1
        funext x
        change (CoefficientLinearFrobenius p ^ f) ((CoefficientLinearFrobenius p ^ i) x) = (CoefficientLinearFrobenius p ^ i) ((CoefficientLinearFrobenius p ^ f) x)
        rw [← AlgHom.mul_apply, ← AlgHom.mul_apply, ← pow_add, ← pow_add, add_comm]
      rw [this, hA, mm]
    rw [map_smul', Ef, a1, Matrix.smul_mul, ← Matrix.mul_smul, sm, Matrix.mul_smul]
end EichlerShimuraIwahori.FrobeniusIterateAction
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant EichlerShimuraIwahori.BcrisInvariantsFrobeniusDegree EichlerShimuraIwahori.FrobeniusIterateAction
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.WeilDeligneOfCrystalline
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}
theorem frobeniusMatrix_conj {f : ℕ} {A A' : Matrix (Fin n) (Fin n) (Qp p)} {X : GL (Fin n) (Qp p)} (h : HasFrobeniusMatrix H ρ f A)
    (e : A' * X.val = X.val * A) : HasFrobeniusMatrix H ρ f A' := by
  obtain ⟨W, w1, w2⟩ := h
  rw [matrix_map_frobenius_iterate] at w2
  have e' : X⁻¹.val * A' = A * X⁻¹.val := by
    have := congrArg (fun M => X⁻¹.val * M * X⁻¹.val) e
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] using this
  have o1 : (W.val * cM X⁻¹.val) * (cM X.val * W⁻¹.val) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cM X⁻¹.val), ← cM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cM_one,
      Matrix.one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨⟨_, _, o1, mul_eq_one_comm.1 o1⟩, fun g hg => ?_, ?_⟩
  · have h0 : cM (ρ g).val * W.val.map (CoefficientLinearGaloisAction g) = W.val := w1 g hg
    change cM (ρ g).val * (W.val * cM X⁻¹.val).map (CoefficientLinearGaloisAction g) = W.val * cM X⁻¹.val
    rw [mm, mc, ← Matrix.mul_assoc, h0]
  · rw [matrix_map_frobenius_iterate]
    change (W.val * cM X⁻¹.val).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = (W.val * cM X⁻¹.val) * cM A'
    rw [mm, mc, w2, Matrix.mul_assoc, Matrix.mul_assoc, ← cM_mul, ← cM_mul, e']
theorem wd_cris {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ R 0) : ∃ (H' : Subgroup (Γ p)) (D : GL (Fin n) (BQ p)),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', act σB ρ g D.val = D.val) ∧
    ∀ g ∈ H, ∀ f, Deg g 0 f → (act σB ρ g D.val).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = D.val * cM (R g) := by
  obtain ⟨-, H', W, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨D, e⟩ : ∃ D : GL (Fin n) (BQ p), W.val = D.val.map LarsenPink.cst :=
    ⟨Matrix.GeneralLinearGroup.map (LarsenPink.ev0 (p := p) (R := ℤ_[p]) (B := Bcris p)).toRingHom W, Matrix.ext fun a b => (LarsenPink.const_of_der (by
      simpa [BstMonodromy] using congrFun (congrFun h4 a) b)).symm⟩
  refine ⟨H', D, h1, h2, fun g hg => LarsenPink.act_cst _ g _ (e ▸ h3 g hg), fun g hg f d => ?_⟩
  have k := h5 g hg 0 f d
  have a1 : ∀ t : BQ p, algClosureTensorMap (σS g) (LarsenPink.cst t) = LarsenPink.cst (algClosureTensorMap (σB g) t) := fun t => LocalCoefficients.Gal.cmap_Bst_comm_tmap _ _ (LarsenPink.σS_C g) t
  have a2 : ∀ (i : ℕ) (t : BQ p), (algClosureTensorMap (φS (p := p)))^[i] (LarsenPink.cst t) = LarsenPink.cst ((CoefficientLinearFrobenius p ^ i) t) := fun i t => by
    induction i generalizing t with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply, pow_succ, AlgHom.mul_apply, ← ih]
      exact congrArg _ (LocalCoefficients.Gal.cmap_Bst_comm_tmap _ _ PadicHodge.W.φS_C t)
  have a3 : act σS ρ g W.val = (act σB ρ g D.val).map LarsenPink.cst := by
    rw [e]
    ext i j
    simp only [act, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, a1, AlgHom.commutes]
  rw [a3, e] at k
  ext i j
  have := congrArg (fun M => LarsenPink.ev0 (M i j)) k
  simp only [Matrix.map_apply, a2, LarsenPink.evalZero_const, Function.iterate_zero, id, Matrix.mul_apply, map_sum, map_mul, AlgHom.commutes] at this
  simpa only [Matrix.map_apply, Matrix.mul_apply] using this
theorem wd (hF : FixPhi p) (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (R : Γ p → Matrix (Fin n) (Fin n) (Qp p))
    (N : Matrix (Fin n) (Fin n) (Qp p)) (g : Γ p) (hr : ResidueFieldDegreeDivides H f) (hc : Crys H ρ) (hw : IsWeilDeligneRepOf H ρ R N) (hg : g ∈ H)
    (d : Deg g 0 f) : HasFrobeniusMatrix H ρ f (R g) := by
  obtain rfl : N = 0 := ((PadicHodge.weilDeligneProperties_holds p).cris n H ρ R N hw).1.1 ⟨H, le_rfl, hc⟩
  obtain ⟨H', D, h1, h2, h3, h4⟩ := wd_cris hw
  obtain ⟨A, hA⟩ := ex hF H ρ f hr hc
  obtain ⟨W, w1, w2⟩ := id hA
  rw [matrix_map_frobenius_iterate] at w2
  have := nt (p := p)
  have eDC : D.val * (D⁻¹.val * W.val) = W.val := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  generalize hC : D⁻¹.val * W.val = C at eDC
  have Ci : ∀ i j, ∀ u ∈ H', CoefficientLinearGaloisAction u (C i j) = C i j := fun i j u hu => by
    rw [← hC]
    exact coord h3 (col_mem (fun u hu => w1 u (h2 hu)) j) hu i
  have k : (C.map (CoefficientLinearGaloisAction g)).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = C := Matrix.ext fun i j => by
    have := frobenius_pow_galois_of_hasFrobeniusDegree h1 (fun u hu => Ci i j u hu) (HasFrobeniusDegree.of d)
    rw [pow_zero] at this
    exact this
  have a : act σB ρ g D.val * C.map (CoefficientLinearGaloisAction g) = W.val := by
    change cM (ρ g).val * D.val.map (CoefficientLinearGaloisAction g) * C.map (CoefficientLinearGaloisAction g) = _
    rw [Matrix.mul_assoc, ← mm, eDC]
    exact w1 g hg
  have b := congrArg (Matrix.map · (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p)) a
  simp only [mm, k, h4 g hg f d, w2] at b
  rw [← eDC, Matrix.mul_assoc, Matrix.mul_assoc] at b
  have c := congrArg (D⁻¹.val * ·) b
  simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at c
  obtain ⟨X, hX⟩ := EichlerShimuraIwahori.FrobeniusMatrixUniqueness.conj (S := BQ p) (C := C) (C' := W⁻¹.val * D.val) (by
    rw [← hC, Matrix.mul_assoc, ← Matrix.mul_assoc W.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]) c
  exact frobeniusMatrix_conj hA hX
end EichlerShimuraIwahori.WeilDeligneOfCrystalline
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant EichlerShimuraIwahori.BcrisInvariantsFrobeniusDegree EichlerShimuraIwahori.FrobeniusIterateAction EichlerShimuraIwahori.WeilDeligneOfCrystalline
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.UnramifiedFrobeniusMatrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def WittProjectionMap : Qp p ⊗[ℤ_[p]] Ainf p →ₐ[Qp p] BQ p := LocalCoefficients.Gal.iT.comp (algClosureTensorMap (piA p))
theorem Ps_deg {g : Γ p} {a b : ℕ} (d : Deg g a b) (x : Qp p ⊗[ℤ_[p]] Ainf p) : LocalCoefficients.Gal.fr b (LocalCoefficients.Gal.sg g (WittProjectionMap x)) = LocalCoefficients.Gal.fr a (WittProjectionMap x) := by
  change LocalCoefficients.Gal.fr b (LocalCoefficients.Gal.sg g (LocalCoefficients.Gal.iT _)) = LocalCoefficients.Gal.fr a (LocalCoefficients.Gal.iT _)
  rw [LocalCoefficients.Gal.sg, σB, LocalCoefficients.Gal.tmap_extB_iT, LocalCoefficients.Gal.fr_iT_apply, LocalCoefficients.Gal.fr_iT_apply]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul c y =>
    refine congrArg (c ⊗ₜ ·) (WittVector.ext fun i => ?_)
    exact (LocalCoefficients.Gal.frobenius_pow_coeff _ _ _).trans ((LocalCoefficients.Gal.galois_pow_eq_pow_of_deg d (PadicHodge.O.Fb_pi0_apply _)).trans (LocalCoefficients.Gal.frobenius_pow_coeff a (piA p y) i).symm)
theorem Ps_σ (g : Γ p) (x : Qp p ⊗[ℤ_[p]] Ainf p) : CoefficientLinearGaloisAction g (WittProjectionMap x) = WittProjectionMap (algClosureTensorMap (σA g) x) := by
  change algClosureTensorMap (σB g) (LocalCoefficients.Gal.iT (algClosureTensorMap (piA p) x)) = LocalCoefficients.Gal.iT (algClosureTensorMap (piA p) (algClosureTensorMap (σA g) x))
  rw [σB, LocalCoefficients.Gal.tmap_extB_iT]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul c y => exact congrArg (c ⊗ₜ ·) (PadicHodge.O.ainfProj_galois g y).symm
theorem unr (hF : FixPhi p) (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (g : Γ p) (hr : ResidueFieldDegreeDivides H f) (hρ : IsRepL H ρ)
    (hu : ∀ g ∈ H, Deg g 0 0 → ρ g = 1) (hg : g ∈ H) (d : Deg g 0 f) : HasFrobeniusMatrix H ρ f (ρ g).val := by
  have hc := ((PadicHodge.local_admissibility_laws p).unr n H ρ hρ hu).1
  obtain ⟨A, hA⟩ := ex hF H ρ f hr hc
  obtain ⟨W, w1, w2⟩ := id hA
  rw [matrix_map_frobenius_iterate] at w2
  have := nt (p := p)
  obtain ⟨⟨V, hV⟩, -⟩ := PadicHodge.V.adm_A hρ hu
  obtain ⟨D, e⟩ : ∃ D : GL (Fin n) (BQ p), D.val = V.val.map WittProjectionMap := ⟨Matrix.GeneralLinearGroup.map (WittProjectionMap (p := p)).toRingHom V, rfl⟩
  have hD : ∀ h ∈ H, act σB ρ h D.val = D.val := fun h hh => by
    have := congrArg (Matrix.map · WittProjectionMap) (hV h hh)
    simp only [act] at this
    rw [e]
    conv_rhs => rw [← this]
    ext i j
    simp only [act, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (Ps_σ h _)
  have k : (D.val.map (CoefficientLinearGaloisAction g)).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = D.val := by
    rw [e]
    exact Matrix.ext fun i j => Ps_deg d _
  have a : cM (ρ g).val * D.val = D.val.map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) := by
    have h0 : cM (ρ g).val * D.val.map (CoefficientLinearGaloisAction g) = D.val := hD g hg
    have := congrArg (Matrix.map · (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p)) h0
    simp only [mm, k] at this
    rwa [mc] at this
  have eDC : D.val * (D⁻¹.val * W.val) = W.val := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have fx : (D⁻¹.val * W.val).map (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p) = D⁻¹.val * W.val := Matrix.ext fun i j => by
    have := (hF H f hρ.1 hr).1 _ fun u hu => coord hD (col_mem w1 j) hu i
    rw [Matrix.map_apply, AlgHom.coe_pow]
    exact this
  have b := congrArg (Matrix.map · (CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p)) eDC
  simp only [mm, fx, w2, ← a] at b
  rw [Matrix.mul_assoc, eDC] at b
  obtain ⟨X, hX⟩ := EichlerShimuraIwahori.FrobeniusMatrixUniqueness.conj (S := BQ p) (C := W.val) (C' := W⁻¹.val) (by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) b
  exact frobeniusMatrix_conj hA hX
end EichlerShimuraIwahori.UnramifiedFrobeniusMatrix
end
end
section
set_option linter.unusedVariables false
open PadicHodge
namespace EichlerShimuraIwahori
theorem laws (p : ℕ) [Fact p.Prime] (h1 : FixPhi p) (h2 : Span p) : Laws p where
  ex n H ρ f hr hc := FrobeniusIterateAction.ex h1 H ρ f hr hc
  unit n H ρ f A h := PeriodMatrixDeterminant.unit H ρ f A h
  iff n H ρ f A Q ho hr h := FrobeniusMatrixUniqueness.iff h1 H ρ f A Q ho hr h
  uniq n H ρ f A A' ho hr h h' := FrobeniusMatrixUniqueness.uniq h1 H ρ f A A' ho hr h h'
  poly n H ρ f E a := FrobeniusOnPeriodVectors.poly H ρ f E a
  scal n H ρ f E a := FrobeniusOnPeriodVectors.scal H ρ f E a
  mul n H ρ f Q R h := FrobeniusOnPeriodVectors.mul H ρ f Q R h
  add n H ρ f Q R h h' := FrobeniusOnPeriodVectors.add H ρ f Q R h h'
  res n H H' ρ ρ' X f Q le e h := FrobeniusOnPeriodVectors.res H H' ρ ρ' X f Q le e h
  tw n H ρ ρ' χ f A c e h h' := PeriodMatrixDeterminant.tw H ρ ρ' χ f A c e h h'
  det n H ρ χ f A e h := PeriodMatrixDeterminant.det H ρ χ f A e h
  wd n H ρ f R N g hr hc hw hg d := WeilDeligneOfCrystalline.wd h1 H ρ f R N g hr hc hw hg d
  unr n H ρ f g hr hρ hu hg d := UnramifiedFrobeniusMatrix.unr h1 H ρ f g hr hρ hu hg d
theorem subquotient_of_fixPhi_of_span (p : ℕ) [Fact p.Prime] (h1 : FixPhi p) (h2 : Span p) : EichlerShimuraIwahori.SubQ p := CrystallineSubquotientRelation.subquotient_of_span h2
end EichlerShimuraIwahori
end
