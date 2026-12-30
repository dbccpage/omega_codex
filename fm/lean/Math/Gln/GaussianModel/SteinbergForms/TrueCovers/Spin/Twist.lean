import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Main
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.GrunwaldWang.SignCondition
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalComparison
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.DenseCharacters
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.RamifiedCharacter

noncomputable section
namespace SteinbergForms.Actual
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open GaussianFoundations.HeckeCharacters₂ (pull)
variable [Datum] (v : Place F)
local notation "K" => v.adicCompletion F

def localExtendByZero : Alg D K →ₙ+* AlgebraAdeles := full.symm.toNonUnitalRingHom.comp (Addr.single v (Finset.notMem_empty v))

def atPrime : (Alg D K)ˣ →ₜ* AlgebraAdelesˣ := ⟨fullUnits.symm.toMonoidHom.comp (Addr.unitAt v (Finset.notMem_empty v)), fullUnits.symm.continuous.comp (Addr.continuous_unitAt _)⟩

variable {v}

theorem val_atPrime (a) : (atPrime v a).1 = 1 + localExtendByZero v (a.1 - 1) := (map_add full.symm _ _).trans (congrArg (· + _) (map_one _))

theorem coords_singleAt (a i) : Alg.coords (localExtendByZero v a) i = adeleAt v (Alg.coords a i) := by
  have : full (localExtendByZero v a) = Addr.single v (Finset.notMem_empty v) a := full.apply_symm_apply _
  replace := congr(Away.adele (Alg.coords $this i))
  rw [full_apply, Alg.coord_map, Addr.coords_single] at this
  simpa [Scal.single] using this

@[simp] theorem part_singleAt (a) : part v (localExtendByZero v a) = a := Alg.ext_coord fun i => by rw [coords_part, coords_singleAt, ev_adeleAt]

theorem part_singleAt_of_ne {w} (n : w ≠ v) (a) : part w (localExtendByZero v a) = 0 := Alg.ext_coord fun i => by rw [coords_part, coords_singleAt, ev_adeleAt_ne n, map_zero]; rfl

theorem singleAt_part (x) : localExtendByZero v (part v x) = adeleAt v 1 • x := Alg.ext_coord fun i => by
  rw [coords_singleAt, coords_part, map_smul, Pi.smul_apply, smul_eq_mul, adeleAt_mul, one_mul]

theorem mul_atPrime (x : AlgebraAdeles) (a) : x * atPrime v a = x + localExtendByZero v (part v x * (a.1 - 1)) := by
  rw [val_atPrime, mul_one_add, ← part_singleAt (a.1 - 1), ← map_mul (part v), singleAt_part, singleAt_part, mul_smul_comm]

theorem det_atPrime (a) : det (atPrime v a) = atFin v (unitReducedNorm a) := by
  have k {R : Type} [CommRing R] (φ : Adele F →+* R) (z : φ (adeleAt v 1) = 0) : φ (reducedNorm₂ (atPrime v a).1) = 1 := by
    let := (φ.comp (algebraMap F _)).toAlgebra
    refine (reducedNorm_map₃ (⟨φ, fun _ => rfl⟩ : Adele F →ₐ[F] R) _).symm.trans ?_
    rw [val_atPrime, ← part_singleAt (a.1 - 1), singleAt_part]; simp [z]
  refine Units.ext (Adele.ext ((k arch (by simp)).trans (arch_atFin _).symm) fun w => ?_)
  obtain rfl | ne := eq_or_ne w v
  · rw [ev_atFin]
    exact (reducedNorm_map₃ (⟨ev w, by simp⟩ : Adele F →ₐ[F] _) _).symm.trans (congrArg reducedNorm₂ (show part w _ = _ by simp [val_atPrime]))
  · exact (k (ev w) (ev_adeleAt_ne ne _)).trans (ev_atFin_ne ne _).symm

theorem size_atPrime (a) : size (atPrime v a) = ‖reducedNorm₂ a.1‖ := by rw [size, MonoidHom.comp_apply, det_atPrime, inorm_atFin]; rfl

variable {φ : AlgebraAdelesˣ → ℂ} {x : AlgebraAdelesˣ}

theorem exists_local (h : IsBounded φ) (ne : φ x ≠ 0) (k : ∀ a, ∃ c, ∀ g, φ (g * atPrime v a) = c * φ g) :
    ∃ θ : (Alg D K)ˣ →ₜ* Circle, ∀ a g, φ (g * atPrime v a) = θ a * φ g := by
  choose c e using k
  obtain ⟨c, rfl⟩ : ∃ χ : (Alg D K)ˣ →* ℂ, ⇑χ = c := ⟨⟨⟨c, mul_right_cancel₀ ne (by simp [← e])⟩, fun a b => mul_right_cancel₀ ne <| show c _ * _ = c a * c b * _ by
    rw [← e, map_mul, ← mul_assoc, e, e]; ring⟩, rfl⟩
  obtain ⟨C, b⟩ := h.bounded
  have le (a) : ‖c a‖ ≤ 1 := not_lt.1 fun l => have ⟨k, l⟩ := pow_unbounded_of_one_lt (C / ‖φ x‖) l
    (b (x * atPrime v (a ^ k))).not_gt (by rwa [e, norm_mul, ← div_lt_iff₀ (by positivity), map_pow, norm_pow])
  have one (a) : ‖c a‖ = 1 := (le a).antisymm <| le_trans (by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]) (mul_le_of_le_one_right (norm_nonneg _) (le a⁻¹))
  exact ⟨⟨c.codRestrict (Submonoid.unitSphere ℂ) fun a => mem_sphere_zero_iff_norm.2 (one a), .subtype_mk
    (((h.continuous.comp ((atPrime v).2.const_mul x)).div_const (φ x)).congr fun a => div_eq_of_eq_mul ne (e a x)) _⟩, e⟩

theorem exists_global (r : Ramified D v) (θ : (Alg D K)ˣ →ₜ* Circle) : ∃ χ : Class F →ₜ* Circle, ∀ a, size (atPrime v a) = 1 → χ (det (atPrime v a)) = θ a := by
  let J := ((QuotientGroup.mk' _ : Idele F →* Class F).comp (det.comp (atPrime v).1)).prod θ.1
  let Y := (size.comp (atPrime v).1).ker.map J
  have : CompactSpace Y := isCompact_iff_compactSpace.1 <| by
    refine IsCompact.image (X := (Alg D K)ˣ) (IsOpenUnits.isOpenEmbedding_unitsVal.isCompact_iff.2 ?_) ((continuous_quot_mk.comp (continuous_unitNrd.comp (atPrime v).2)).prodMk θ.2)
    convert r.isCompact_norm_reducedNorm_le_one.of_isClosed_subset (isClosed_eq continuous_reducedNorm₃.norm continuous_const) fun _ => Eq.le
    exact Set.ext fun x => ⟨fun ⟨a, h, e⟩ => e ▸ (size_atPrime a).symm.trans h, fun h =>
      have u := isUnit_reducedNorm₂.1 (norm_ne_zero_iff.1 (ne_zero_of_eq_one h)).isUnit; ⟨u.unit, (size_atPrime _).trans h, rfl⟩⟩
  refine (SteinbergRankThree.Analysis.Standard.Density.exists_extension (Y := Y) ⟨(MonoidHom.fst ..).comp Y.subtype, continuous_subtype_val.fst⟩ ?_
    ⟨(MonoidHom.snd ..).comp Y.subtype, continuous_subtype_val.snd⟩).imp fun χ e a h => e ⟨_, a, h, rfl⟩
  rintro ⟨_, a, h : inorm (det (atPrime v a)) = 1, rfl⟩ k
  have one : (det (atPrime v a) : Class F) = 1 := by_contra fun n => have ⟨χ, n⟩ := Automorphic.Standard.exists_char (by simp [pos_mk, h]) n; n (k χ)
  obtain ⟨b, e : diag b = _⟩ := (QuotientGroup.eq_one_iff _).1 one
  rw [det_atPrime] at e
  have : b.1 = 1 := mixedEmbedding_injective F (by simpa only [diag_val, arch_algebraMap, arch_atFin, map_one] using congr(arch ($e).1))
  replace e := congr(ev v ($e).1).symm
  rw [diag_val, this, ev_atFin, map_one, map_one] at e
  exact Subtype.ext (Prod.ext one (closure_minimal (Abelianization.commutator_subset_ker θ.1) (isClosed_eq θ.2 continuous_const) (r.mem_closure e)))

theorem exists_invariant (r : Ramified D v) (θ : (Alg D K)ˣ →ₜ* Circle) : ∃ χ : Class F →ₜ* Circle, ∃ᶠ t : ℝ in cofinite,
    ∀ a, θ a * pull χ (det (atPrime v a)) * (size (atPrime v a) : ℂ) ^ (t * Complex.I) = 1 := by
  obtain ⟨χ, e⟩ := exists_global r θ⁻¹
  let ξ : _ →* Circle := θ.1 * χ.1.comp ((QuotientGroup.mk' _).comp (det.comp (atPrime v).1))
  obtain ⟨ϖ, u⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
  obtain ⟨b, k⟩ := r.reducedNorm_surjective ϖ
  lift b to (Alg D K)ˣ using isUnit_reducedNorm₂.1 (k ▸ ϖ.isUnit)
  have big : (1 : ℝ) < pnorm v := one_lt_two.trans_le (Automorphic.two_le_pnorm v)
  have log := (Real.log_pos big).ne'
  obtain ⟨y, val⟩ := Circle.exp_surjective (ξ b)
  refine ⟨χ, frequently_cofinite_iff_infinite.2 (Set.infinite_of_injective_forall_mem (f := fun i : ℤ => (y + i * (2 * Real.pi)) / Real.log (pnorm v))
    (fun _ _ => by simp [log, -Real.log_eq_zero]) fun i a => ?_)⟩
  obtain ⟨j, norm : ‖reducedNorm₂ a.1‖ = _⟩ := exists_norm_eq_zpow (unitReducedNorm a).ne_zero
  have : ξ (a * b ^ j) = 1 := mul_eq_one_iff_eq_inv'.2 <| e _ <| by
    simp only [map_mul, map_zpow, size_atPrime, k, norm, norm_eq_zpow u]; simp [zpow_ne_zero _ (one_pos.trans big).ne']
  rw [map_mul, map_zpow, ← val, ← Circle.periodic_exp.int_mul i] at this
  refine .trans (congrArg ((ξ a : ℂ) * ·) ?_) (congrArg Subtype.val this)
  generalize y + _ = y
  change _ = ((Circle.exp y ^ j : Circle) : ℂ)
  rw [Complex.cpow_def_of_ne_zero (mod_cast (size_pos _).ne'), ← Complex.ofReal_log (size_pos _).le, size_atPrime, norm, Real.log_zpow, Circle.coe_zpow, Circle.coe_exp,
    ← Complex.exp_int_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ log]
  simp [mul_assoc]

end SteinbergForms.Actual
