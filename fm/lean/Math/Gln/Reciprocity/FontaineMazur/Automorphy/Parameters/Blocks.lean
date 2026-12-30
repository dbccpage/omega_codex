import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Places

noncomputable section

open NumberField IsDedekindDomain Filter Topology MeasureTheory FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Parameters

variable {p : Nat.Primes} {j : ℕ} {g : (chosen p).group} {P : Parameter chosen} {φ : TotallyRealAndCMFunctoriality.Fam rationals}
  {b : Block (chosen p)} {a : WeilDeligneTheory.IrrF (pointAt p) × ℝ}

theorem prod_one_sub_eq {Z Z' : Multiset ℂ} (h : ∀ j > (0 : ℕ), (Z.map (· ^ j)).sum = (Z'.map (· ^ j)).sum) (z : ℂ) :
    (Z.map fun α => 1 - α * z).prod = (Z'.map fun α => 1 - α * z).prod := by
  have : Z + .replicate Z'.card 0 = Z' + .replicate Z.card 0 := Character.Linear.eq_of_powerSums fun j => by
    rcases j.eq_zero_or_pos with rfl | pos
    · simp [add_comm]
    · simp [h j pos, pos.ne']
  simpa using congrArg (fun Z : Multiset ℂ => (Z.map fun α => 1 - α * z).prod) this

theorem exists_isBlockOf (a : WeilDeligneTheory.IrrF (pointAt p) × ℝ) : ∃ b, IsBlockOf b a := by
  obtain ⟨n, ρ, N, t, fin, one, eq⟩ := WeilDeligneTheory.character_decomposition.art _ a.1.1
  let rep := ρ.comp (Subgroup.inclusion (group_eq p).ge)
  have trace {j g} (deg : HasDegree j g) : a.1.1.1 g.val = (rep g).trace * (((p : ℕ) : ℂ) ^ (-(t * Complex.I))) ^ j := by
    rw [eq, Pi.mul_apply, nrm_eq deg, WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos (hasDegree_iff_deg.1 deg).1, inv_one, one_mul, mul_one, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃,
      dif_pos ((group_eq p).ge g.2)]
    rfl
  have : NeZero n := ⟨by
    rintro rfl
    obtain ⟨m, τ, -, irr, -, e⟩ := a.1.1.2
    simpa [e, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, irr.1.ne', show (⟨1, one_mem _⟩ : (pointAt p).W) = 1 from rfl] using trace hasDegree_one⟩
  exact ⟨⟨Fin n, rep, ((N.fixingSubgroup_isOpen.preimage continuous_subtype_val).eventually_mem N.fixingSubgroup.one_mem).mono
    fun g h => one _ h, ⟨a.2, t⟩, a.1.2⟩, rfl, rfl, trace⟩

theorem exists_writes (φ : TotallyRealAndCMFunctoriality.Fam rationals) : ∃ P, Writes P φ := by
  choose b h using @exists_isBlockOf
  exact ⟨⟨fun p => (φ.fin (placeAt p)).map (b (p := p)), _⟩, fun p => Multiset.rel_map_left.2 (Multiset.rel_refl_of_refl_on fun a _ => h a), rfl⟩

theorem apply_of_unr {θ : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (pointAt p).k (pointAt p).P} (unr : WeilDeligneTheory.IsUnramifiedIrreducible θ) (deg : HasDegree j g) :
    θ.1 g.val = θ.1 (WeilDeligneTheory.Phi (pointAt p).k (pointAt p).P) ^ j := by
  rw [unr.val WeilDeligneTheory.weil _ (hasDegree_iff_deg.1 deg).1, (hasDegree_iff_deg.1 deg).2, neg_neg, zpow_natCast]

namespace IsBlockOf

variable (h : IsBlockOf b a)
include h

theorem apply_one : a.1.1.1 1 = Fintype.card b.ι := by simpa using h.trace hasDegree_one

theorem mul_pow_eq (deg : HasDegree j g) (s : ℂ) :
    (b.rep g).trace * (((p : ℕ) : ℂ) ^ (-(b.shift + s))) ^ j = a.1.1.1 g.val * (((p : ℕ) : ℂ) ^ (-(a.2 + s))) ^ j := by
  rw [h.trace deg, mul_assoc, ← mul_pow, ← Complex.cpow_add _ _ (Block.cast_ne_zero p), ← h.shift]
  congr 3; linear_combination Complex.re_add_im b.shift

theorem mul_scale (deg : HasDegree j g) (m : ℕ) :
    (b.rep g).trace * b.scale m ^ j = a.1.1.1 g.val * (((p : ℕ) : ℂ) ^ (-(a.2 + a.1.2 / 2 - m : ℂ))) ^ j := by
  rw [add_sub_assoc, ← h.mul_pow_eq deg, Block.scale, h.power]
  congr 3; ring

theorem integral_eq_zero (ram : ¬WeilDeligneTheory.IsUnramifiedIrreducible a.1.1) (j : ℕ) : ∫ g, (b.rep g).trace ∂(chosen p).measure j = 0 := by
  obtain ⟨N₀, fin, mean⟩ := a.1.1.avg WeilDeligneTheory.weil
  obtain ⟨N, fin, normal, le, -⟩ := WeilDeligneTheory.exists_normal_gal_le_gal fin fin
  have := WeilDeligneTheory.gal_fi fin
  obtain ⟨T, _, r, reps⟩ := WeilDeligneTheory.exists_reps (WeilDeligneTheory.LocalInertiaGroup (pointAt p).k (pointAt p).P) (CharactersWithLocalConditions.Gal N) inferInstance
  have : Nonempty T := (reps.ex 1 (one_mem _)).nonempty
  let ι (t : T) : (chosen p).group := ⟨r t, (group_eq p).le ((WeilDeligneTheory.weil.le _).2 ((WeilDeligneTheory.weil.le _).1 (reps.mem t)))⟩
  have deg (t) : HasDegree 0 (ι t) := hasDegree_zero_iff.2 (reps.mem t)
  have zero : ∫ g, ∑ t, (b.rep (ι t * g)).trace ∂(chosen p).measure j = 0 := by
    refine (PrimeAbove.integral_congr fun g k => ?_).trans (integral_zero _ ℂ)
    refine (mul_eq_zero_iff_right (b := (((p : ℕ) : ℂ) ^ (-(b.shift.im * Complex.I))) ^ j) (by simp [p.2.ne_zero])).1
      (Eq.trans ?_ (((mean N normal le).2 T r reps g.val (hasDegree_iff_deg.1 k).1).trans (if_neg ram)))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, Matrix.trace_mul_comm, ← map_mul]; exact (h.trace (k.mul (deg t))).symm
  rw [integral_finsetSum _ fun t _ => by simpa only [map_mul] using b.integrable (fun A => (b.rep (ι t) * A).trace) j] at zero
  simp only [PrimeAbove.integral_mul_left (deg _) j fun g => (b.rep g).trace] at zero
  simpa using zero

theorem unr_iff : (∀ g, HasDegree 0 g → b.rep g = 1) ↔ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := by
  refine ⟨fun one => by_contra fun ram => ?_, fun unr g deg => ?_⟩
  · simpa using (PrimeAbove.integral_congr fun g deg => congrArg Matrix.trace (one g deg)).symm.trans (h.integral_eq_zero ram 0)
  have : Subsingleton b.ι := Fintype.card_le_one_iff_subsingleton.1 (Nat.cast_eq_one.1 (h.apply_one.symm.trans (unr 1 (one_mem _)))).le
  ext x y
  obtain rfl := Subsingleton.elim x y
  simpa [Matrix.trace, Fintype.sum_subsingleton _ x] using (h.trace deg).symm.trans (apply_of_unr unr deg)

theorem factor_eq (s : ℂ) : (b.roots.map fun α => 1 - α * ((p : ℕ) : ℂ) ^ (-s)).prod = (WeilDeligneTheory.locOf (pointAt p)).Linv a.1 (s + a.2) := by
  simp only [WeilDeligneTheory.locOf, q_pointAt]
  split_ifs with unr
  · rw [prod_one_sub_eq (Z' := {a.1.1.1 (WeilDeligneTheory.Phi (pointAt p).k (pointAt p).P) * ((p : ℕ) : ℂ) ^ (-(a.2 + a.1.2 / 2 : ℂ))}) fun j pos => ?_]
    · rw [Multiset.map_singleton, Multiset.prod_singleton, mul_assoc, ← Complex.cpow_add _ _ (Block.cast_ne_zero p)]
      congr 3; ring
    rw [b.powerSum_eq pos, mul_comm, ← integral_mul_const]
    refine integral_eq_const (((chosen p).ae_degree j).mono fun g deg => ?_)
    simp only [h.mul_scale deg, apply_of_unr unr deg, Multiset.map_singleton, Multiset.sum_singleton, mul_pow, Nat.cast_zero, sub_zero]
  · exact prod_one_sub_eq (Z' := 0) (fun j pos => by simp [b.powerSum_eq pos, h.integral_eq_zero unr]) _

end IsBlockOf

theorem realBlock_re (a : SymmetricPowerDeduction.RI × ℝ) : (realBlock a).2.re = a.2 := by rcases a with ⟨_ | _, _⟩ <;> simp [realBlock]

namespace Writes

variable (h : Writes P φ)
include h

theorem map_eq {X : Type} {f : Block (chosen p) → X} {f' : WeilDeligneTheory.IrrF (pointAt p) × ℝ → X} (eq : ∀ b a, IsBlockOf b a → f b = f' a) :
    (P.finite p).map f = (φ.fin (placeAt p)).map f' :=
  Multiset.rel_eq.1 (Multiset.rel_map.2 ((h.finite p).mono fun b _ a _ => eq b a))

theorem forall_iff {A : Block (chosen p) → Prop} {A' : WeilDeligneTheory.IrrF (pointAt p) × ℝ → Prop} (iff : ∀ b a, IsBlockOf b a → (A b ↔ A' a)) :
    (∀ b ∈ P.finite p, A b) ↔ ∀ a ∈ φ.fin (placeAt p), A' a :=
  (Multiset.forall_mem_map_iff (p := id) (f := A)).symm.trans
    (h.map_eq (fun b a k => propext (iff b a k)) ▸ Multiset.forall_mem_map_iff)

theorem trace_eq (deg : HasDegree j g) : P.trace p j g = WeilDeligneTheory.chP (pointAt p) (φ.fin (placeAt p)) g.val := by
  rw [WeilDeligneTheory.chP, Pi.multiset_sum_apply, Multiset.map_map]
  refine congrArg Multiset.sum (h.map_eq fun b a k => ?_)
  change _ = a.1.1.1 g.val * WeilDeligneTheory.seg (pointAt p) a.1.2 a.2 g.val
  simp only [Block.traceOn, min_self, Finset.mul_sum, k.mul_scale deg, k.power, WeilDeligneTheory.seg, Finset.sum_apply, nrm_eq deg]

theorem sum_rank (p : Nat.Primes) : ((P.finite p).map (·.rank)).sum = parameterDim (φ.fin (placeAt p)) :=
  congrArg Multiset.sum <| h.map_eq fun b a k => by
    change _ = ⌊(a.1.1.1 1).re⌋₊ * (a.1.2 + 1)
    simp [Block.rank, k.apply_one, k.power]

theorem rank_eq : P.rank = parameterDim (l := WeilDeligneTheory.locR) (φ.re realPlace) := by
  rw [Parameter.rank, Parameter.angles, h.real, Multiset.card_bind, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl <| by rintro ⟨_ | _, _⟩ - <;> rfl)

theorem isUnramified_iff : P.IsUnramified p ↔ Unr (φ.fin (placeAt p)) :=
  h.forall_iff fun _ _ k => and_congr (by rw [k.power]) k.unr_iff

theorem trace_of_unr (unr : Unr (φ.fin (placeAt p))) (deg : HasDegree j g) :
    P.trace p j g = ((sat (φ.fin (placeAt p))).map (· ^ j)).sum := by
  rw [h.trace_eq deg, WeilDeligneTheory.chP, Pi.multiset_sum_apply, sat, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun (a : WeilDeligneTheory.IrrF (pointAt p) × ℝ) mem => ?_)
  obtain ⟨zero, unr⟩ : a.1.2 = 0 ∧ WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 := unr a mem
  change a.1.1.1 g.val * WeilDeligneTheory.seg (pointAt p) a.1.2 a.2 g.val = (a.1.1.1 (WeilDeligneTheory.Phi _ _) * (((pointAt p).q : ℝ) : ℂ) ^ (-(a.2 : ℂ))) ^ j
  simp [zero, WeilDeligneTheory.seg, nrm_eq deg, apply_of_unr unr deg, q_pointAt, mul_pow]

theorem factor_eq (p : Nat.Primes) (s : ℂ) : Parameter.Factors.factor P p s = ParameterLFactorInv (φ.fin (placeAt p)) s := by
  rw [Parameter.Factors.factor, Parameter.roots, Multiset.map_bind, Multiset.prod_bind]
  exact congrArg Multiset.prod (h.map_eq fun _ _ k => k.factor_eq s)

theorem gamma_eq (s : ℂ) : (P.gamma.map fun μ => Complex.Gammaℝ (s + μ)).prod = (ParameterLFactorInv (l := WeilDeligneTheory.locR) (φ.re realPlace) s)⁻¹ := by
  change _ = ((φ.re realPlace).map fun a => a.1.RealWeilLFactorInv (s + a.2)).prod⁻¹
  rw [Parameter.gamma, h.real, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, ← Multiset.prod_map_inv]
  refine congrArg Multiset.prod (Multiset.map_congr rfl ?_)
  rintro ⟨⟨_ | _, t⟩ | ⟨k, t⟩, x⟩ - <;>
    simp [realBlock, RealType.gamma, SymmetricPowerDeduction.RI.RealWeilLFactorInv, ← Complex.Gammaℝ_mul_Gammaℝ_add_one] <;> ring_nf

theorem isBounded (fin : ∀ v, IsTemperedParameter₂ (φ.fin v)) (re : ∀ a ∈ φ.re realPlace, a.2 = 0)
    (dim : ∀ v, parameterDim (φ.fin v) = parameterDim (l := WeilDeligneTheory.locR) (φ.re realPlace)) (unr : ∀ᶠ v in cofinite, Unr (φ.fin v)) : P.IsBounded (1 / 2) := by
  have fin (p) : ∀ b ∈ P.finite p, b.shift.re = 0 := (h.forall_iff (A' := (·.2 = 0)) fun _ _ k => by rw [k.shift]).2 (fin _)
  have re : ∀ a ∈ P.real, a.2.re = 0 := h.real ▸ Multiset.forall_mem_map_iff.2 fun a mem => (realBlock_re a).trans (re a mem)
  have mirror {z : ℂ} (e : z.re = 0) : -starRingEnd ℂ z = z := Complex.ext (by simp [e]) (by simp)
  exact ⟨fun p => by rw [h.sum_rank, dim, h.rank_eq], (placeAt_bijective.1.tendsto_cofinite.eventually unr).mono fun _ => h.isUnramified_iff.2,
    fun p => (Multiset.map_congr rfl fun b mem => by rw [Block.mirror, mirror (fin p b mem)]).trans (Multiset.map_id' _),
    (Multiset.map_congr rfl fun a mem => by rw [mirror (re a mem)]).trans (Multiset.map_id' _),
    fun p b mem => by simp [fin p b mem], fun a mem => by simp [re a mem]⟩

end Writes

end FontaineMazurTheory.Automorphy.Parameters
