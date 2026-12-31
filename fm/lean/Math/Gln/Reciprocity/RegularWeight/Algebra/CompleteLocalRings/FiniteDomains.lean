import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
section

open IsLocalRing Polynomial

namespace FramedDeformation.FiniteDomainLocalComplete

section gen
variable {S C : Type} [CommRing S] [CommRing C]

theorem idem [IsDomain C] (J : Ideal C) [HenselianRing C J] (c : C) (h : c * c - c ∈ J) :
    c ∈ J ∨ c - 1 ∈ J := by
  have hm : ((X : C[X]) ^ 2 - X).Monic := monic_X_pow_sub (n := 2) (by rw [degree_X]; norm_num)
  have he : ((X : C[X]) ^ 2 - X).eval c = c * c - c := by simp [pow_two]
  have hd : ((X : C[X]) ^ 2 - X).derivative.eval c = 2 * c - 1 := by
    simp
    exact Or.inl one_add_one_eq_two
  have hu : IsUnit (Ideal.Quotient.mk J (2 * c - 1)) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk J (2 * c - 1)) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J)]
    refine Ideal.Quotient.eq.2 ?_
    have := J.mul_mem_left 4 h
    convert this using 1
    ring
  obtain ⟨a, h1, h2⟩ := HenselianRing.is_henselian (I := J) _ hm c (he ▸ h) (hd ▸ hu)
  have h3 : a * (a - 1) = 0 := by
    have : ((X : C[X]) ^ 2 - X).eval a = 0 := h1
    simp only [eval_sub, eval_pow, eval_X] at this
    linear_combination this
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left
    subst h4
    simpa using J.neg_mem h2
  · right
    obtain rfl : a = 1 := sub_eq_zero.1 h4
    simpa using J.neg_mem h2

theorem nil_unit (J : Ideal C) [IsDomain C] [HenselianRing C J] [IsArtinianRing (C ⧸ J)] (x : C) :
    IsUnit x ∨ ∃ n : ℕ, x ^ n ∈ J := by
  obtain ⟨n, b, h⟩ := IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk J x) (1 : C ⧸ J)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at h
  set a := Ideal.Quotient.mk J x with ha
  set b := Ideal.Quotient.mk J y with hb
  have h1 : ∀ k : ℕ, a ^ n = a ^ (n + k) * b ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih]
      calc a ^ (n + k) * b ^ k = a ^ k * a ^ n * b ^ k := by ring
        _ = a ^ k * (a ^ (n + 1) * b) * b ^ k := by rw [← h]
        _ = _ := by ring
  have h2 : (a ^ n * b ^ n) * (a ^ n * b ^ n) = a ^ n * b ^ n := by
    conv_rhs => rw [h1 n]
    ring
  have h3 : (x ^ n * y ^ n) * (x ^ n * y ^ n) - x ^ n * y ^ n ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    simpa only [map_mul, map_pow] using h2
  rcases idem J _ h3 with h4 | h4
  · right
    refine ⟨n, ?_⟩
    have h5 : a ^ n * b ^ n = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.2 h4
      simpa only [map_mul, map_pow] using this
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← ha, h1 n]
    calc a ^ (n + n) * b ^ n = a ^ n * (a ^ n * b ^ n) := by ring
      _ = 0 := by rw [h5, mul_zero]
  · left
    have h5 : a ^ n * b ^ n = 1 := by
      have := (Ideal.Quotient.eq_zero_iff_mem.2 h4)
      simpa only [map_sub, map_mul, map_pow, map_one, sub_eq_zero] using this
    have h6 : x * (x ^ n * y ^ (n + 1)) - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      simp only [map_mul, map_pow, ← ha, ← hb]
      rw [← h5]
      conv_rhs => rw [← h]
      ring
    have h7 := Ideal.mem_jacobson_bot.1 (HenselianRing.jac h6) 1
    rw [mul_one, sub_add_cancel] at h7
    exact isUnit_of_mul_isUnit_left h7

theorem adic_map [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Algebra S C] [Module.Finite S C] :
    IsAdicComplete ((maximalIdeal S).map (algebraMap S C)) C := by
  have : IsPrecomplete (maximalIdeal S) C := LocalLiftingRing.A.prec_fin _
  have : IsHausdorff (maximalIdeal S) C := IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal _).ne_top
  have : IsAdicComplete (maximalIdeal S) C := {}
  exact (IsAdicComplete.map_algebraMap_iff _ _).2 this

theorem isArtinianRing_quotient_map_maximalIdeal₂ [IsLocalRing S] [Algebra S C] [Module.Finite S C] :
    IsArtinianRing (C ⧸ (maximalIdeal S).map (algebraMap S C)) := by
  let := Ideal.Quotient.field (maximalIdeal S)
  have : Module.Finite (S ⧸ maximalIdeal S) (C ⧸ (maximalIdeal S).map (algebraMap S C)) :=
    Module.Finite.of_restrictScalars_finite S _ _
  exact IsArtinianRing.of_finite (S ⧸ maximalIdeal S) _

theorem local_hom {O : Type} [CommRing O] [IsLocalRing S] [IsLocalRing O] (w : S →+* O)
    (hw : Function.Surjective w) (s : S) (hs : s ∈ maximalIdeal S) : w s ∈ maximalIdeal O := by
  by_contra h
  have h1 : IsUnit (w s) := by simpa [mem_maximalIdeal, mem_nonunits_iff] using h
  obtain ⟨v, hv⟩ := h1.exists_right_inv
  obtain ⟨t, rfl⟩ := hw v
  have h2 : IsUnit (1 - s * t) := isUnit_one_sub_self_of_mem_nonunits _
    ((maximalIdeal S).mul_mem_right t hs)
  have h3 := h2.map w
  rw [map_sub, map_one, map_mul, hv, sub_self] at h3
  exact not_isUnit_zero h3

theorem dim_eq [Algebra S C] [Algebra.IsIntegral S C] (hi : Function.Injective (algebraMap S C)) :
    ringKrullDim C = ringKrullDim S := by
  refine le_antisymm PolarisedDeformation.ca1.dim_int ?_
  refine iSup_le fun l => ?_
  have hp := l.head.isPrime
  obtain ⟨P, -, h1, h2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal C)
    fun s hs => by
      have h3 : algebraMap S C s = 0 := by simpa using hs
      rw [hi (h3.trans (map_zero _).symm)]
      exact Ideal.zero_mem _
  have : P.LiesOver l.head.asIdeal := ⟨h2.symm⟩
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

section pt
variable {O : Type} [CommRing O] [IsLocalRing O] [IsDomain C] [IsNoetherianRing S] [IsLocalRing S]
  [IsAdicComplete (maximalIdeal S) S] [Algebra S C] [Module.Finite S C]

theorem unit_iff (z : C →+* O) (hz : ∀ s ∈ maximalIdeal S, z (algebraMap S C s) ∈ maximalIdeal O)
    (x : C) : IsUnit x ↔ z x ∉ maximalIdeal O := by
  have := adic_map (S := S) (C := C)
  have := isArtinianRing_quotient_map_maximalIdeal₂ (S := S) (C := C)
  refine ⟨fun h h1 => h1 (h.map z), fun h => ?_⟩
  rcases nil_unit ((maximalIdeal S).map (algebraMap S C)) x with h1 | ⟨n, h1⟩
  · exact h1
  · refine absurd ?_ h
    have h2 : (maximalIdeal S).map (algebraMap S C) ≤ (maximalIdeal O).comap z :=
      Ideal.map_le_iff_le_comap.2 hz
    have h3 := h2 h1
    rw [Ideal.mem_comap, map_pow] at h3
    exact (maximalIdeal.isMaximal O).isPrime.mem_of_pow_mem n h3

theorem local_of (z : C →+* O)
    (hz : ∀ s ∈ maximalIdeal S, z (algebraMap S C s) ∈ maximalIdeal O) : IsLocalRing C :=
  .of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, unit_iff z hz, not_not] at *
    rw [map_add]
    exact add_mem ha hb

theorem mem_max_iff [IsLocalRing C] (z : C →+* O)
    (hz : ∀ s ∈ maximalIdeal S, z (algebraMap S C s) ∈ maximalIdeal O) (x : C) :
    x ∈ maximalIdeal C ↔ z x ∈ maximalIdeal O := by
  rw [mem_maximalIdeal, mem_nonunits_iff, unit_iff z hz, not_not]

theorem complete_of [IsLocalRing C] (z : C →+* O)
    (hz : ∀ s ∈ maximalIdeal S, z (algebraMap S C s) ∈ maximalIdeal O) :
    IsAdicComplete (maximalIdeal C) C := by
  have := adic_map (S := S) (C := C)
  have := isArtinianRing_quotient_map_maximalIdeal₂ (S := S) (C := C)
  have : IsNoetherianRing C := isNoetherian_of_tower S inferInstance
  set J := (maximalIdeal S).map (algebraMap S C) with hJ
  have hle : J ≤ maximalIdeal C := Ideal.map_le_iff_le_comap.2 fun s hs =>
    (mem_max_iff z hz _).2 (hz s hs)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal C) (J := J)
    (fun x hx => by
      rcases nil_unit J x with h1 | ⟨n, h1⟩
      · exact absurd h1 hx
      · exact ⟨n, h1⟩) (Ideal.fg_of_isNoetherianRing _)
  have : IsPrecomplete (maximalIdeal C) C :=
    LocalLiftingRing.prec_cof (J := J) k ((Ideal.pow_le_pow_right k.le_succ).trans hk) hle
  have : IsHausdorff (maximalIdeal C) C :=
    IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal _).ne_top
  exact {}

end pt

end gen

end FramedDeformation.FiniteDomainLocalComplete
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.FiniteDomainLocalComplete

namespace FramedDeformation.DilatationStatements

theorem finiteLocalCNL_holds : FramedDeformation.DilatationStatements.FiniteDomainIsCompleteLocal := fun l _ E e C _ _ _ ψ z fd hi hf => by
  have : IsNoetherianRing (PS E e) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin e)).noeth
  have : IsLocalRing (PS E e) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin e)).lr
  have : IsAdicComplete (maximalIdeal (PS E e)) (PS E e) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin e)).complete
  let := (ψ : PS E e →+* C).toAlgebra
  have hal : algebraMap (PS E e) C = (ψ : PS E e →+* C) := rfl
  have : Module.Finite (PS E e) C := hf
  have hw : Function.Surjective ((z : C →+* OE E).comp (ψ : PS E e →+* C)) := fun o =>
    ⟨algebraMap _ _ o, by simp⟩
  have hz : ∀ s ∈ maximalIdeal (PS E e), (z : C →+* OE E) (algebraMap (PS E e) C s) ∈
      maximalIdeal (OE E) := fun s hs => local_hom _ hw s hs
  have : IsLocalRing C := local_of (z : C →+* OE E) hz
  have : IsNoetherianRing C := isNoetherian_of_tower (PS E e) inferInstance
  have hc := complete_of (z : C →+* OE E) hz
  let B : CompleteNoetherianLocalAlgebra E :=
    { R := C
      complete := hc
      lam := fun o ho => (mem_max_iff (z : C →+* OE E) hz _).2 (by
        simpa using LocalLiftingRing.mem_lam.2 ho)
      res := fun r => ⟨z r, (mem_max_iff (z : C →+* OE E) hz _).2 (by simp)⟩ }
  refine ⟨B, AlgEquiv.refl, ?_⟩
  have h1 : ringKrullDim C = ringKrullDim (PS E e) := dim_eq (S := PS E e) hi
  have h2 : quotientKrullDim B ⊥ = ringKrullDim C := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot C)
  rw [h2, h1, PolarisedDeformation.ca1.ringKrullDim_powerSeries_eq fd]

end FramedDeformation.DilatationStatements

end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃)

noncomputable section
namespace FramedDeformation.IwahoriTameCharacter

section chr
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {M : ℕ} {u : (Fv v)ˣ} {a : ℂ}

def Rep (u : (Fv v)ˣ) (M : ℕ) (x : Fv v) (e : ℕ) : Prop :=
  ∃ z : Fv v, Valued.v z = 1 ∧ Valued.v (x - (u : Fv v) ^ e * z ^ M) < 1

def Adm (u : (Fv v)ˣ) (M : ℕ) (a : ℂ) : Prop :=
  ∀ (d : ℕ) (z : Fv v), Valued.v z = 1 → Valued.v ((u : Fv v) ^ d - z ^ M) < 1 → a ^ d = 1

def chi (u : (Fv v)ˣ) (M : ℕ) (a : ℂ) (x : Fv v) : ℂ :=
  if h : ∃ e, Rep u M x e then a ^ Classical.choose h else 1

theorem unit_ne {z : Fv v} (hz : Valued.v z = 1) : z ≠ 0 := fun h => by
  rw [h, map_zero] at hz; exact zero_ne_one hz

theorem one_side (hu : Valued.v (u : Fv v) = 1) (ha : Adm u M a) {x : Fv v} {e d : ℕ}
    (h : Rep u M x e) (h' : Rep u M x (e + d)) : a ^ d = 1 := by
  obtain ⟨z, hz, hx⟩ := h
  obtain ⟨z', hz', hx'⟩ := h'
  have hz0 := unit_ne hz'
  have hu0 : (u : Fv v) ≠ 0 := u.ne_zero
  refine ha d (z * z'⁻¹) (by rw [map_mul, map_inv₀, hz, hz', inv_one, mul_one]) ?_
  have e1 : (u : Fv v) ^ d - (z * z'⁻¹) ^ M =
      ((x - (u : Fv v) ^ e * z ^ M) - (x - (u : Fv v) ^ (e + d) * z' ^ M)) * (((u : Fv v) ^ e)⁻¹ * (z' ^ M)⁻¹) := by
    rw [mul_pow, inv_pow]
    field_simp
    ring
  rw [e1]
  refine NormFunctor.PowerSubgroupFixedVectors.valued_mul_lt_one_of_lt_one_of_le_one ?_ (le_of_eq ?_)
  · rw [sub_eq_add_neg]; exact NormFunctor.PowerSubgroupFixedVectors.valued_add_lt_one₂ hx (by rw [Valuation.map_neg]; exact hx')
  · rw [map_mul, map_inv₀, map_inv₀, map_pow, map_pow, hu, hz']; simp

theorem rep_uniq (hu : Valued.v (u : Fv v) = 1) (ha : Adm u M a) {x : Fv v} {e e' : ℕ}
    (h : Rep u M x e) (h' : Rep u M x e') : a ^ e = a ^ e' := by
  rcases le_total e e' with hl | hl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [pow_add, one_side hu ha h h', mul_one]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [pow_add, one_side hu ha h' h, mul_one]

theorem chi_eq (hu : Valued.v (u : Fv v) = 1) (ha : Adm u M a) {x : Fv v} {e : ℕ} (h : Rep u M x e) :
    chi u M a x = a ^ e := by
  have hx : ∃ e, Rep u M x e := ⟨e, h⟩
  rw [chi, dif_pos hx]
  exact rep_uniq hu ha (Classical.choose_spec hx) h

theorem rep_zero {x : Fv v} (h : Valued.v (x - 1) < 1) : Rep u M x 0 :=
  ⟨1, by simp, by simpa using h⟩

theorem rep_pow (e : ℕ) : Rep u M ((u : Fv v) ^ e) e := ⟨1, by simp, by simp⟩

theorem rep_mul (hu : Valued.v (u : Fv v) = 1) {x y : Fv v} {e f : ℕ} (hy : Valued.v y = 1)
    (h : Rep u M x e) (h' : Rep u M y f) : Rep u M (x * y) (e + f) := by
  obtain ⟨z, hz, hx⟩ := h
  obtain ⟨z', hz', hy'⟩ := h'
  refine ⟨z * z', by rw [map_mul, hz, hz', one_mul], ?_⟩
  have e1 : x * y - (u : Fv v) ^ (e + f) * (z * z') ^ M =
      (x - (u : Fv v) ^ e * z ^ M) * y + ((u : Fv v) ^ e * z ^ M) * (y - (u : Fv v) ^ f * z' ^ M) := by
    rw [pow_add, mul_pow]; ring
  rw [e1]
  refine NormFunctor.PowerSubgroupFixedVectors.valued_add_lt_one₂ (NormFunctor.PowerSubgroupFixedVectors.valued_mul_lt_one_of_lt_one_of_le_one hx (le_of_eq hy)) (NormFunctor.PowerSubgroupFixedVectors.valued_mul_lt_one_of_le_one_of_lt_one (le_of_eq ?_) hy')
  rw [map_mul, map_pow, map_pow, hu, hz, one_pow, one_pow, one_mul]

theorem chi_tame (hu : Valued.v (u : Fv v) = 1) (ha : Adm u M a)
    (hg : ∀ y : Fv v, Valued.v y = 1 → ∃ e, Rep u M y e) : TameTaylorWilesSystems.IsTameChar v (chi u M a) := by
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · rw [chi_eq hu ha (rep_zero (by simp)), pow_zero]
  · obtain ⟨e, he⟩ := hg x hx
    obtain ⟨f, hf⟩ := hg y hy
    rw [chi_eq hu ha (rep_mul hu hy he hf), chi_eq hu ha he, chi_eq hu ha hf, pow_add]
  · rw [chi_eq hu ha (rep_zero hx), pow_zero]

end chr
end FramedDeformation.IwahoriTameCharacter
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃)

noncomputable section
namespace FramedDeformation.IwahoriBorelCharacter
open FramedDeformation.IwahoriTameCharacter

section grp
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ} {u : (Fv v)ˣ}

theorem borelChar_eq_prod_diag (χ : Fin m → Fv v → ℂ) (g : Gv v m) :
    TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) χ g = ∏ j : Fin m, χ j (g.val j j) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  haveI : Subsingleton {i : Fin m // (fun i : Fin m => i.val) i = (j : ℕ)} :=
    ⟨fun p q => Subtype.ext (Fin.ext (p.2.trans q.2.symm))⟩
  rw [TameTaylorWilesSystems.blockDet, Matrix.det_eq_elem_of_subsingleton _ ⟨j, rfl⟩]
  rfl

theorem dpow_eq (j : Fin m) (d : ℕ) : NormFunctor.diagonalUnitAt u j ^ d = TameTaylorWilesSystems.ParahoricHeckeTheory.dg (Pi.mulSingle j (u ^ d)) := by
  rw [NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_eq_diagonal_mulSingle, ← map_pow, Pi.mulSingle_pow]

theorem dpow_val (j : Fin m) (d : ℕ) (i : Fin m) :
    (NormFunctor.diagonalUnitAt u j ^ d).val i i = ((Pi.mulSingle j (u ^ d) : Fin m → (Fv v)ˣ) i : Fv v) := by
  rw [dpow_eq, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, Matrix.diagonal_apply_eq]

theorem diU_pow_mem_iwahoriPowerSubgroup (hu : Valued.v (u : Fv v) = 1) (j : Fin m) {d : ℕ} {z : Fv v} (hz : Valued.v z = 1)
    (h : Valued.v ((u : Fv v) ^ d - z ^ M) < 1) : NormFunctor.diagonalUnitAt u j ^ d ∈ NormFunctor.IwahoriPowerSubgroup v m M := by
  refine NormFunctor.PowerSubgroupFixedVectors.mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨pow_mem (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori hu j) d, fun i => ?_⟩
  rw [dpow_val]
  by_cases hij : i = j
  · subst hij; refine ⟨z, hz, ?_⟩; simpa using h
  · refine ⟨1, by simp, ?_⟩; simp [Pi.mulSingle_eq_of_ne hij]

theorem pow_eig {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (Gv v m) Y) {g : Gv v m}
    {c : ℂ} {y : Y} (h : ρ g y = c • y) (d : ℕ) : ρ (g ^ d) y = c ^ d • y := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

theorem apply_eq_self_of_mem_iwahoriPower_isotypic {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ (Gv v m) Y} {y : Y}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ (NormFunctor.IwahoriPowerSubgroup v m M) 1) {g : Gv v m} (hg : g ∈ NormFunctor.IwahoriPowerSubgroup v m M) : ρ g y = y := by
  have := (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso ρ).1 hy g hg
  simpa using this

theorem adm_of {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (Gv v m) Y)
    (hu : Valued.v (u : Fv v) = 1) (j : Fin m) {c : ℂ} {y : Y} (hy0 : y ≠ 0)
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ (NormFunctor.IwahoriPowerSubgroup v m M) 1) (he : ρ (NormFunctor.diagonalUnitAt u j) y = c • y) : Adm u M c := by
  intro d z hz h
  have h1 := apply_eq_self_of_mem_iwahoriPower_isotypic hy (diU_pow_mem_iwahoriPowerSubgroup hu j hz h)
  rw [pow_eig ρ he d] at h1
  have h2 : (c ^ d - 1) • y = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 hy0

variable {a : Fin m → ℂ}

theorem borelChar_chi_eq_one_of_mem_iwahoriPower (hu : Valued.v (u : Fv v) = 1) (ha : ∀ j, Adm u M (a j)) {g : Gv v m}
    (hg : g ∈ NormFunctor.IwahoriPowerSubgroup v m M) : TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) g = 1 := by
  rw [borelChar_eq_prod_diag]
  refine Finset.prod_eq_one fun j _ => ?_
  obtain ⟨z, hz, h⟩ := (NormFunctor.PowerSubgroupFixedVectors.mem_iwahoriPowerSubgroup_iff_isDiagonalPower.1 hg).2 j
  rw [chi_eq hu (ha j) (e := 0) ⟨z, hz, by simpa using h⟩, pow_zero]

theorem borelChar_diagonalUnitAt_pow (hu : Valued.v (u : Fv v) = 1) (ha : ∀ j, Adm u M (a j)) (j : Fin m) (e : ℕ) :
    TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) (NormFunctor.diagonalUnitAt u j ^ e) = a j ^ e := by
  rw [borelChar_eq_prod_diag, Finset.prod_eq_single j]
  · rw [dpow_val, Pi.mulSingle_eq_same, Units.val_pow_eq_pow_val, chi_eq hu (ha j) (rep_pow e)]
  · intro i _ hij
    rw [dpow_val, Pi.mulSingle_eq_of_ne hij, Units.val_one,
      chi_eq hu (ha i) (e := 0) (rep_zero (by simp)), pow_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

end grp
end FramedDeformation.IwahoriBorelCharacter
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃)

noncomputable section
namespace FramedDeformation.IwahoriIsotypic
open FramedDeformation.IwahoriTameCharacter FramedDeformation.IwahoriBorelCharacter

section grp
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ} {u : (Fv v)ˣ}
  {a : Fin m → ℂ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (Gv v m) Y)

theorem borelChar_chi_conj_dia (hu : Valued.v (u : Fv v) = 1) (ha : ∀ j, Adm u M (a j))
    (hgen : ∀ y : Fv v, Valued.v y = 1 → ∃ e, Rep u M y e) :
    TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) 1 = 1 ∧
    (∀ x ∈ TameTaylorWilesSystems.Par v (fun i : Fin m => i.val), ∀ y ∈ TameTaylorWilesSystems.Par v (fun i : Fin m => i.val),
      TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) (x * y) =
        TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) x *
        TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) y) ∧
    ∀ (ϖ : (Fv v)ˣ) (n : Fin m → ℤ), ∀ x ∈ TameTaylorWilesSystems.Par v (fun i : Fin m => i.val),
      (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * x * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n ∈ TameTaylorWilesSystems.Par v (fun i : Fin m => i.val) →
      TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) ((TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * x * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) =
        TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) x :=
  (TameTaylorWilesSystems.finIdx F v m (fun i : Fin m => i.val) (fun i => i.val) 1).2.2 ℂ m (fun j => chi u M (a j))
    fun j => chi_tame hu (ha j) hgen

theorem valued_mulSingle_pow_inv (hu : Valued.v (u : Fv v) = 1) (j : Fin m) (e : ℕ) (i : Fin m) :
    Valued.v (((Pi.mulSingle j (u ^ e)⁻¹ : Fin m → (Fv v)ˣ) i : (Fv v)ˣ) : Fv v) = 1 := by
  rw [Pi.mulSingle_apply]; split_ifs <;> simp [hu]

theorem step (hu : Valued.v (u : Fv v) = 1) (ha : ∀ j, Adm u M (a j))
    (hgen : ∀ y : Fv v, Valued.v y = 1 → ∃ e, Rep u M y e) {y : Y}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ (NormFunctor.IwahoriPowerSubgroup v m M) 1) (he : ∀ j, ρ (NormFunctor.diagonalUnitAt u j) y = a j • y) (S : Finset (Fin m)) :
    ∀ g ∈ IwahoriSubgroup₃ v m, (∀ i ∉ S, ∃ z : Fv v, Valued.v z = 1 ∧ Valued.v (g.val i i - z ^ M) < 1) →
      ρ g y = TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)) g • y := by
  induction S using Finset.induction_on with
  | empty =>
    intro g hg h
    have hk : g ∈ NormFunctor.IwahoriPowerSubgroup v m M := NormFunctor.PowerSubgroupFixedVectors.mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨hg, fun i => h i (Finset.notMem_empty i)⟩
    rw [apply_eq_self_of_mem_iwahoriPower_isotypic hy hk, borelChar_chi_eq_one_of_mem_iwahoriPower hu ha hk, one_smul]
  | insert j S hj ih =>
    intro g hg h
    obtain ⟨e, z, hz, hze⟩ := hgen (g.val j j) (NormFunctor.PowerSubgroupFixedVectors.diag_one hg j)
    set D' : Gv v m := TameTaylorWilesSystems.ParahoricHeckeTheory.dg (Pi.mulSingle j (u ^ e)⁻¹) with hD'
    have hD'I : D' ∈ IwahoriSubgroup₃ v m := NormFunctor.IwahoriNormalityHecke.diagonal_units_mem_iwahori (valued_mulSingle_pow_inv hu j e)
    have hgg : g = NormFunctor.diagonalUnitAt u j ^ e * (D' * g) := by
      rw [← mul_assoc, dpow_eq, hD', ← map_mul, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one,
        map_one, one_mul]
    have hval : ∀ i, (D' * g).val i i =
        ((Pi.mulSingle j (u ^ e)⁻¹ : Fin m → (Fv v)ˣ) i : Fv v) * g.val i i := by
      intro i; rw [Units.val_mul, hD', TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, Matrix.diagonal_mul]
    have hDg : D' * g ∈ IwahoriSubgroup₃ v m := (IwahoriSubgroup₃ v m).mul_mem hD'I hg
    have h' := ih (D' * g) hDg (fun i hi => by
      rw [hval]
      by_cases hij : i = j
      · subst hij
        refine ⟨z, hz, ?_⟩
        rw [Pi.mulSingle_eq_same]
        have e1 : (((u ^ e)⁻¹ : (Fv v)ˣ) : Fv v) * g.val i i - z ^ M =
            (((u ^ e)⁻¹ : (Fv v)ˣ) : Fv v) * (g.val i i - (u : Fv v) ^ e * z ^ M) := by
          rw [mul_sub, ← mul_assoc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
            inv_mul_cancel₀ (pow_ne_zero _ u.ne_zero), one_mul]
        rw [e1]
        exact NormFunctor.PowerSubgroupFixedVectors.valued_mul_lt_one_of_le_one_of_lt_one (le_of_eq (by simp [hu])) hze
      · rw [Pi.mulSingle_eq_of_ne hij, Units.val_one, one_mul]
        exact h i (by simp [hij, hi]))
    have hm := (borelChar_chi_conj_dia hu ha hgen).2.1 _ (pow_mem (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori hu j) e) _ hDg
    rw [hgg, map_mul, Module.End.mul_apply, h', map_smul, pow_eig ρ (he j) e, smul_smul, hm,
      borelChar_diagonalUnitAt_pow hu ha j e, mul_comm]

theorem mem_iwahori_isotypic_of_eigen_diagonalUnitAt (hu : Valued.v (u : Fv v) = 1) (ha : ∀ j, Adm u M (a j))
    (hgen : ∀ y : Fv v, Valued.v y = 1 → ∃ e, Rep u M y e) {y : Y}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ (NormFunctor.IwahoriPowerSubgroup v m M) 1) (he : ∀ j, ρ (NormFunctor.diagonalUnitAt u j) y = a j • y) :
    y ∈ TameTaylorWilesSystems.Iso ρ (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))) :=
  (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso ρ).2 fun g hg => step ρ hu ha hgen hy he Finset.univ g hg fun i hi => absurd (Finset.mem_univ i) hi

end grp
end FramedDeformation.IwahoriIsotypic
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃)

noncomputable section
namespace FramedDeformation.IwahoriHeckeAgreement
open FramedDeformation.IwahoriTameCharacter FramedDeformation.IwahoriBorelCharacter FramedDeformation.IwahoriIsotypic

section grp
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ} {u : (Fv v)ˣ}
  {a : Fin m → ℂ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (Gv v m) Y)

theorem conj_dia_mem_iwahoriPowerSubgroup {ϖ : (Fv v)ˣ} {n : Fin m → ℤ} {g : Gv v m} (hg : g ∈ NormFunctor.IwahoriPowerSubgroup v m M)
    (h : (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * g * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n ∈ IwahoriSubgroup₃ v m) : (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * g * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n ∈ NormFunctor.IwahoriPowerSubgroup v m M :=
  NormFunctor.PowerSubgroupFixedVectors.mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨h, NormFunctor.PowerSubgroupFixedVectors.dp_congr (NormFunctor.PowerSubgroupFixedVectors.mem_iwahoriPowerSubgroup_iff_isDiagonalPower.1 hg).2 fun i => by
    rw [TameTaylorWilesSystems.IntegralUnitriangular₂.conj_val, sub_self, zpow_zero, Units.val_one, one_mul, sub_self, map_zero]
    exact zero_lt_one⟩

theorem mem_iwahoriPower_of_mem_unipotent {x : Gv v m} (hx : x ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v m))) : x ∈ NormFunctor.IwahoriPowerSubgroup v m M :=
  NormFunctor.PowerSubgroupFixedVectors.mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx hx, NormFunctor.PowerSubgroupFixedVectors.dp_congr NormFunctor.PowerSubgroupFixedVectors.dp_one fun i => by
    rw [hx.1.2.1 i, Units.val_one, Matrix.one_apply_eq, sub_self, map_zero]
    exact zero_lt_one⟩

theorem reps_iwahoriPowerSubgroup_of_reps_iwahori {ϖ : (Fv v)ˣ} {n : Fin m → ℤ} {X : Finset (Gv v m)} (hX : TameTaylorWilesSystems.IwahoriCharacters.Reps (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) X)
    (hN : ∀ x ∈ X, x ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v m))) : TameTaylorWilesSystems.IwahoriCharacters.Reps (NormFunctor.IwahoriPowerSubgroup v m M) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) X := by
  refine ⟨fun x hx => mem_iwahoriPower_of_mem_unipotent (hN x hx), fun g hg => ?_⟩
  obtain ⟨x, ⟨hxX, hx⟩, huq⟩ := hX.2 g (NormFunctor.PowerSubgroupFixedVectors.iwahoriPowerSubgroup_le hg)
  have hxg : x⁻¹ * g ∈ NormFunctor.IwahoriPowerSubgroup v m M := (NormFunctor.IwahoriPowerSubgroup v m M).mul_mem ((NormFunctor.IwahoriPowerSubgroup v m M).inv_mem (mem_iwahoriPower_of_mem_unipotent (hN x hxX))) hg
  refine ⟨x, ⟨hxX, conj_dia_mem_iwahoriPowerSubgroup hxg hx⟩, fun x' hx' => huq x' ⟨hx'.1, NormFunctor.PowerSubgroupFixedVectors.iwahoriPowerSubgroup_le hx'.2⟩⟩

theorem anti_first (k : ℕ) : Antitone (fun i : Fin m => if i ∈ TameTaylorWilesSystems.firstS m k then (1 : ℤ) else 0) := by
  intro i j hij
  simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (i : ℕ) ≤ j := hij
  split_ifs <;> omega

theorem heckeOp_iwahoriPower_eq_heckeOp_iwahori (hu : Valued.v (u : Fv v) = 1) (ha : ∀ j, Adm u M (a j))
    (hgen : ∀ y : Fv v, Valued.v y = 1 → ∃ e, Rep u M y e) {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {n : Fin m → ℤ}
    (hn : Antitone n) :
    (∀ z ∈ TameTaylorWilesSystems.Iso ρ (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))),
      TameTaylorWilesSystems.hkR ρ (IwahoriSubgroup₃ v m) (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) z ∈
        TameTaylorWilesSystems.Iso ρ (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j)))) ∧
    ∀ z ∈ TameTaylorWilesSystems.Iso ρ (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))),
      TameTaylorWilesSystems.hkR ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) 1 (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) z =
        TameTaylorWilesSystems.hkR ρ (IwahoriSubgroup₃ v m) (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) z := by
  obtain ⟨X, hX, hN⟩ := TameTaylorWilesSystems.DoubleCosetRepresentatives₅.reps_N TameTaylorWilesSystems.finIdx hϖ hn
  have hc := borelChar_chi_conj_dia hu ha hgen (M := M)
  have hI : TameTaylorWilesSystems.IwahoriCharacters.ChI (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))) := ⟨hc.1, hc.2.1⟩
  have hT : TameTaylorWilesSystems.IwahoriCharacters.ChT (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (fun j => chi u M (a j))) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) :=
    fun x hx hx' => hc.2.2 ϖ n x hx hx'
  refine ⟨fun z hz => TameTaylorWilesSystems.IwahoriCharacters.heckeOp_mem_isotypic ρ hI hT hX hz, fun z hz => ?_⟩
  have hz1 : z ∈ TameTaylorWilesSystems.Iso ρ (NormFunctor.IwahoriPowerSubgroup v m M) 1 := (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso ρ).2 fun k hk => by
    rw [(TameTaylorWilesSystems.IwahoriCharacters.mem_Iso ρ).1 hz k (NormFunctor.PowerSubgroupFixedVectors.iwahoriPowerSubgroup_le hk), borelChar_chi_eq_one_of_mem_iwahoriPower hu ha hk]; simp
  have hI1 : TameTaylorWilesSystems.IwahoriCharacters.ChI (NormFunctor.IwahoriPowerSubgroup v m M) (1 : Gv v m → ℂ) := ⟨rfl, fun _ _ _ _ => by simp⟩
  have hT1 : TameTaylorWilesSystems.IwahoriCharacters.ChT (NormFunctor.IwahoriPowerSubgroup v m M) (1 : Gv v m → ℂ) (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) := fun _ _ _ => rfl
  rw [TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps ρ hI1 hT1 (reps_iwahoriPowerSubgroup_of_reps_iwahori hX hN) hz1, TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps ρ hI hT hX hz]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxi : x⁻¹ ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v m)) := (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup).inv_mem (hN x hx)
  rw [TameTaylorWilesSystems.DoubleCosetRepresentatives₅.blockChar_eq_one_of_unitriangular (fun j => chi_tame hu (ha j) hgen) hxi.1]
  simp

theorem pow_agree {V : Type} [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V) (W : Submodule ℂ V)
    (hB : ∀ z ∈ W, B z ∈ W) (hAB : ∀ z ∈ W, A z = B z) (c : ℂ) (n : ℕ) :
    ∀ z ∈ W, ((A - c • 1) ^ n) z = ((B - c • 1) ^ n) z := by
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    have e : (A - c • 1) z = (B - c • 1) z := by simp [hAB z hz]
    have hm : (B - c • 1) z ∈ W := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact W.sub_mem (hB z hz) (W.smul_mem c hz)
    rw [e]; exact ih _ hm

end grp
end FramedDeformation.IwahoriHeckeAgreement
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace FramedDeformation.HeckeTermComparison

theorem mem_cap_iff_inv_mul_mul_mem {Γ : Type} [Group Γ] {V W : Subgroup Γ} {g : Γ} {x : V} :
    x ∈ TameTaylorWilesSystems.cap V W g ↔ g⁻¹ * x * g ∈ W := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [mul_assoc] using hy, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩

section cmp
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (ρ : Representation A (Gv v m) N)
  {K I : Subgroup (Gv v m)} (hKI : K ≤ I) (g : Gv v m)

def cm : K ⧸ TameTaylorWilesSystems.cap K K g → I ⧸ TameTaylorWilesSystems.cap I I g :=
  fun c => QuotientGroup.mk ⟨(c.out : Gv v m), hKI c.out.2⟩

theorem iso_iff {ψ : Gv v m → A} {f : N} : f ∈ TameTaylorWilesSystems.Iso ρ I ψ ↔ ∀ u ∈ I, ρ u f = ψ u • f := by
  simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero]

variable (hKc : ∀ k ∈ K, g⁻¹ * k * g ∈ I → g⁻¹ * k * g ∈ K)
  (hsp : ∀ u ∈ I, ∃ k ∈ K, k⁻¹ * u ∈ I ∧ g⁻¹ * (k⁻¹ * u) * g ∈ I)

include hKc in
theorem rel (x y : K) : ((⟨x, hKI x.2⟩ : I)⁻¹ * ⟨y, hKI y.2⟩ ∈ TameTaylorWilesSystems.cap I I g) ↔ x⁻¹ * y ∈ TameTaylorWilesSystems.cap K K g := by
  rw [mem_cap_iff_inv_mul_mul_mem, mem_cap_iff_inv_mul_mul_mem]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact ⟨fun h => hKc _ (K.mul_mem (K.inv_mem x.2) y.2) h, fun h => hKI h⟩

include hKc in
theorem cm_mk (x : K) : cm hKI g (QuotientGroup.mk x) = QuotientGroup.mk ⟨x, hKI x.2⟩ :=
  QuotientGroup.eq.mpr ((rel hKI g hKc _ _).mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x))))

include hKc hsp in
theorem cm_bij : Function.Bijective (cm hKI g) := by
  refine ⟨fun c1 c2 h => ?_, fun c' => ?_⟩
  · rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    exact QuotientGroup.eq.mpr ((rel hKI g hKc _ _).mp (QuotientGroup.eq.mp h))
  · induction c' using QuotientGroup.induction_on with
    | H u =>
      obtain ⟨k, hk, h1, h2⟩ := hsp u u.2
      refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
      rw [cm_mk hKI g hKc]
      refine QuotientGroup.eq.mpr ?_
      rw [mem_cap_iff_inv_mul_mul_mem]
      simpa using h2

variable {ψ : Gv v m → A} (hψ1 : ψ 1 = 1) (hψm : ∀ x ∈ I, ∀ y ∈ I, ψ (x * y) = ψ x * ψ y)
  (hψK : ∀ k ∈ K, ψ k = 1) (hψc : ∀ h ∈ I, g⁻¹ * h * g ∈ I → ψ (g⁻¹ * h * g) = ψ h)
  {f : N} (hf : ∀ u ∈ I, ρ u f = ψ u • f)

include hKI hψ1 hψm hψK hψc hf in
theorem term_eq {x k : Gv v m} (hx : x ∈ I) (hk : k ∈ K) (hc : g⁻¹ * (x⁻¹ * k) * g ∈ I) :
    ψ x⁻¹ • ρ (x * g) f = ρ (k * g) f := by
  have hI : k⁻¹ * x ∈ I := I.mul_mem (I.inv_mem (hKI hk)) hx
  have hc' : g⁻¹ * (k⁻¹ * x) * g ∈ I := by
    have := I.inv_mem hc
    simpa [mul_assoc] using this
  have ex : x * g = (k * g) * (g⁻¹ * (k⁻¹ * x) * g) := by group
  have e2 : x⁻¹ = (k⁻¹ * x)⁻¹ * k⁻¹ := by group
  rw [ex, map_mul, Module.End.mul_apply, hf _ hc', map_smul, hψc _ hI hc', e2,
    hψm _ (I.inv_mem hI) _ (hKI (K.inv_mem hk)), hψK _ (K.inv_mem hk), mul_one, smul_smul,
    ← hψm _ (I.inv_mem hI) _ hI, inv_mul_cancel, hψ1, one_smul]

include hKI hKc hsp hψ1 hψm hψK hψc hf in
theorem heckeOp_char_eq_heckeOp_one_of_isotypic [Finite (K ⧸ TameTaylorWilesSystems.cap K K g)] : TameTaylorWilesSystems.hkR ρ I I ψ g f = TameTaylorWilesSystems.hkR ρ K K 1 g f := by
  let e := Equiv.ofBijective _ (cm_bij hKI g hKc hsp)
  have := Fintype.ofFinite (K ⧸ TameTaylorWilesSystems.cap K K g)
  have : Finite (I ⧸ TameTaylorWilesSystems.cap I I g) := Finite.of_equiv _ e
  have := Fintype.ofFinite (I ⧸ TameTaylorWilesSystems.cap I I g)
  simp only [TameTaylorWilesSystems.hkR]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.one_apply, one_smul, LinearMap.smul_apply]
  have h1 : (QuotientGroup.mk (e c).out : I ⧸ TameTaylorWilesSystems.cap I I g) =
      QuotientGroup.mk ⟨(c.out : Gv v m), hKI c.out.2⟩ := QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.mp h1
  rw [mem_cap_iff_inv_mul_mul_mem] at h2
  exact term_eq ρ hKI g hψ1 hψm hψK hψc hf (e c).out.2 c.out.2 (by simpa using h2)
end cmp

end FramedDeformation.HeckeTermComparison
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace FramedDeformation.IwahoriDiagonalHecke

section diag
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}

def dg (e : Fin m → (Fv v)ˣ) : Gv v m :=
  ⟨Matrix.diagonal fun i => (e i : Fv v), Matrix.diagonal fun i => (((e i)⁻¹ : (Fv v)ˣ) : Fv v),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

theorem diagUnit_val_apply (e : Fin m → (Fv v)ˣ) (i j : Fin m) : (dg e).val i j = if i = j then (e i : Fv v) else 0 :=
  Matrix.diagonal_apply _ _ _

theorem diagonalUnit_inv₅ (e : Fin m → (Fv v)ˣ) : (dg e)⁻¹ = dg e⁻¹ := Units.ext rfl

theorem diagUnit_mul₂ (e e' : Fin m → (Fv v)ˣ) : dg e * dg e' = dg (e * e') :=
  Units.ext (by simp [dg, Matrix.diagonal_mul_diagonal])

theorem diagUnit_mul_comm (e e' : Fin m → (Fv v)ˣ) : dg e * dg e' = dg e' * dg e := by
  rw [diagUnit_mul₂, diagUnit_mul₂, mul_comm]

theorem diagonalPower_eq (ϖ : (Fv v)ˣ) (n : Fin m → ℤ) : uniformiserDiagonal₂ ϖ n = dg fun i => ϖ ^ n i := Units.ext rfl

theorem diagUnit_mem_iwahori₂ {e : Fin m → (Fv v)ˣ} (h : ∀ i, Valued.v (e i : Fv v) = 1) : dg e ∈ IwahoriSubgroup₃ v m := by
  rw [NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahori_iff₃, diagonalUnit_inv₅]
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [diagUnit_val_apply]; split_ifs
    · exact (h i).le
    · simp
  · rw [diagUnit_val_apply]; split_ifs
    · simp [Units.val_inv_eq_inv_val, map_inv₀, h i]
    · simp
  · rw [diagUnit_val_apply, if_neg (ne_of_gt hij)]; simp

theorem conj_diagUnit_val_diag (e : Fin m → (Fv v)ˣ) (x : Gv v m) (i : Fin m) :
    ((dg e)⁻¹ * x * dg e).val i i = x.val i i := by
  rw [diagonalUnit_inv₅]
  simp only [Units.val_mul, dg, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply]
  rw [mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

theorem blockDet_val_eq_diag_entry (x : Gv v m) (j : Fin m) : TameTaylorWilesSystems.blockDet v (fun i : Fin m => i.val) j.val x = x.val j j := by
  unfold TameTaylorWilesSystems.blockDet
  let _ : Unique {i : Fin m // i.val = j.val} := ⟨⟨⟨j, rfl⟩⟩, fun ⟨i, h⟩ => Subtype.ext (Fin.ext h)⟩
  rw [Matrix.det_unique]
  have e : (default : {i : Fin m // i.val = j.val}) = ⟨j, rfl⟩ := Subsingleton.elim _ _
  rw [e]
  rfl

theorem blockChar_val_eq_prod_diag {A : Type} [CommRing A] (χ : Fin m → Fv v → A) (x : Gv v m) :
    TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) χ x = ∏ j, χ j (x.val j j) :=
  Finset.prod_congr rfl fun j _ => by rw [blockDet_val_eq_diag_entry]
end diag

section kone
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem near_one {x : Fv v} (h : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  have := Valuation.map_one_add_of_lt Valued.v h
  simpa using this

theorem dg_conj_mem_iwahoriPowerSubgroup (e : Fin m → (Fv v)ˣ) {k : Gv v m} (hk : k ∈ NormFunctor.IwahoriPowerSubgroup v m M)
    (h : (dg e)⁻¹ * k * dg e ∈ IwahoriSubgroup₃ v m) : (dg e)⁻¹ * k * dg e ∈ NormFunctor.IwahoriPowerSubgroup v m M :=
  NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨h, NormFunctor.HeckeFixedSubmoduleBasics.dp_congr (NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.1 hk).2 fun i => by simp [conj_diagUnit_val_diag]⟩

def iwahoriDiag (u : Gv v m) (hu : u ∈ IwahoriSubgroup₃ v m) : Fin m → (Fv v)ˣ :=
  fun i => Units.mk0 (u.val i i) (by
    intro h; have := NormFunctor.HeckeFixedSubmoduleBasics.diag_one hu i; rw [h, map_zero] at this; exact zero_ne_one this)

theorem dg_iwahoriDiag_mem_iwahori {u : Gv v m} (hu : u ∈ IwahoriSubgroup₃ v m) : dg (iwahoriDiag u hu) ∈ IwahoriSubgroup₃ v m :=
  diagUnit_mem_iwahori₂ fun i => by simpa [iwahoriDiag] using NormFunctor.HeckeFixedSubmoduleBasics.diag_one hu i

theorem mul_dg_iwahoriDiag_inv_mem {u : Gv v m} (hu : u ∈ IwahoriSubgroup₃ v m) : u * (dg (iwahoriDiag u hu))⁻¹ ∈ NormFunctor.IwahoriPowerSubgroup v m M := by
    have ht := dg_iwahoriDiag_mem_iwahori hu
    refine NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hu ((IwahoriSubgroup₃ v m).inv_mem ht),
      NormFunctor.HeckeFixedSubmoduleBasics.dp_congr NormFunctor.HeckeFixedSubmoduleBasics.dp_one fun i => ?_⟩
    have e1 : (u * (dg (iwahoriDiag u hu))⁻¹).val i i = 1 := by
      rw [diagonalUnit_inv₅]
      simp only [Units.val_mul, dg, Matrix.mul_diagonal, Pi.inv_apply, iwahoriDiag]
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀]
      intro h; have := NormFunctor.HeckeFixedSubmoduleBasics.diag_one hu i; rw [h, map_zero] at this; exact zero_ne_one this
    simp [e1]

theorem split (e : Fin m → (Fv v)ˣ) {u : Gv v m} (hu : u ∈ IwahoriSubgroup₃ v m) :
    ∃ k ∈ NormFunctor.IwahoriPowerSubgroup v m M, k⁻¹ * u ∈ IwahoriSubgroup₃ v m ∧ (dg e)⁻¹ * (k⁻¹ * u) * dg e ∈ IwahoriSubgroup₃ v m := by
  have ht := dg_iwahoriDiag_mem_iwahori hu
  have h1 : (u * (dg (iwahoriDiag u hu))⁻¹)⁻¹ * u = dg (iwahoriDiag u hu) := by group
  refine ⟨_, mul_dg_iwahoriDiag_inv_mem hu, by rw [h1]; exact ht, ?_⟩
  rw [h1, mul_assoc, diagUnit_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  exact ht

theorem borelChar_eq_one_of_mem_iwahoriPower {A : Type} [CommRing A] (χ : Fin m → Fv v → A) (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar v (χ j))
    (hχM : ∀ j y, Valued.v y = 1 → χ j (y ^ M) = 1) {k : Gv v m} (hk : k ∈ NormFunctor.IwahoriPowerSubgroup v m M) :
    TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) χ k = 1 := by
  rw [blockChar_val_eq_prod_diag]
  refine Finset.prod_eq_one fun j _ => ?_
  obtain ⟨y, hy, hky⟩ := (NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.1 hk).2 j
  have hyM : Valued.v (y ^ M) = 1 := by rw [map_pow, hy, one_pow]
  have hy0 : y ^ M ≠ 0 := by intro h; rw [h, map_zero] at hyM; exact zero_ne_one hyM
  have hs : Valued.v (k.val j j * (y ^ M)⁻¹ - 1) < 1 := by
    have e : k.val j j * (y ^ M)⁻¹ - 1 = (k.val j j - y ^ M) * (y ^ M)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ hy0]
    rw [e, map_mul, map_inv₀, hyM, inv_one, mul_one]; exact hky
  have e : k.val j j = y ^ M * (k.val j j * (y ^ M)⁻¹) := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  rw [e, (hχ j).2.1 _ _ hyM (near_one hs), hχM j y hy, (hχ j).2.2 _ hs, mul_one]

theorem doubleCoset_iwahori_eq_iwahoriPowerSubgroup (ϖ : (Fv v)ˣ) (n : Fin m → ℤ) {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (ρ : Representation A (Gv v m) N) (χ : Fin m → Fv v → A) (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar v (χ j))
    (hχM : ∀ j y, Valued.v y = 1 → χ j (y ^ M) = 1) {f : N}
    (hf : f ∈ TameTaylorWilesSystems.Iso ρ (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) χ))
    [Finite (NormFunctor.IwahoriPowerSubgroup v m M ⧸ TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (uniformiserDiagonal₂ ϖ n))] :
    TameTaylorWilesSystems.hkR ρ (IwahoriSubgroup₃ v m) (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) χ) (uniformiserDiagonal₂ ϖ n) f =
      TameTaylorWilesSystems.hkR ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) 1 (uniformiserDiagonal₂ ϖ n) f := by
  have hF := (TameTaylorWilesSystems.finIdx F v m (fun i : Fin m => i.val) (fun i : Fin m => i.val) 1).2.2 A m χ hχ
  refine FramedDeformation.HeckeTermComparison.heckeOp_char_eq_heckeOp_one_of_isotypic ρ NormFunctor.HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ (uniformiserDiagonal₂ ϖ n) ?_ ?_ hF.1 hF.2.1 ?_ ?_ ((FramedDeformation.HeckeTermComparison.iso_iff ρ).1 hf)
  · intro k hk h; rw [diagonalPower_eq] at h ⊢; exact dg_conj_mem_iwahoriPowerSubgroup _ hk h
  · intro u hu; rw [diagonalPower_eq]; exact split _ hu
  · intro k hk; exact borelChar_eq_one_of_mem_iwahoriPower χ hχ hχM hk
  · intro h hh hc; exact hF.2.2 ϖ n h hh hc
end kone

end FramedDeformation.IwahoriDiagonalHecke
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace FramedDeformation.IwahoriDiagonalCharacter
open FramedDeformation.IwahoriDiagonalHecke

section pow
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}

theorem diagUnit_one₂ : dg (1 : Fin m → (Fv v)ˣ) = 1 := Units.ext (by simp [dg])

theorem diagUnit_pow (e : Fin m → (Fv v)ˣ) (c : ℕ) : dg e ^ c = dg (e ^ c) := by
  induction c with
  | zero => simp [diagUnit_one₂]
  | succ c ih => rw [pow_succ, ih, diagUnit_mul₂, pow_succ]

theorem diagonalUnitAt_eq_diagUnit (u : (Fv v)ˣ) (s : Fin m) : NormFunctor.diagonalUnitAt u s = dg fun i => if i = s then u else 1 := by
  unfold NormFunctor.diagonalUnitAt TameTaylorWilesSystems.diagonalPowerOnSet
  rw [diagonalPower_eq]
  congr 1; funext i
  by_cases h : i = s <;> simp [h]
end pow

section chi
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}
  {ϖ u : (Fv v)ˣ} (tw : NormFunctor.TaylorWilesLocalData₂ M ϖ u) {K N : Type} [Field K] [AddCommGroup N] [Module K N]
  (ρ : Representation K (Gv v m) N) {f : N} (hf0 : f ≠ 0) (hfix : ∀ k ∈ NormFunctor.IwahoriPowerSubgroup v m M, ρ k f = f)
  (lam : Fin m → K) (heig : ∀ s, ρ (NormFunctor.diagonalUnitAt u s) f = lam s • f)

theorem pow_eig {g : Gv v m} {a : K} (h : ρ g f = a • f) (c : ℕ) : ρ (g ^ c) f = a ^ c • f := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, map_mul, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

include tw in
theorem unit_pow (c : ℕ) : Valued.v ((u : Fv v) ^ c) = 1 := by rw [map_pow, tw.unit, one_pow]

include tw hf0 hfix heig in
theorem lam_pow (s : Fin m) (c : ℕ) {z : Fv v} (hz : Valued.v z = 1)
    (h : Valued.v ((u : Fv v) ^ c - z ^ M) < 1) : lam s ^ c = 1 := by
  have hg : NormFunctor.diagonalUnitAt u s ^ c ∈ NormFunctor.IwahoriPowerSubgroup v m M := by
    rw [diagonalUnitAt_eq_diagUnit, diagUnit_pow]
    refine NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨diagUnit_mem_iwahori₂ fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = s <;> simp [hi, tw.unit]
    · by_cases hi : i = s
      · exact ⟨z, hz, by simpa [diagUnit_val_apply, hi] using h⟩
      · exact ⟨1, by simp, by simp [diagUnit_val_apply, hi]⟩
  have e := (pow_eig ρ (heig s) c).symm.trans (hfix _ hg)
  have e2 : (lam s ^ c - 1) • f = 0 := by rw [sub_smul, one_smul, e, sub_self]
  rcases smul_eq_zero.1 e2 with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd h' hf0
theorem lt_sub {x y : Fv v} (hx : Valued.v x < 1) (hy : Valued.v y < 1) : Valued.v (x - y) < 1 := by
  rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

include tw hf0 hfix heig in
theorem wd_le (s : Fin m) {x y y' : Fv v} {a b : ℕ} (hab : b ≤ a) (hy : Valued.v y = 1)
    (hy' : Valued.v y' = 1) (h : Valued.v (x - (u : Fv v) ^ a * y ^ M) < 1)
    (h' : Valued.v (x - (u : Fv v) ^ b * y' ^ M) < 1) : lam s ^ a = lam s ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at hy; exact zero_ne_one hy
  have hyM : Valued.v (y ^ M) = 1 := by rw [map_pow, hy, one_pow]
  have h1 : Valued.v ((u : Fv v) ^ b * ((u : Fv v) ^ c * y ^ M - y' ^ M)) < 1 := by
    have e : (u : Fv v) ^ b * ((u : Fv v) ^ c * y ^ M - y' ^ M) =
        (x - (u : Fv v) ^ b * y' ^ M) - (x - (u : Fv v) ^ (b + c) * y ^ M) := by ring
    rw [e]; exact lt_sub h' h
  rw [map_mul, unit_pow tw, one_mul] at h1
  have hz : Valued.v (y' / y) = 1 := by rw [map_div₀, hy, hy', div_one]
  have h2 : Valued.v ((u : Fv v) ^ c - (y' / y) ^ M) < 1 := by
    have e : (u : Fv v) ^ c - (y' / y) ^ M = ((u : Fv v) ^ c * y ^ M - y' ^ M) * (y ^ M)⁻¹ := by
      rw [div_pow, sub_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero M hy0), mul_one, div_eq_mul_inv]
    rw [e, map_mul, map_inv₀, hyM, inv_one, mul_one]; exact h1
  rw [pow_add, lam_pow tw ρ hf0 hfix lam heig s c hz h2, mul_one]

include tw hf0 hfix heig in
theorem wd (s : Fin m) {x y y' : Fv v} {a b : ℕ} (hy : Valued.v y = 1)
    (hy' : Valued.v y' = 1) (h : Valued.v (x - (u : Fv v) ^ a * y ^ M) < 1)
    (h' : Valued.v (x - (u : Fv v) ^ b * y' ^ M) < 1) : lam s ^ a = lam s ^ b := by
  rcases le_total b a with hab | hab
  · exact wd_le tw ρ hf0 hfix lam heig s hab hy hy' h h'
  · exact (wd_le tw ρ hf0 hfix lam heig s hab hy' hy h' h).symm

def ex (x : Fv v) : ℕ := if h : Valued.v x = 1 then (tw.gen x h).choose else 0

def chi (s : Fin m) (x : Fv v) : K := lam s ^ ex tw x

theorem ex_spec {x : Fv v} (h : Valued.v x = 1) :
    ∃ y', Valued.v y' = 1 ∧ Valued.v (x - (u : Fv v) ^ ex tw x * y' ^ M) < 1 := by
  unfold ex; rw [dif_pos h]; exact (tw.gen x h).choose_spec

include hf0 hfix heig in
theorem chi_eq (s : Fin m) {x y : Fv v} {a : ℕ} (hy : Valued.v y = 1)
    (h : Valued.v (x - (u : Fv v) ^ a * y ^ M) < 1) : chi tw lam s x = lam s ^ a := by
  have hw : Valued.v ((u : Fv v) ^ a * y ^ M) = 1 := by rw [map_mul, unit_pow tw, map_pow, hy, one_pow, one_mul]
  have hx : Valued.v x = 1 := by
    rw [← hw]; exact Valuation.map_eq_of_sub_lt _ (by rwa [hw])
  obtain ⟨y', hy', h'⟩ := ex_spec tw hx
  exact wd tw ρ hf0 hfix lam heig s hy' hy h' h

include hf0 hfix heig in
theorem chi_tame (s : Fin m) : TameTaylorWilesSystems.IsTameChar v (chi tw lam s) := by
  refine ⟨?_, fun x x' hx hx' => ?_, fun x hx => ?_⟩
  · rw [chi_eq tw ρ hf0 hfix lam heig s (a := 0) (y := 1) (by simp) (by simp), pow_zero]
  · obtain ⟨y, hy, h⟩ := ex_spec tw hx
    obtain ⟨y', hy', h'⟩ := ex_spec tw hx'
    have e : x * x' - (u : Fv v) ^ (ex tw x + ex tw x') * (y * y') ^ M =
        x * (x' - (u : Fv v) ^ ex tw x' * y' ^ M) + (u : Fv v) ^ ex tw x' * y' ^ M * (x - (u : Fv v) ^ ex tw x * y ^ M) := by
      ring
    have hb : Valued.v ((u : Fv v) ^ ex tw x' * y' ^ M) ≤ 1 := by
      rw [map_mul, unit_pow tw, map_pow, hy', one_pow, one_mul]
    have h2 : Valued.v (x * x' - (u : Fv v) ^ (ex tw x + ex tw x') * (y * y') ^ M) < 1 := by
      rw [e]; exact Valuation.map_add_lt _ (NormFunctor.HeckeFixedSubmoduleBasics.valuation_mul_lt_one_of_le_of_lt₂ hx.le h') (NormFunctor.HeckeFixedSubmoduleBasics.valuation_mul_lt_one_of_le_of_lt₂ hb h)
    rw [chi_eq tw ρ hf0 hfix lam heig s (by rw [map_mul, hy, hy', one_mul]) h2, pow_add]; rfl
  · rw [chi_eq tw ρ hf0 hfix lam heig s (a := 0) (y := 1) (by simp) (by simpa using hx), pow_zero]

include hf0 hfix heig in
theorem chi_u (s : Fin m) : chi tw lam s u = lam s := by
  rw [chi_eq tw ρ hf0 hfix lam heig s (a := 1) (y := 1) (by simp) (by simp), pow_one]

include hf0 hfix heig in
theorem chi_M (s : Fin m) {y : Fv v} (hy : Valued.v y = 1) : chi tw lam s (y ^ M) = 1 := by
  rw [chi_eq tw ρ hf0 hfix lam heig s (a := 0) (y := y) hy (by simp), pow_zero]

end chi

end FramedDeformation.IwahoriDiagonalCharacter
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace FramedDeformation.IwahoriIsotypicMain
open FramedDeformation.IwahoriDiagonalHecke FramedDeformation.IwahoriDiagonalCharacter

section st
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K N : Type} [Field K] [AddCommGroup N] [Module K N] (ρ : Representation K (Gv v m) N)

def IwahoriCharacterStabiliser (ψ : Gv v m → K) (f : N) (h1 : ψ 1 = 1)
    (hm : ∀ x ∈ IwahoriSubgroup₃ v m, ∀ y ∈ IwahoriSubgroup₃ v m, ψ (x * y) = ψ x * ψ y) : Subgroup (Gv v m) where
  carrier := {g | g ∈ IwahoriSubgroup₃ v m ∧ ρ g f = ψ g • f}
  mul_mem' := fun {a b} ha hb => ⟨(IwahoriSubgroup₃ v m).mul_mem ha.1 hb.1, by
    rw [map_mul, Module.End.mul_apply, hb.2, map_smul, ha.2, smul_smul, hm a ha.1 b hb.1, mul_comm]⟩
  one_mem' := ⟨(IwahoriSubgroup₃ v m).one_mem, by rw [map_one, h1, one_smul]; rfl⟩
  inv_mem' := fun {a} ha => ⟨(IwahoriSubgroup₃ v m).inv_mem ha.1, by
    have e : ψ a⁻¹ * ψ a = 1 := by rw [← hm _ ((IwahoriSubgroup₃ v m).inv_mem ha.1) _ ha.1, inv_mul_cancel, h1]
    have e2 : ρ a⁻¹ (ρ a f) = f := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    calc ρ a⁻¹ f = ρ a⁻¹ ((ψ a⁻¹ * ψ a) • f) := by rw [e, one_smul]
      _ = ψ a⁻¹ • ρ a⁻¹ (ρ a f) := by rw [mul_smul, ← ha.2, map_smul]
      _ = ψ a⁻¹ • f := by rw [e2]⟩
theorem diagonalUnitAt_val_diag {u : (Fv v)ˣ} (s j : Fin m) : (NormFunctor.diagonalUnitAt u s).val j j = if j = s then (u : Fv v) else 1 := by
  rw [diagonalUnitAt_eq_diagUnit, diagUnit_val_apply]; split_ifs <;> simp_all
end st

section iso
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}
  {ϖ u : (Fv v)ˣ} (tw : NormFunctor.TaylorWilesLocalData₂ M ϖ u) {K N : Type} [Field K] [AddCommGroup N] [Module K N]
  (ρ : Representation K (Gv v m) N) {f : N} (hf0 : f ≠ 0) (hfix : ∀ k ∈ NormFunctor.IwahoriPowerSubgroup v m M, ρ k f = f)
  (lam : Fin m → K) (heig : ∀ s, ρ (NormFunctor.diagonalUnitAt u s) f = lam s • f)
include hf0 hfix heig


theorem borelChar_chi_diagonalUnitAt (s : Fin m) : TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (chi tw lam) (NormFunctor.diagonalUnitAt u s) = lam s := by
  rw [blockChar_val_eq_prod_diag, Finset.prod_eq_single s]
  · rw [diagonalUnitAt_val_diag, if_pos rfl, chi_u tw ρ hf0 hfix lam heig]
  · intro j _ hj; rw [diagonalUnitAt_val_diag, if_neg hj, (chi_tame tw ρ hf0 hfix lam heig j).1]
  · simp

theorem iso_main : f ∈ TameTaylorWilesSystems.Iso ρ (IwahoriSubgroup₃ v m) (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (chi tw lam)) := by
  have hχ := chi_tame tw ρ hf0 hfix lam heig
  have hF := (TameTaylorWilesSystems.finIdx F v m (fun i : Fin m => i.val) (fun i : Fin m => i.val) 1).2.2 K m _ hχ
  let S := IwahoriCharacterStabiliser ρ (TameTaylorWilesSystems.chB v (fun i : Fin m => i.val) (chi tw lam)) f hF.1 hF.2.1
  have hK : ∀ k ∈ NormFunctor.IwahoriPowerSubgroup v m M, k ∈ S := fun k hk => ⟨NormFunctor.HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ hk, by
    rw [hfix k hk, borelChar_eq_one_of_mem_iwahoriPower _ hχ (fun j y hy => chi_M tw ρ hf0 hfix lam heig j hy) hk, one_smul]⟩
  have hD : ∀ s, NormFunctor.diagonalUnitAt u s ∈ S := fun s => ⟨by
    rw [diagonalUnitAt_eq_diagUnit]; exact diagUnit_mem_iwahori₂ fun i => by split_ifs <;> simp [tw.unit], by
    rw [heig, borelChar_chi_diagonalUnitAt tw ρ hf0 hfix lam heig]⟩
  have hP : ∀ (a : Fin m → ℕ) (T : Finset (Fin m)), dg (fun i => if i ∈ T then u ^ a i else 1) ∈ S := by
    intro a T
    induction T using Finset.induction_on with
    | empty =>
      have e : (fun i : Fin m => if i ∈ (∅ : Finset (Fin m)) then u ^ a i else 1) = 1 := by funext i; simp
      rw [e, diagUnit_one₂]; exact S.one_mem
    | insert j T hj ih =>
      have e : (fun i => if i ∈ insert j T then u ^ a i else 1) =
          (fun i => if i ∈ T then u ^ a i else 1) * (fun i => if i = j then u else 1) ^ a j := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi]
      rw [e, ← diagUnit_mul₂, ← diagUnit_pow, ← diagonalUnitAt_eq_diagUnit]
      exact S.mul_mem ih (S.pow_mem (hD j) _)
  rw [FramedDeformation.HeckeTermComparison.iso_iff]
  intro x hx
  have hd := fun i => NormFunctor.HeckeFixedSubmoduleBasics.diag_one hx i
  let a : Fin m → ℕ := fun i => ex tw (x.val i i)
  have hr : (dg fun i => u ^ a i)⁻¹ * dg (iwahoriDiag x hx) ∈ NormFunctor.IwahoriPowerSubgroup v m M := by
    rw [diagonalUnit_inv₅, diagUnit_mul₂]
    refine NormFunctor.HeckeFixedSubmoduleBasics.mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨diagUnit_mem_iwahori₂ fun i => ?_, fun i => ?_⟩
    · simp [iwahoriDiag, hd i, Units.val_inv_eq_inv_val, unit_pow tw]
    · obtain ⟨y, hy, h⟩ := ex_spec tw (hd i)
      refine ⟨y, hy, ?_⟩
      rw [diagUnit_val_apply, if_pos rfl]
      have e : (((fun i => u ^ a i)⁻¹ * iwahoriDiag x hx) i : Fv v) - y ^ M =
          ((u : Fv v) ^ a i)⁻¹ * (x.val i i - (u : Fv v) ^ a i * y ^ M) := by
        simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          iwahoriDiag, Units.val_mk0]
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ u.ne_zero), one_mul]
      rw [e, map_mul, map_inv₀, unit_pow tw, inv_one, one_mul]; exact h
  have hxS : x ∈ S := by
    have e : x = (x * (dg (iwahoriDiag x hx))⁻¹) * (dg fun i => u ^ a i) *
        ((dg fun i => u ^ a i)⁻¹ * dg (iwahoriDiag x hx)) := by group
    rw [e]
    have hPa : dg (fun i => u ^ a i) ∈ S := by simpa using hP a Finset.univ
    exact S.mul_mem (S.mul_mem (hK _ (mul_dg_iwahoriDiag_inv_mem hx)) hPa) (hK _ hr)
  exact hxS.2
end iso

end FramedDeformation.IwahoriIsotypicMain
end
end
