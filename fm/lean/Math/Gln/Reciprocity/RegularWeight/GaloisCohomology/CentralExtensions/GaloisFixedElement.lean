import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.HassePrinciple
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.Approximation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Mathlib.FieldTheory.Normal.Closure
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup FramedDeformation.CocycleExtensionScalars FramedDeformation.CocycleExtensionNorm FramedDeformation.CocyclePowerNonvanishing

noncomputable section
namespace FramedDeformation.CocyclePowerGaloisFixed

variable {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb} {β : G → Qb} {s : G} {σ : Qb}

lemma scal_cancel (hc : FramedDeformation.LpCsSt.Coc p K c) {u v y : Qb} {g : G} (hg : g ∈ Gal K) (hy : y ≠ 0)
    (e : letI := mon hc; mk K u 1 * mk K y g = mk K v 1 * mk K y g) : u = v := by
  rw [scal_mul hc hg, scal_mul hc hg] at e
  exact mul_right_cancel₀ hy (mk_inj hg hg e).1

lemma h1_le (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) : Gal K1 ≤ Gal K := (k1_le hS).trans (k0_le hS)

lemma norm_inv (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hs : s ∈ Gal K0) : ∀ g ∈ Gal K1, s⁻¹ * g * s ∈ Gal K1 := by
  intro g hg
  simpa using hS.gal.2 s⁻¹ (inv_mem hs) g hg

lemma s_pow (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0) :
    letI := mon hS.isTwoCocycle₂; mk K σ s ^ p = mk K (pwz c s σ p / β (s ^ p)) 1 * mk K (β (s ^ p)) (s ^ p) := by
  rw [mk_pow hS.isTwoCocycle₂ (k0_le hS hs), scal_mul hS.isTwoCocycle₂ (h1_le hS (pow_p_mem hS hs)),
    div_mul_cancel₀ _ (hβ.1 _ (pow_p_mem hS hs))]

lemma fix_s (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0)
    (hz : NormalisesSplitting c (Gal K1) β s σ) : s (pwz c s σ p / β (s ^ p)) = pwz c s σ p / β (s ^ p) := by
  have hc := hS.isTwoCocycle₂
  letI := mon hc
  have hsK := k0_le hS hs
  have hsp := pow_p_mem hS hs
  have e : mk K σ s * mk K σ s ^ p = mk K σ s ^ p * mk K σ s := (pow_succ' _ _).symm.trans (pow_succ _ _)
  have e2 : s * s ^ p * s⁻¹ = s ^ p := by rw [← pow_succ', pow_succ, mul_inv_cancel_right]
  rw [s_pow hS hβ hs, ← mul_assoc, scal_comm hc hsK, mul_assoc, nz_mul hc (h1_le hS) hsK hz hsp, e2,
    mul_assoc (mk K (pwz c s σ p / β (s ^ p)) 1), mk_mul hc (h1_le hS hsp) hsK] at e
  refine scal_cancel hc (mul_mem (h1_le hS hsp) hsK) ?_ e
  exact mul_ne_zero (mul_ne_zero (hβ.1 _ hsp) ((map_ne_zero _).mpr hz.1))
    (c_ne hS.prime.ne_zero hc (h1_le hS hsp) hsK)

lemma fix_h (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0)
    (hz : NormalisesSplitting c (Gal K1) β s σ) {h : G} (hh : h ∈ Gal K1) :
    h (pwz c s σ p / β (s ^ p)) = pwz c s σ p / β (s ^ p) := by
  have hc := hS.isTwoCocycle₂
  letI := mon hc
  have hsK := k0_le hS hs
  have hsp := pow_p_mem hS hs
  have e := t_pow_of_coc_of_nz hc (h1_le hS) hsK hz (norm_inv hS hs) hh p
  rw [s_pow hS hβ hs, ← mul_assoc, scal_comm hc (h1_le hS hh), mul_assoc,
    t_mul hc (h1_le hS) hβ hh hsp, mul_assoc,
    t_mul hc (h1_le hS) hβ hsp (conj_mem (norm_inv hS hs) hh p)] at e
  have e2 : s ^ p * ((s ^ p)⁻¹ * h * s ^ p) = h * s ^ p := by group
  rw [e2] at e
  exact scal_cancel hc (h1_le hS (mul_mem hh hsp)) (hβ.1 _ (mul_mem hh hsp)) e

lemma fix_all (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0) (hs1 : s ∉ Gal K1)
    (hz : NormalisesSplitting c (Gal K1) β s σ) {g : G} (hg : g ∈ Gal K0) :
    g (pwz c s σ p / β (s ^ p)) = pwz c s σ p / β (s ^ p) := by
  obtain ⟨n, h, hh, rfl⟩ := decomp hS hs hs1 hg
  rw [AlgEquiv.mul_apply, fix_h hS hβ hs hz hh, fix_pow (fix_s hS hβ hs hz) n]

theorem stB : FramedDeformation.LpCsSt.PowerQuotientMemBase := by
  intro p K K0 K1 c β s σ hS hβ hs hs1 hz
  refine ⟨twistedPow_ne_zero hS.prime.ne_zero hS.isTwoCocycle₂ (k0_le hS hs) hz.1 p, pow_p_mem hS hs, fun g hg => ?_⟩
  have e : β (s ^ p) / pwz c s σ p = (pwz c s σ p / β (s ^ p))⁻¹ := (inv_div _ _).symm
  rw [e, map_inv₀, fix_all hS hβ hs hs1 hz hg]

end FramedDeformation.CocyclePowerGaloisFixed
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionNorm FramedDeformation.CocyclePowerNonvanishing

noncomputable section
namespace FramedDeformation.CocycleNormLemmas

variable {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb}

lemma inv_mod (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) : ∃ k m : ℕ, n * k = p * m + 1 := by
  haveI := Fact.mk hp
  have h0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have e : ((n * ((n : ZMod p)⁻¹).val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact mul_inv_cancel₀ h0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt] at e
  refine ⟨((n : ZMod p)⁻¹).val, n * ((n : ZMod p)⁻¹).val / p, ?_⟩
  rw [← e, Nat.div_add_mod]

lemma norm_sol (hp : p.Prime) {t : G} {A w : Qb} (hA : A ≠ 0) (htA : t A = A) {n : ℕ} (hn : ¬ p ∣ n)
    (hw : ∏ i ∈ Finset.range p, (t ^ i) w = A ^ n) :
    ∃ b : Qb, (∀ g : G, g w = w → g A = A → g b = b) ∧ ∏ i ∈ Finset.range p, (t ^ i) b = A⁻¹ := by
  obtain ⟨k, m, hk⟩ := inv_mod hp hn
  refine ⟨(w⁻¹) ^ k * A ^ m, fun g hgw hgA => by simp [map_mul, map_pow, map_inv₀, hgw, hgA], ?_⟩
  have e : ∀ i ∈ Finset.range p, (t ^ i) ((w⁻¹) ^ k * A ^ m) = (((t ^ i) w)⁻¹) ^ k * A ^ m := by
    intro i _
    rw [map_mul, map_pow, map_pow, map_inv₀, fix_pow htA]
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib, hw,
    Finset.prod_const, Finset.card_range, inv_pow, ← pow_mul, ← pow_mul, hk, mul_comm m p, pow_succ]
  field_simp

lemma beta_one {f : G → Qb} (hc : c 1 1 = 1) (hne : f 1 ≠ 0) (hf : f (1 * 1) = f 1 * (1 : G) (f 1) * c 1 1) :
    f 1 = 1 := by
  rw [mul_one, hc, mul_one, AlgEquiv.one_apply] at hf
  exact (mul_left_cancel₀ hne (hf.symm.trans (mul_one _).symm))

lemma twistedPow_eq_apply_pow {D : Subgroup G} {f : G → Qb} (hf : ∀ g ∈ D, ∀ h ∈ D, f (g * h) = f g * g (f h) * c g h)
    (h1 : f 1 = 1) {t : G} (ht : t ∈ D) (j : ℕ) : pwz c t (f t) j = f (t ^ j) := by
  induction j with
  | zero => rw [pow_zero, h1]; rfl
  | succ j ih =>
    show pwz c t (f t) j * (t ^ j) (f t) * c (t ^ j) t = _
    rw [ih, pow_succ, hf _ (pow_mem ht j) _ ht]

lemma conj_sq {t : G} (h : GreenbergWilesCohomology.Conj t) : t * t = 1 := by
  obtain ⟨φ, hφ⟩ := h
  ext x
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ, Complex.conj_conj, AlgEquiv.one_apply]

lemma ndvd (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) {s h : G} (hs : s ∈ Gal K0) (hh : h ∈ Gal K1) {n : ℕ}
    (ht : s ^ n * h ∉ Gal K1) : ¬ p ∣ n := by
  rintro ⟨q, rfl⟩
  exact ht (mul_mem (by rw [pow_mul]; exact pow_mem (pow_p_mem hS hs) q) hh)

end FramedDeformation.CocycleNormLemmas
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup FramedDeformation.CocycleExtensionScalars FramedDeformation.CocycleExtensionNorm FramedDeformation.CocyclePowerNonvanishing FramedDeformation.CocyclePowerGaloisFixed FramedDeformation.CocycleNormLemmas

noncomputable section
namespace FramedDeformation.CocycleQuotientFixed

variable {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb} {β : G → Qb} {s : G} {σ : Qb}

lemma power_quotient_fixed (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0)
    (hz : NormalisesSplitting c (Gal K1) β s σ) {D0 D1 : Subgroup G} (hD0 : D0 ≤ Gal K0) (hD1 : D1 ≤ Gal K1)
    {f : G → Qb} (hf : ∀ g ∈ D0, ∀ h ∈ D0, f (g * h) = f g * g (f h) * c g h)
    (hfD : ∀ g ∈ D1, f g = β g) (hD10 : D1 ≤ D0) {n : ℕ} {h : G} (hh : h ∈ Gal K1)
    (ht : s ^ n * h ∈ D0) (hft : f (s ^ n * h) ≠ 0) {u g : G} (hu : u ∈ D1) (hg : g ∈ D1)
    (hug : u = (s ^ n * h) * g * (s ^ n * h)⁻¹) :
    u ((pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h) / f (s ^ n * h)) =
      (pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h) / f (s ^ n * h) := by
  have hc := hS.isTwoCocycle₂
  letI := mon hc
  have hH := h1_le hS
  have hsK := k0_le hS hs
  set t := s ^ n * h with htdef
  have htK : t ∈ Gal K := k0_le hS (hD0 ht)
  set z0 := pwz c s σ n * (s ^ n) (β h) * c (s ^ n) h
  set w := z0 / f t
  have hx0 : mk K σ s ^ n * mk K (β h) h = mk K w 1 * mk K (f t) t := by
    rw [mk_pow hc hsK, mk_mul hc (pow_mem hsK n) (hH hh), scal_mul hc htK, div_mul_cancel₀ _ hft]
  have hut : u * t = t * g := by rw [hug]; group
  have hP : mk K (f t) t * mk K (β g) g = mk K (β u) u * mk K (f t) t := by
    rw [mk_mul hc htK (hH (hD1 hg)), mk_mul hc (hH (hD1 hu)) htK, ← hfD g hg, ← hfD u hu,
      ← hf t ht g (hD10 hg), ← hf u (hD10 hu) t ht, hut]
  have hQ : mk K (β u) u * (mk K σ s ^ n * mk K (β h) h) =
      (mk K σ s ^ n * mk K (β h) h) * mk K (β g) g := by
    have hv := conj_mem (norm_inv hS hs) (hD1 hu) n
    rw [← mul_assoc, t_pow_of_coc_of_nz hc hH hsK hz (norm_inv hS hs) (hD1 hu) n, mul_assoc (mk K σ s ^ n),
      t_mul hc hH hβ hv hh, mul_assoc (mk K σ s ^ n) (mk K (β h) h), t_mul hc hH hβ hh (hD1 hg)]
    have key : (s ^ n)⁻¹ * u * s ^ n * h = h * g := by rw [hug, htdef]; group
    rw [key]
  rw [hx0, mul_assoc, hP, ← mul_assoc, ← mul_assoc, scal_comm hc (hH (hD1 hu)), mul_assoc,
    mul_assoc] at hQ
  rw [mk_mul hc (hH (hD1 hu)) htK] at hQ
  refine scal_cancel hc (mul_mem (hH (hD1 hu)) htK) ?_ hQ
  exact mul_ne_zero (mul_ne_zero (hβ.1 _ (hD1 hu)) ((map_ne_zero _).mpr hft))
    (c_ne hS.prime.ne_zero hc (hH (hD1 hu)) htK)

end FramedDeformation.CocycleQuotientFixed
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup FramedDeformation.CocycleExtensionScalars FramedDeformation.CocycleExtensionNorm FramedDeformation.CocyclePowerNonvanishing FramedDeformation.CocyclePowerGaloisFixed FramedDeformation.CocycleNormLemmas FramedDeformation.CocycleQuotientFixed

noncomputable section
namespace FramedDeformation.CocycleLocalNorm

variable {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb} {β : G → Qb} {s : G} {σ : Qb}

lemma local_norm (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hHS : FramedDeformation.LinearPaths.SmoothHilbert90) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0)
    (hs1 : s ∉ Gal K1) (hz : NormalisesSplitting c (Gal K1) β s σ) {P : Ideal Zb} (hP : Split c (AutomorphyLiftingStatement.loc K0 P)) {t : G}
    (ht : t ∈ AutomorphyLiftingStatement.loc K0 P) (ht1 : t ∉ Gal K1) :
    ∃ b : Qb, (∀ g ∈ AutomorphyLiftingStatement.loc K1 P, g b = b) ∧ ∏ i ∈ Finset.range p, (t ^ i) b = β (s ^ p) / pwz c s σ p := by
  have hc := hS.isTwoCocycle₂
  obtain ⟨βP, hβP⟩ := hP
  have hD0 : AutomorphyLiftingStatement.loc K0 P ≤ Gal K0 := inf_le_right
  have hD1 : AutomorphyLiftingStatement.loc K1 P ≤ Gal K1 := inf_le_right
  have hD10 : AutomorphyLiftingStatement.loc K1 P ≤ AutomorphyLiftingStatement.loc K0 P := le_inf inf_le_left (inf_le_right.trans (k1_le hS))
  have hK0 := k0_le hS
  have hp0 := hS.prime.ne_zero
  have hrm : ∀ g ∈ AutomorphyLiftingStatement.loc K1 P, ∀ h ∈ AutomorphyLiftingStatement.loc K1 P,
      β (g * h) / βP (g * h) = β g / βP g * g (β h / βP h) := by
    intro g hg h hh
    have h1 := hβP.1 g (hD10 hg)
    have h2 : g (βP h) ≠ 0 := (map_ne_zero g).mpr (hβP.1 h (hD10 hh))
    have h3 := c_ne hp0 hc (hK0 (hD0 (hD10 hg))) (hK0 (hD0 (hD10 hh)))
    rw [hβ.2.2 g (hD1 hg) h (hD1 hh), hβP.2.2 g (hD10 hg) h (hD10 hh), map_div₀]
    field_simp
  have hsm : Sm (AutomorphyLiftingStatement.loc K1 P) (fun g => β g / βP g) := by
    obtain ⟨N1, hN1, e1⟩ := hβ.2.1
    obtain ⟨N2, hN2, e2⟩ := hβP.2.1
    haveI := hN1
    haveI := hN2
    refine ⟨N1 ⊔ N2, inferInstance, fun g hg hgN => ?_⟩
    show β g / βP g = 1
    rw [e1 g (hD1 hg) (gal_le le_sup_left hgN), e2 g (hD10 hg) (gal_le le_sup_right hgN), div_one]
  obtain ⟨b0, hb0, hr⟩ := hHS _ (fun g => β g / βP g)
    (fun g hg => div_ne_zero (hβ.1 g (hD1 hg)) (hβP.1 g (hD10 hg))) hrm hsm
  set f : G → Qb := fun g => βP g * g b0 / b0 with hfdef
  have hf : ∀ g ∈ AutomorphyLiftingStatement.loc K0 P, ∀ h ∈ AutomorphyLiftingStatement.loc K0 P, f (g * h) = f g * g (f h) * c g h := by
    intro g hg h hh
    have := (map_ne_zero g).mpr hb0
    simp only [hfdef]
    rw [hβP.2.2 g hg h hh, map_div₀, map_mul, AlgEquiv.mul_apply]
    field_simp
  have hb1 : βP 1 = 1 := beta_one (hc.left 1 (one_mem _)) (hβP.1 1 (one_mem _))
    (hβP.2.2 1 (one_mem _) 1 (one_mem _))
  have hf1 : f 1 = 1 := by simp [hfdef, hb1, hb0]
  have hfD : ∀ g ∈ AutomorphyLiftingStatement.loc K1 P, f g = β g := by
    intro g hg
    have e := hr g hg
    have := hβP.1 g (hD10 hg)
    simp only [hfdef]
    rw [← e]
    field_simp
  obtain ⟨n, h, hh, rfl⟩ := decomp hS hs hs1 (hD0 ht)
  have hft : f (s ^ n * h) ≠ 0 :=
    div_ne_zero (mul_ne_zero (hβP.1 _ ht) ((map_ne_zero _).mpr hb0)) hb0
  have htD := (Subgroup.mem_inf.mp ht).1
  have htp : (s ^ n * h) ^ p ∈ AutomorphyLiftingStatement.loc K1 P :=
    Subgroup.mem_inf.mpr ⟨pow_mem htD p, pow_p_mem hS (hD0 ht)⟩
  have hzp : pwz c (s ^ n * h) (f (s ^ n * h)) p = β ((s ^ n * h) ^ p) :=
    (twistedPow_eq_apply_pow hf hf1 ht p).trans (hfD _ htp)
  have hfix := fix_all hS hβ hs hs1 hz (pow_mem hs p)
  have hw := core_norm hc (h1_le hS) hβ (hK0 hs) hz (norm_inv hS hs) (pow_p_mem hS hs) hfix hh n hft hzp
    (hβ.1 _ (hD1 htp))
  have hA : pwz c s σ p / β (s ^ p) ≠ 0 :=
    div_ne_zero (twistedPow_ne_zero hp0 hc (hK0 hs) hz.1 p) (hβ.1 _ (pow_p_mem hS hs))
  obtain ⟨b, hbfix, hbn⟩ := norm_sol hS.prime hA (fix_all hS hβ hs hs1 hz (hD0 ht)) (ndvd hS hs hh ht1) hw
  refine ⟨b, fun g hg => hbfix g ?_ (fix_all hS hβ hs hs1 hz (hD0 (hD10 hg))), by rw [hbn, inv_div]⟩
  have hgD := (Subgroup.mem_inf.mp hg).1
  have hg' : (s ^ n * h)⁻¹ * g * (s ^ n * h) ∈ AutomorphyLiftingStatement.loc K1 P :=
    Subgroup.mem_inf.mpr ⟨mul_mem (mul_mem (inv_mem htD) hgD) htD,
      by simpa using hS.gal.2 _ (inv_mem (hD0 ht)) g (hD1 hg)⟩
  exact power_quotient_fixed hS hβ hs hz hD0 hD1 hf hfD hD10 hh ht hft hg hg' (by group)

end FramedDeformation.CocycleLocalNorm
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.LpCsSt FramedDeformation.CocycleExtensionGroup FramedDeformation.CocycleExtensionNorm FramedDeformation.CocyclePowerNonvanishing FramedDeformation.CocyclePowerGaloisFixed FramedDeformation.CocycleNormLemmas FramedDeformation.CocycleLocalNorm

noncomputable section
namespace FramedDeformation.CocycleRealNorm

variable {p : ℕ} {K K0 K1 : Fld} {c : G → G → Qb} {β : G → Qb} {s : G} {σ : Qb}

lemma real_norm (hS : IsPrimeDegreeGaloisStep₃ p K K0 K1 c) (hβ : IsCocycleSplitting c (Gal K1) β) (hs : s ∈ Gal K0) (hs1 : s ∉ Gal K1)
    (hz : NormalisesSplitting c (Gal K1) β s σ) (hR : SplitsAtRealPlaces c (Gal K0)) {t : G} (hct : GreenbergWilesCohomology.Conj t) (ht : t ∈ Gal K0)
    (ht1 : t ∉ Gal K1) : ∃ b : Qb, b * t b = β (s ^ p) / pwz c s σ p := by
  have hc := hS.isTwoCocycle₂
  have htt := conj_sq hct
  have hp2 : p = 2 := by
    rcases hS.prime.eq_two_or_odd' with h2 | ⟨q, hq⟩
    · exact h2
    · exfalso
      have e := pow_p_mem hS ht
      rw [hq, pow_succ, pow_mul, sq, htt, one_pow, one_mul] at e
      exact ht1 e
  subst hp2
  have hK0 := k0_le hS
  have htK := hK0 ht
  obtain ⟨x, hx0, hx⟩ := hR t hct ht
  have hb1 : β 1 = 1 := beta_one (hc.left 1 (one_mem _)) (hβ.1 1 (one_mem _))
    (hβ.2.2 1 (one_mem _) 1 (one_mem _))
  have hzp : pwz c t x 2 = β (t ^ 2) := by
    have e : pwz c t x 2 = x * t x * c t t := by
      show 1 * (t ^ 0) x * c (t ^ 0) t * (t ^ 1) x * c (t ^ 1) t = _
      rw [pow_zero, pow_one, hc.left _ htK, AlgEquiv.one_apply, one_mul, mul_one]
    rw [e, hx, sq, htt, hb1]
  obtain ⟨n, h, hh, rfl⟩ := decomp hS hs hs1 ht
  have hfix := fix_all hS hβ hs hs1 hz (pow_mem hs 2)
  have hw := core_norm hc (h1_le hS) hβ (hK0 hs) hz (norm_inv hS hs) (pow_p_mem hS hs) hfix hh n hx0 hzp
    (hβ.1 _ (pow_p_mem hS ht))
  have hA : pwz c s σ 2 / β (s ^ 2) ≠ 0 :=
    div_ne_zero (twistedPow_ne_zero two_ne_zero hc (hK0 hs) hz.1 2) (hβ.1 _ (pow_p_mem hS hs))
  obtain ⟨b, -, hbn⟩ := norm_sol hS.prime hA (fix_all hS hβ hs hs1 hz ht) (ndvd hS hs hh ht1) hw
  rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one, AlgEquiv.one_apply] at hbn
  exact ⟨b, by rw [hbn, inv_div]⟩

theorem stL : FramedDeformation.LpCsSt.StL := by
  intro p K K0 K1 c β s σ hS hHS hβ hs hs1 hz hloc hR
  exact ⟨fun P hP t ht ht1 => local_norm hS hHS hβ hs hs1 hz (hloc P hP) ht ht1,
    fun t hct ht ht1 => real_norm hS hβ hs hs1 hz hR hct ht ht1⟩

end FramedDeformation.CocycleRealNorm
end
end
section

theorem FramedDeformation.LpCsSt.stL_holds : FramedDeformation.LpCsSt.StL := FramedDeformation.CocycleRealNorm.stL

theorem FramedDeformation.LpCsSt.powerQuotientMemBase_holds : FramedDeformation.LpCsSt.PowerQuotientMemBase := FramedDeformation.CocyclePowerGaloisFixed.stB

end
section

theorem FramedDeformation.LinearPaths.cSplit_holds (h1 : FramedDeformation.LinearPaths.HasseNormTheorem) (h2 : FramedDeformation.LinearPaths.SmoothHilbert90) : FramedDeformation.LinearPaths.CSplit :=
  FramedDeformation.LpCsAs.centralExtensionSplit_of_parts FramedDeformation.CentralCochainGluing.obstructionCocycleExists_holds FramedDeformation.RootsOfUnityCochainGluing.liftOfRootOfUnitySplitting_holds FramedDeformation.LpCsFin.kummerRootOfUnitySplitting_holds
    FramedDeformation.LpCsInd.normalSeriesInduction_holds FramedDeformation.LpCsA.stA_holds FramedDeformation.LpCsSt.powerQuotientMemBase_holds FramedDeformation.LpCsSt.stL_holds
    FramedDeformation.LpCsC3.stC_holds h1 h2

end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField

noncomputable section
namespace FramedDeformation.HasseNormRealPlaces
open FramedDeformation.CyclicNormOrbit FramedDeformation.CyclicNormPower FramedDeformation.CyclicNormLocalCondition

lemma real_pos {k L : Fld} [NumberField k] (a : kˣ)
    (H : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal k → c ∉ Gal L → ∃ b : Qb, b * c b = ((a : k) : Qb))
    (v : {w : InfinitePlace k // w.IsReal}) (c : G) (hc : WeilDeligneTheory.IsConjAt k v.1 c) (hL : c ∉ Gal L) :
    0 < ((principalIdele₄ k a).1.1 v : ℝ) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨φ, rfl, hφ⟩ := hc
  have ck : c ∈ Gal k := mem_Gal.2 fun x hx => φ.injective ((hφ x).trans
      (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 hv) ⟨x, hx⟩))
  obtain ⟨b, hb⟩ := H c ⟨φ, hφ⟩ ck hL
  have e : (((principalIdele₄ k a).1.1 ⟨_, hv⟩ : ℝ) : ℂ) = φ ((a : k) : Qb) := by
    show ((InfinitePlace.embedding_of_isReal hv (a : k) : ℝ) : ℂ) = _
    rw [InfinitePlace.embedding_of_isReal_apply,
      InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hv)]
    rfl
  rw [← hb, map_mul, hφ, Complex.mul_conj] at e
  have e' : ((principalIdele₄ k a).1.1 ⟨_, hv⟩ : ℝ) = Complex.normSq (φ b) := by exact_mod_cast e
  rw [e']
  refine Complex.normSq_pos.2 fun h0 => a.ne_zero (Subtype.ext ?_)
  have : b = 0 := φ.injective (by rw [h0, map_zero])
  rw [← hb, this, zero_mul]; rfl

end FramedDeformation.HasseNormRealPlaces

open FramedDeformation.CyclicNormOrbit FramedDeformation.CyclicNormPower FramedDeformation.CyclicNormLocalCondition FramedDeformation.HasseNormRealPlaces in
theorem FramedDeformation.LinearPaths.hasseNormTheorem_holds : FramedDeformation.LinearPaths.HasseNormTheorem := by
  intro p k L s₀ a hp fL hG hi hs₀ hs₀L ha a0 Hf Hr
  have : NumberField L := { to_finiteDimensional := fL }
  have : FiniteDimensional ℚ k :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hG.1).toLinearMap
      (IntermediateField.inclusion hG.1).injective
  have : NumberField k := { to_finiteDimensional := this }
  let a' : kˣ := Units.mk0 ⟨a, ha⟩ fun h => a0 (congrArg Subtype.val h)
  have hN := normal_of hG
  have hc : Nat.card (Gal k ⧸ (Gal L).subgroupOf (Gal k)) = p := hi
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (Gal k ⧸ (Gal L).subgroupOf (Gal k)) := isCyclic_of_prime_card hc
  have ab : WeilDeligneTheory.AbG k L := ⟨hG.1, fL, fun x hx y hy => by
    have := ClassFieldsTheory.I.cyc_comm (QuotientGroup.mk (s := (Gal L).subgroupOf (Gal k)) (⟨x, hx⟩ : Gal k))
      (QuotientGroup.mk ⟨y, hy⟩)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at this
    simpa using this⟩
  obtain ⟨cA, cB⟩ := cyc_cover hN hp hi hs₀ hs₀L
  have cq : ClassFieldsTheory.IsCyclicQuotient₂ (Gal k) (Gal L) := ⟨s₀, hs₀, fun g hg => by
    obtain ⟨i, -, h⟩ := cA g hg
    exact ⟨i, by simpa using h⟩⟩
  have hmem : principalIdele₄ k a' ∈ WeilDeligneTheory.NmI k L :=
    ⟨fun v P hP ho y l e => loc_cond hp fL hG hi a' Hf v P hP ho y l e,
      fun v c hc hL => real_pos a' Hr v c hc hL⟩
  obtain ⟨b, hb⟩ := ClassFieldsTheory.hasseF k L hG.1 ab cq (ClassFieldsTheory.secondInequality_holds k L fL hG) a' hmem
  let _ := ClassFieldsTheory.I.alg hG.1
  obtain ⟨hgal, r, rs, re, rk⟩ := ClassFieldsTheory.I.gal_res hG
  have : FiniteDimensional k L := Module.Finite.of_restrictScalars_finite ℚ k L
  refine ⟨b, b.2, ?_⟩
  have e1 := prod_orbit (p := p) r rs rk ⟨s₀, hs₀⟩ cA cB (fun σ => σ b)
  have e2 := Algebra.norm_eq_prod_automorphisms k b
  rw [e1, hb] at e2
  have e3 := (congrArg L.val e2).trans (map_prod L.val _ _)
  refine (Finset.prod_congr rfl fun i _ => ?_).trans e3.symm
  rw [← map_pow]
  exact ((re _ _).trans (by simp)).symm

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPaths
abbrev Lam (O : Type) [CommRing O] (x : O) (N : ℕ) : Type :=
  Polynomial O ⧸ Ideal.span {Polynomial.C x, Polynomial.X} ^ N
def sVar {O : Type} [CommRing O] (x : O) (N : ℕ) : Lam O x N := Ideal.Quotient.mk _ Polynomial.X
def HasGradingAndMultiplier {m : ℕ} {A : Type} [CommRing A] (pol e : Prop) (a : A) (γ : BlockMatrix₃ m A) : Prop :=
  (e → γ.toBlocks₁₂ = 0 ∧ γ.toBlocks₂₁ = 0) ∧ (¬ e → γ.toBlocks₁₁ = 0 ∧ γ.toBlocks₂₂ = 0) ∧
    (pol → γ * SplitSymmetricForm m A * γᵀ = a • SplitSymmetricForm m A)
def Pth {m : ℕ} {O : Type} [CommRing O] (x : O) (N : ℕ) (pol e : Prop) (a : O) (r r' : BlockMatrix₃ m O)
    (γ : BlockMatrix₃ m (Lam O x N)) : Prop := HasGradingAndMultiplier pol e (algebraMap O _ a) γ ∧
  (∀ i j, sVar x N ∣ γ i j - algebraMap O _ (r i j)) ∧
  ∀ i j, (sVar x N - algebraMap O _ x ^ 2) ∣ γ i j - algebraMap O _ (r' i j)
def HasScalarDiagonalBlocks {m : ℕ} {A : Type} [CommRing A] (γ : BlockMatrix₃ m A) : Prop :=
  ∃ z z' : A, γ.toBlocks₁₁ = z • 1 ∧ γ.toBlocks₂₂ = z' • 1
def coordinateMatrix₃ {m : ℕ} {A : Type} (X : Fin m × Fin m → Matrix (Fin m) (Fin m) A) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) A := Matrix.of fun k ij => X k ij.1 ij.2

def Interp : Prop := ∀ (m : ℕ) (O : Type) [CommRing O] (x : O) (N : ℕ) (pol e : Prop) (a : O) (r r' : BlockMatrix₃ m O),
  IsUnit r → IsUnit r' → HasGradingAndMultiplier pol e a r → HasGradingAndMultiplier pol e a r' → (∀ i j, x ^ 2 ∣ r i j - r' i j) →
  (∃ γ, Pth x N pol e a r r' γ) ∧ (e → HasScalarDiagonalBlocks r → HasScalarDiagonalBlocks r' → ∃ γ, Pth x N pol e a r r' γ ∧ HasScalarDiagonalBlocks γ) ∧
  (¬ e → r * r = 1 → r' * r' = 1 → (pol → a = 1) → ∃ γ, Pth x N pol e a r r' γ ∧ γ * γ = 1) ∧
  ∀ γ, Pth x N pol e a r r' γ → IsUnit γ ∧ (e → IsUnit γ.toBlocks₁₁ ∧ ∀ X : Matrix (Fin m) (Fin m) (Lam O x N),
    ∃ γ', Pth x N pol e a r r' γ' ∧
      γ'.toBlocks₁₁ = γ.toBlocks₁₁ * (1 + (sVar x N * (sVar x N - algebraMap O _ x ^ 2)) • X))
def PLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m N N₁ : ℕ) (x : OE E) (pol : Prop) (L Y : Fld)
  (a : G → OE E) (r r' : G → BlockMatrix₃ m (OE E)), FiniteDimensional ℚ_[l] E → 0 < m → x ≠ 0 → ‖(x : Ql l)‖ < 1 →
  0 < N → Fd L → FiniteDimensional ℚ Y → GalOver (kp L) Y → IsBlockInducedHom pol L (Gal (kp L)) a r →
  IsBlockInducedHom pol L (Gal (kp L)) a r' → (pol → ∀ c, GreenbergWilesCohomology.Conj c → a c = 1) →
  (∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ g ∈ Gal (kp L), g ∈ Gal N₀ → ∀ i j,
    x ^ N ∣ (r g - 1) i j ∧ x ^ N ∣ (r' g - 1) i j) →
  (∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j) →
  ∃ (L' M : Fld) (rt : G → BlockMatrix₃ m (Lam (OE E) x N)), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
    FiniteDimensional ℚ M ∧ GalOver (kp L') M ∧ L' ≤ M ∧
    (∀ g ∈ Gal (kp L'), g ∈ Gal M ↔ rt g = 1 ∧ g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁))) ∧
    IsBlockInducedHom pol L' (Gal (kp L')) (fun g => algebraMap _ _ (a g)) rt ∧
    (∀ g ∈ Gal (kp L'), Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) (rt g)) ∧
    ∀ g₀ ∈ Gal (kp L), ∀ γ, Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) γ →
      ∃ g ∈ Gal (kp L'), rt g = γ ∧ g₀⁻¹ * g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁))
def SpanOfLifts : Prop := ∀ (m a₁ : ℕ) (Λ : Type) [CommRing Λ] (x s : Λ) (𝒮 : Set (Matrix (Fin m) (Fin m) Λ))
  (g g' r r' : Fin m × Fin m → Matrix (Fin m) (Fin m) Λ), (∀ k, g k ∈ 𝒮 ∧ g' k ∈ 𝒮) →
  (∀ k i j, s ∣ g k i j - r k i j ∧ (s - x ^ 2) ∣ g' k i j - r' k i j) →
  (coordinateMatrix₃ r).det ∣ x ^ a₁ → (coordinateMatrix₃ r').det ∣ x ^ a₁ →
  (∀ k, IsUnit (g k) ∧ ∀ i j, g k * (1 + (s * (s - x ^ 2)) • Matrix.single i j 1) ∈ 𝒮) →
  ∀ X : Matrix (Fin m) (Fin m) Λ, x ^ (a₁ + 2) • X ∈ Submodule.span Λ 𝒮
def FirstBlockSpansLieAlgebra : Prop := ∀ (m : ℕ) (Λ : Type) [CommRing Λ] (pol : Prop) (L : Fld) (H : Subgroup G) (a : G → Λ)
  (rt : G → BlockMatrix₃ m Λ), IsBlockInducedHom pol L H a rt →
  (∀ (u : ℕ) (h : Fin u → G) (β : Λ), (∃ c ∈ H, c ∉ Gal L) →
    (∀ X : Matrix (Fin m) (Fin m) Λ, β • X ∈ Submodule.span Λ (Set.range fun i => (rt (h i)).toBlocks₁₁)) →
    ∀ w : Omg m pol → Λ, β • w ∈ Submodule.span Λ
      {y | ∃ g ∈ H, ∃ i b, y = adW pol rt g *ᵥ eW pol (fun _ : Fin 1 => 1) rt (h i) b}) ∧
  ∀ σ ∈ H, σ ∈ Gal L → HasScalarDiagonalBlocks (rt σ) → adW pol rt σ = 1 ∧ ∀ g ∈ H, g ∈ Gal L → rt (σ * g * σ⁻¹ * g⁻¹) = 1
def TruncatedAndPowerSeriesRings₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (x ϖ : OE E) (N N' : ℕ), FiniteDimensional ℚ_[l] E →
  x ≠ 0 → ‖(x : Ql l)‖ < 1 → 0 < N → Finite (Lam (OE E) x N) ∧ (ϖ ^ N' ∣ x ^ N →
  ∃ (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (e : Lam (OE E) x N ≃ₐ[OE E] Λ.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N' A.R)
    (a₀ a₁ : OPt A), IsDisc A t ∧ a₀ t = x ∧ a₁ t = 0 ∧ e (sVar x N) ∈ maximalIdeal Λ.R ∧
    ∀ (y : Lam (OE E) x N) (o : OE E) (s : A.R), Ideal.Quotient.mk _ s = j (e y) →
      (sVar x N ∣ y - algebraMap _ _ o → o - a₁ s ∈ spanAlgebraMapPow ϖ N' (OE E)) ∧
      ((sVar x N - algebraMap _ _ x ^ 2) ∣ y - algebraMap _ _ o → o - a₀ s ∈ spanAlgebraMapPow ϖ N' (OE E)))
def Pick : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (pol : Prop) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (R R' : G → BlockMatrix₃ m (Ql l)), Pair pol L B a R R' →
  ∃ (E : Cf l) (x : OE E) (a₁ : ℕ) (a' : G → OE E) (r r' : G → BlockMatrix₃ m (OE E)) (h h' : Fin m × Fin m → G) (σ : G),
    FiniteDimensional ℚ_[l] E ∧ x ≠ 0 ∧ ‖(x : Ql l)‖ < 1 ∧ x ∣ (l : OE E) ∧
    (∀ g ∈ Gal (kp L), (a' g : Ql l) = a g) ∧ AgreesOn₂ (Gal (kp L)) r R ∧ AgreesOn₂ (Gal (kp L)) r' R' ∧
    IsBlockInducedHom pol L (Gal (kp L)) a' r ∧ IsBlockInducedHom pol L (Gal (kp L)) a' r' ∧ (pol → ∀ c, GreenbergWilesCohomology.Conj c → a' c = 1) ∧
    (∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j) ∧
    (∀ k, h k ∈ CyclotomicTowerGroup l L ∧ h' k ∈ CyclotomicTowerGroup l L ∧
      ‖(x : Ql l)‖ ^ a₁ ≤ ‖(R' (h k)).toBlocks₁₁.charpoly.discr‖ ∧
      ‖(x : Ql l)‖ ^ a₁ ≤ ‖(R' (h' k)).toBlocks₁₁.charpoly.discr‖) ∧
    (coordinateMatrix₃ fun k => (r (h k)).toBlocks₁₁).det ∣ x ^ a₁ ∧ (coordinateMatrix₃ fun k => (r' (h' k)).toBlocks₁₁).det ∣ x ^ a₁ ∧
    σ ∈ Gal L ∧ HasScalarDiagonalBlocks (r σ) ∧ HasScalarDiagonalBlocks (r' σ) ∧ ‖(x : Ql l)‖ ^ a₁ ≤ ‖eps l σ - 1‖ ∧
    ‖eps l σ - 1‖ ≤ ‖(l : Ql l)‖ ^ 2
def Cyclo : Prop := ∀ (l : ℕ) [Fact l.Prime],
  (∀ (n : ℕ) (g g' : G), g⁻¹ * g' ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n)) → ‖eps l g - eps l g'‖ ≤ ‖(l : Ql l)‖ ^ n) ∧
  (∀ (n j : ℕ) (g : G), (∀ ζ : Qb, ζ ^ l ^ n = 1 → g ζ = ζ ^ j) → ‖eps l g - j‖ ≤ ‖(l : Ql l)‖ ^ n) ∧
  (∀ (n : ℕ) (g g' : G), g * g' * g⁻¹ * g'⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n))) ∧
  ∀ (δ : ℝ) (k : ℕ), 0 < δ → 0 < k → ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ‖(l : Ql l)‖ ^ N₁ < δ ∧ ∀ (σ g : G) (H : Subgroup G),
    δ ≤ ‖eps l σ - 1‖ → ‖eps l σ - 1‖ ≤ ‖(l : Ql l)‖ ^ 2 → g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) → σ ^ k ∈ H →
    (∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H) → ∃ τ ∈ H, ∀ n : ℕ, g * τ⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n))
def Pert : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ε : ℝ),
  (∀ X Y : Matrix (Fin m) (Fin m) (Ql l), (∀ i j, ‖X i j‖ ≤ 1 ∧ ‖Y i j‖ ≤ 1 ∧ ‖X i j - Y i j‖ ≤ ε) →
    ε < ‖X.charpoly.discr‖ → ‖Y.charpoly.discr‖ = ‖X.charpoly.discr‖) ∧
  ∀ X Y : Fin m × Fin m → Matrix (Fin m) (Fin m) (Ql l),
    (∀ k i j, ‖X k i j‖ ≤ 1 ∧ ‖Y k i j‖ ≤ 1 ∧ ‖X k i j - Y k i j‖ ≤ ε) → ε < ‖(coordinateMatrix₃ X).det‖ →
    Submodule.span (Ql l) (Set.range Y) = ⊤
end FramedDeformation.LinearPaths
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPaths.EvaluationMap
section ring
variable {O : Type} [CommRing O]
def evL (x : O) (N : ℕ) (c : O) (hc : x ∣ c) : Lam O x N →+* O ⧸ Ideal.span {x ^ N} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Polynomial.evalRingHom c)) fun p hp => by
    have h : Ideal.span {Polynomial.C x, Polynomial.X} ≤ (Ideal.span {x}).comap (Polynomial.evalRingHom c) := by
      rw [Ideal.span_le]
      rintro y (rfl | rfl)
      · simp [Ideal.mem_span_singleton]
      · simpa [Ideal.mem_span_singleton] using hc
    have h2 := Ideal.pow_right_mono h N hp
    have h3 := Ideal.le_comap_pow (Polynomial.evalRingHom c) (K := Ideal.span {x}) N h2
    rw [Ideal.span_singleton_pow] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.2 h3
theorem truncatedEval_sVar (x : O) (N : ℕ) (c : O) (hc : x ∣ c) : evL x N c hc (sVar x N) = Ideal.Quotient.mk _ c := by
  simp [evL, sVar]
theorem evL_alg (x : O) (N : ℕ) (c : O) (hc : x ∣ c) (o : O) :
    evL x N c hc (algebraMap O _ o) = Ideal.Quotient.mk _ o := by
  change evL x N c hc (Ideal.Quotient.mk _ (Polynomial.C o)) = _
  simp [evL]
theorem dvd_zero' {x : O} {N : ℕ} {o : O} (h : sVar x N ∣ algebraMap O _ o) : x ^ N ∣ o := by
  have := map_dvd (evL x N 0 (dvd_zero x)) h
  rw [truncatedEval_sVar, evL_alg, map_zero, zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  exact this
theorem dvd_one' {x : O} {N : ℕ} {o : O} (h : (sVar x N - algebraMap O _ x ^ 2) ∣ algebraMap O _ o) :
    x ^ N ∣ o := by
  have := map_dvd (evL x N (x ^ 2) (dvd_pow_self x two_ne_zero)) h
  rw [map_sub, map_pow, truncatedEval_sVar, evL_alg, evL_alg, ← map_pow, sub_self, zero_dvd_iff,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  exact this
theorem pth_cong {m N : ℕ} {x : O} {pol e e' : Prop} {a a' : O} {r r' q q' : BlockMatrix₃ m O} {γ : BlockMatrix₃ m (Lam O x N)}
    (h : Pth x N pol e a r r' γ) (h' : Pth x N pol e' a' q q' γ) (i j) :
    x ^ N ∣ r i j - q i j ∧ x ^ N ∣ r' i j - q' i j := by
  constructor
  · apply dvd_zero'
    have := dvd_sub (h'.2.1 i j) (h.2.1 i j)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  · apply dvd_one'
    have := dvd_sub (h'.2.2 i j) (h.2.2 i j)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
theorem x_pow (x : O) (N : ℕ) : algebraMap O (Lam O x N) x ^ N = 0 := by
  change Ideal.Quotient.mk _ (Polynomial.C x) ^ N = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) N
variable {O' : Type} [CommRing O']
def bcL (f : O →+* O') (x : O) (x' : O') (h : f x = x') (N : ℕ) : Lam O x N →+* Lam O' x' N :=
  Ideal.quotientMap _ (Polynomial.mapRingHom f) (by
    refine le_trans (Ideal.pow_right_mono ?_ N) (Ideal.le_comap_pow _ N)
    rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · exact Ideal.subset_span (by simp [h])
    · exact Ideal.subset_span (by simp))
theorem truncatedBaseChange_sVar (f : O →+* O') (x : O) (x' : O') (h : f x = x') (N : ℕ) : bcL f x x' h N (sVar x N) = sVar x' N := by
  simp [bcL, sVar, Ideal.quotientMap_mk]
theorem truncatedBaseChange_algebraMap (f : O →+* O') (x : O) (x' : O') (h : f x = x') (N : ℕ) (o : O) :
    bcL f x x' h N (algebraMap O _ o) = algebraMap O' _ (f o) := by
  change bcL f x x' h N (Ideal.Quotient.mk _ (Polynomial.C o)) = Ideal.Quotient.mk _ (Polynomial.C (f o))
  simp [bcL, Ideal.quotientMap_mk]
end ring

section mat
variable {m : ℕ} {A A' : Type} [CommRing A] [CommRing A']
theorem map_splitSymmetricForm₂ (f : A →+* A') : (SplitSymmetricForm m A).map f = SplitSymmetricForm m A' := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_map]
theorem gHom_map_restrict {pol : Prop} {L L' : Fld} {H H' : Subgroup G} {a : G → A} {a' : G → A'} {r : G → BlockMatrix₃ m A}
    (h : IsBlockInducedHom pol L H a r) (f : A →+* A') (hH : H' ≤ H) (hL : ∀ g ∈ H', g ∈ Gal L' ↔ g ∈ Gal L)
    (ha : ∀ g ∈ H', a' g = f (a g)) : IsBlockInducedHom pol L' H' a' fun g => (r g).map f where
  hom g hg g' hg' := by
    change (r (g * g')).map f = (r g).map f * (r g').map f
    rw [h.hom g (hH hg) g' (hH hg'), Matrix.map_mul]
  one := by rw [h.one]; exact Matrix.map_one _ (map_zero f) (map_one f)
  ev g hg hl := by
    obtain ⟨h1, h2⟩ := h.ev g (hH hg) ((hL g hg).1 hl)
    constructor
    · ext i j; have := congrFun (congrFun h1 i) j
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
      rw [this, map_zero]
    · ext i j; have := congrFun (congrFun h2 i) j
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
      rw [this, map_zero]
  od g hg hl := by
    obtain ⟨h1, h2⟩ := h.od g (hH hg) (fun x => hl ((hL g hg).2 x))
    constructor
    · ext i j; have := congrFun (congrFun h1 i) j
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
      rw [this, map_zero]
    · ext i j; have := congrFun (congrFun h2 i) j
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
      rw [this, map_zero]
  orth hp g hg := by
    have := congrArg (fun X => X.map f) (h.orth hp g (hH hg))
    simp only [Matrix.map_mul, map_splitSymmetricForm₂, Matrix.transpose_map] at this
    rw [this, ha g hg, ← map_splitSymmetricForm₂ f]
    ext i j; simp
theorem isUnit_of_gHom {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (h : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) : IsUnit (r g) :=
  ⟨⟨r g, r g⁻¹, by rw [← h.hom g hg _ (H.inv_mem hg), mul_inv_cancel, h.one],
    by rw [← h.hom _ (H.inv_mem hg) g hg, inv_mul_cancel, h.one]⟩, rfl⟩
theorem shp_of_gHom {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (h : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) : HasGradingAndMultiplier pol (g ∈ Gal L) (a g) (r g) :=
  ⟨h.ev g hg, h.od g hg, fun hp => h.orth hp g hg⟩
theorem gHom_map_pow {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (h : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) (n : ℕ) : r (g ^ n) = r g ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, pow_succ, h.hom _ (H.pow_mem hg n) g hg, ih]
theorem hasScalarDiagonalBlocks_map (f : A →+* A') {γ : BlockMatrix₃ m A} (h : HasScalarDiagonalBlocks γ) : HasScalarDiagonalBlocks (γ.map f) := by
  obtain ⟨z, z', h1, h2⟩ := h
  refine ⟨f z, f z', ?_, ?_⟩
  · ext i j; have := congrFun (congrFun h1 i) j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  · ext i j; have := congrFun (congrFun h2 i) j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] at this ⊢
    rw [this]; split_ifs <;> simp
theorem det_crdM_map (f : A →+* A') (X : Fin m × Fin m → Matrix (Fin m) (Fin m) A) :
    (coordinateMatrix₃ fun k => (X k).map f).det = f (coordinateMatrix₃ X).det := by
  rw [RingHom.map_det]; rfl
end mat

section norm
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem nrm_le (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := (mem_coefficientRing_iff.1 o.2).2
theorem nrm_of_dvd {a b : OE E} (h : a ∣ b) : ‖(b : Ql l)‖ ≤ ‖(a : Ql l)‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [Subring.coe_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nrm_le c)
theorem dvd_of_nrm {a b : OE E} (ha : a ≠ 0) (h : ‖(b : Ql l)‖ ≤ ‖(a : Ql l)‖) : a ∣ b := by
  have ha' : (a : Ql l) ≠ 0 := fun e => ha (Subtype.ext e)
  refine ⟨⟨(b : Ql l) / a, mem_coefficientRing_iff.2 ⟨E.div_mem (mem_coefficientRing_iff.1 b.2).1 (mem_coefficientRing_iff.1 a.2).1, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  · change (b : Ql l) = a * (b / a); field_simp
theorem nrm_pow_of_dvd {x b : OE E} {N : ℕ} (h : x ^ N ∣ b) : ‖(b : Ql l)‖ ≤ ‖(x : Ql l)‖ ^ N := by
  simpa using nrm_of_dvd h
def upO {E E' : Cf l} (h : E ≤ E') : OE E →+* OE E' :=
  Subring.inclusion fun _ ho => mem_coefficientRing_iff.2 ⟨h (mem_coefficientRing_iff.1 ho).1, (mem_coefficientRing_iff.1 ho).2⟩
theorem coe_integersInclusion {E E' : Cf l} (h : E ≤ E') (o : OE E) : ((upO h o : OE E') : Ql l) = o := rfl
end norm
theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)
theorem gal_sup {k k' : Fld} {g : G} (h : g ∈ Gal (k ⊔ k')) : g ∈ Gal k ∧ g ∈ Gal k' :=
  ⟨gal_anti le_sup_left h, gal_anti le_sup_right h⟩
end FramedDeformation.LinearPaths.EvaluationMap
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPaths.PathMiddleStep
open FramedDeformation.LinearPaths.EvaluationMap
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m N N₁ : ℕ} {x : OE E} {pol : Prop} {L L' L'' M : Fld}
  {a : G → OE E} {r r' : G → BlockMatrix₃ m (OE E)} {rt : G → BlockMatrix₃ m (Lam (OE E) x N)}

structure Out (pol : Prop) (L L' M : Fld) (N₁ : ℕ) (a : G → OE E) (r r' : G → BlockMatrix₃ m (OE E))
    (rt : G → BlockMatrix₃ m (Lam (OE E) x N)) : Prop where
  fd : Fd L
  fd' : Fd L'
  le : L ≤ L'
  fdM : FiniteDimensional ℚ M
  gal : GalOver (kp L') M
  leM : L' ≤ M
  ker : ∀ g ∈ Gal (kp L'), g ∈ Gal M ↔ rt g = 1 ∧ g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁))
  gh : IsBlockInducedHom pol L' (Gal (kp L')) (fun g => algebraMap _ _ (a g)) rt
  pth : ∀ g ∈ Gal (kp L'), Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) (rt g)
  onto : ∀ g₀ ∈ Gal (kp L), ∀ γ, Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) γ →
    ∃ g ∈ Gal (kp L'), rt g = γ ∧ g₀⁻¹ * g ∈ Gal L ⊓ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁))

theorem Out.lift (o : Out pol L L' M N₁ a r r' rt) (hT : Tower) (h1 : L' ≤ L'') (h2 : Fd L'')
    (h3 : LinearlyDisjointFromGalois (kp L') (kp L'') M) {g₀ : G} (hg : g₀ ∈ Gal L) {γ}
    (hγ : Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) γ) :
    ∃ g ∈ Gal L'', rt g = γ ∧ g₀⁻¹ * g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) := by
  have hF : g₀ ∈ Gal (kp L) := gal_anti (k := kp L) inf_le_left hg
  obtain ⟨g, hg1, e, hg2⟩ := o.onto g₀ hF γ hγ
  obtain ⟨h, hh, hM⟩ := h3 g hg1
  obtain ⟨k1, -⟩ := hT.2.2.2.1 L' L'' o.fd' h2 h1
  obtain ⟨-, k2⟩ := hT.2.2.2.1 L L'' o.fd h2 (o.le.trans h1)
  have hh' := gal_anti k1 hh
  have hM' : h⁻¹ * g ∈ Gal (kp L') := gal_anti o.gal.1 hM
  obtain ⟨e1, e2⟩ := (o.ker _ hM').1 hM
  have hL : h⁻¹ * g ∈ Gal L := gal_anti (o.le.trans o.leM) hM
  have eq : g₀⁻¹ * h = g₀⁻¹ * g * (h⁻¹ * g)⁻¹ := by group
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [k2]
    refine ⟨hh, ?_⟩
    have : h = g₀ * (g₀⁻¹ * g * (h⁻¹ * g)⁻¹) := by group
    rw [this]
    exact (Gal L).mul_mem hg ((Gal L).mul_mem (Subgroup.mem_inf.1 hg2).1 ((Gal L).inv_mem hL))
  · have := o.gh.hom h hh' _ hM'
    rw [mul_inv_cancel_left, e1, mul_one] at this
    rw [← this, e]
  · rw [eq]; exact (Gal _).mul_mem (Subgroup.mem_inf.1 hg2).2 ((Gal _).inv_mem e2)

theorem mid (o : Out pol L L' M N₁ a r r' rt) (hT : Tower) (hI : Interp) [Finite (Lam (OE E) x N)]
    (h1 : L' ≤ L'') (h2 : Fd L'') (h3 : LinearlyDisjointFromGalois (kp L') (kp L'') M) (g1 : IsBlockInducedHom pol L (Gal (kp L)) a r)
    (g2 : IsBlockInducedHom pol L (Gal (kp L)) a r') (hx : ∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j)
    {κ : Type} [Finite κ] (hh : κ → G) (hH : ∀ k, hh k ∈ CyclotomicTowerGroup l L) {σ : G} (hσ : σ ∈ Gal L)
    (s1 : HasScalarDiagonalBlocks (r σ)) (s2 : HasScalarDiagonalBlocks (r' σ))
    (hcor : ∀ (σ₀ g : G) (H : Subgroup G), σ⁻¹ * σ₀ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) → g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) →
      σ₀ ^ Nat.card (BlockMatrix₃ m (Lam (OE E) x N))ˣ ∈ H → (∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H) →
      ∃ τ ∈ H, ∀ n : ℕ, g * τ⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n))) :
    ∃ (u : ℕ) (h : Fin u → G) (σ₀ : G) (kk : Fin u → κ), (∀ i, h i ∈ CyclotomicTowerGroup l L'') ∧ σ₀ ∈ Gal L'' ∧
      HasScalarDiagonalBlocks (rt σ₀) ∧ σ⁻¹ * σ₀ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) ∧
      (∀ i, Pth x N pol (hh (kk i) ∈ Gal L) (a (hh (kk i))) (r (hh (kk i))) (r' (hh (kk i))) (rt (h i))) ∧
      ∀ k γ, Pth x N pol (hh k ∈ Gal L) (a (hh k)) (r (hh k)) (r' (hh k)) γ → ∃ i, kk i = k ∧ rt (h i) = γ := by
  have hF : σ ∈ Gal (kp L) := gal_anti (k := kp L) inf_le_left hσ
  obtain ⟨γ₀, p₀, b₀⟩ := (hI m _ x N pol (σ ∈ Gal L) (a σ) (r σ) (r' σ) (isUnit_of_gHom g1 hF) (isUnit_of_gHom g2 hF)
    (shp_of_gHom g1 hF) (shp_of_gHom g2 hF) (hx σ hF)).2.1 hσ s1 s2
  obtain ⟨σ₀, m₀, e₀, c₀⟩ := o.lift hT h1 h2 h3 hσ p₀
  have sub : Gal L'' ≤ Gal (kp L') := fun g hg => gal_anti (k := kp L') inf_le_left (gal_anti h1 hg)
  let Hs : Subgroup G :=
    { carrier := {g | g ∈ Gal L'' ∧ rt g = 1}
      one_mem' := ⟨one_mem _, o.gh.one⟩
      mul_mem' := fun {g g'} hg hg' => ⟨mul_mem hg.1 hg'.1, by
        rw [o.gh.hom g (sub hg.1) g' (sub hg'.1), hg.2, hg'.2, mul_one]⟩
      inv_mem' := fun {g} hg => ⟨inv_mem hg.1, by
        have := o.gh.hom g (sub hg.1) _ (inv_mem (sub hg.1))
        rw [mul_inv_cancel, o.gh.one, hg.2, one_mul] at this
        exact this.symm⟩ }
  have hpow : σ₀ ^ Nat.card (BlockMatrix₃ m (Lam (OE E) x N))ˣ ∈ Hs := by
    refine ⟨pow_mem m₀ _, ?_⟩
    obtain ⟨U, hU⟩ := isUnit_of_gHom o.gh (sub m₀)
    rw [gHom_map_pow o.gh (sub m₀), ← hU, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  have hopen : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ Hs := by
    have := h2.1.fd
    have := o.fdM
    exact ⟨L'' ⊔ M, inferInstance, fun g hg => ⟨(gal_sup hg).1, ((o.ker g (sub (gal_sup hg).1)).1 (gal_sup hg).2).1⟩⟩
  have key : ∀ p : {p : κ × BlockMatrix₃ m (Lam (OE E) x N) //
      Pth x N pol (hh p.1 ∈ Gal L) (a (hh p.1)) (r (hh p.1)) (r' (hh p.1)) p.2},
      ∃ g ∈ CyclotomicTowerGroup l L'', rt g = p.1.2 := fun p => by
    obtain ⟨g, mg, eg, cg⟩ := o.lift hT h1 h2 h3 (hH p.1.1).1 p.2
    have c1 : g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) := by
      have := mul_mem (Subgroup.mem_iInf.1 (hH p.1.1).2 N₁) cg
      rwa [mul_inv_cancel_left] at this
    obtain ⟨τ, mτ, hτ⟩ := hcor σ₀ g Hs c₀ c1 hpow hopen
    have mi := Hs.inv_mem mτ
    refine ⟨g * τ⁻¹, ⟨mul_mem mg mi.1, Subgroup.mem_iInf.2 hτ⟩, ?_⟩
    rw [o.gh.hom g (sub mg) _ (sub mi.1), mi.2, mul_one, eg]
  choose f hf ef using key
  obtain ⟨u, ⟨q⟩⟩ := Finite.exists_equiv_fin {p : κ × BlockMatrix₃ m (Lam (OE E) x N) //
      Pth x N pol (hh p.1 ∈ Gal L) (a (hh p.1)) (r (hh p.1)) (r' (hh p.1)) p.2}
  refine ⟨u, fun i => f (q.symm i), σ₀, fun i => (q.symm i).1.1, fun i => hf _, m₀, e₀ ▸ b₀, c₀,
    fun i => ?_, fun k γ hγ => ⟨q ⟨(k, γ), hγ⟩, by simp, by simp [ef]⟩⟩
  rw [ef]; exact (q.symm i).2
end FramedDeformation.LinearPaths.PathMiddleStep
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPaths.AsC
open FramedDeformation.LinearPaths.EvaluationMap FramedDeformation.LinearPaths.PathMiddleStep
variable {l : ℕ} [Fact l.Prime] {E₁ : Cf l} {m N N₁ : ℕ} {x : OE E₁} {pol : Prop} {L L' L'' M : Fld}
  {a : G → OE E₁} {r r' : G → BlockMatrix₃ m (OE E₁)} {rt : G → BlockMatrix₃ m (Lam (OE E₁) x N)}

theorem blk_map {A A' : Type} (f : A → A') (X : BlockMatrix₃ m A) : (X.map f).toBlocks₁₁ = X.toBlocks₁₁.map f := rfl

theorem fin (o : Out pol L L' M N₁ a r r' rt) (hT : Tower) (hI : Interp) (hSL : SpanOfLifts) (hSW : FirstBlockSpansLieAlgebra)
    (hLam : TruncatedAndPowerSeriesRings₂) (hC : Cyclo) (h1 : L' ≤ L'') (h2 : Fd L'') (g1 : IsBlockInducedHom pol L (Gal (kp L)) a r)
    (g2 : IsBlockInducedHom pol L (Gal (kp L)) a r') (hx : ∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j)
    (x0 : x ≠ 0) (x1 : ‖(x : Ql l)‖ < 1) (xl : x ∣ (l : OE E₁)) (N0 : 0 < N) {a₁ : ℕ}
    (hh : Bool × Fin m × Fin m → G) (hH : ∀ k, hh k ∈ CyclotomicTowerGroup l L)
    (d1 : (coordinateMatrix₃ fun k => (r (hh (true, k))).toBlocks₁₁).det ∣ x ^ a₁)
    (d2 : (coordinateMatrix₃ fun k => (r' (hh (false, k))).toBlocks₁₁).det ∣ x ^ a₁)
    {u : ℕ} (h : Fin u → G) (σ₀ : G) (mσ : σ₀ ∈ Gal L'') (bσ : HasScalarDiagonalBlocks (rt σ₀))
    (eσ : ‖(x : Ql l)‖ ^ a₁ ≤ ‖eps l σ₀ - 1‖)
    (all : ∀ k γ, Pth x N pol (hh k ∈ Gal L) (a (hh k)) (r (hh k)) (r' (hh k)) γ → ∃ i, rt (h i) = γ)
    {E : Cf l} (hE : E₁ ≤ E) (fE : FiniteDimensional ℚ_[l] E) (x' ϖ : OE E) (N' : ℕ) (a' : G → OE E)
    (q q' : G → BlockMatrix₃ m (OE E)) (ex : upO hE x = x') (hϖ : ϖ ^ N' ∣ x' ^ N)
    (ea : ∀ g ∈ Gal (kp L''), a' g = upO hE (a g))
    (eq : ∀ g ∈ Gal (kp L''), ∀ i j, q g i j = upO hE (r g i j) ∧ q' g i j = upO hE (r' g i j)) :
    ∃ (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N' A.R) (a₀' a₁' : OPt A)
        (rt' : G → BlockMatrix₃ m Λ.R) (ε : G → Λ.R), IsDisc A t ∧ a₀' t = x' ∧ a₁' t = 0 ∧ Finite Λ.R ∧
        (l : Λ.R) ^ N = 0 ∧ IsContinuousLift pol L'' a' q' (Gal (kp L'')) Λ rt' ∧
        (∀ g ∈ Gal (kp L''), g ∈ Gal M → rt' g = 1) ∧
        (∀ g ∈ Gal (kp L''), ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt' g i i') →
          q' g i i' - a₀' s ∈ spanAlgebraMapPow ϖ N' (OE E) ∧ q g i i' - a₁' s ∈ spanAlgebraMapPow ϖ N' (OE E)) ∧
        (∀ g ∈ Gal (kp L''), ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N = 1 → g ζ = ζ ^ n) → ε g = n) ∧
        (∀ w : Omg m pol → Λ.R, algebraMap _ Λ.R x' ^ (a₁ + 2) • w ∈ Submodule.span Λ.R
          {y | ∃ g ∈ Gal (kp L''), ∃ i b, y = adW pol rt' g *ᵥ eW pol (fun _ : Fin 1 => 1) rt' (h i) b}) ∧
        adW pol rt' σ₀ = 1 ∧ ε σ₀ - 1 ∣ algebraMap _ Λ.R x' ^ (a₁ + 2) := by
  have xc : (x' : Ql l) = x := by rw [← ex]; rfl
  have x0' : x' ≠ 0 := fun e => x0 (Subtype.ext (by rw [← xc, e]; rfl))
  obtain ⟨fi, hA⟩ := hLam l E x' ϖ N N' fE x0' (xc ▸ x1) N0
  obtain ⟨A, Λ, t, e, j, a₀, a₁', dA, t0, t1, sm, ends⟩ := hA hϖ
  let b := bcL (upO hE) x x' ex N
  let κ : Lam (OE E₁) x N →+* Λ.R := (e : Lam (OE E) x' N →+* Λ.R).comp b
  have κa : ∀ o, κ (algebraMap _ _ o) = algebraMap _ Λ.R (upO hE o) := fun o => by
    change e (b _) = _
    rw [truncatedBaseChange_algebraMap, e.commutes]
  have κs : κ (sVar x N) = e (sVar x' N) := by
    change e (b _) = _
    rw [truncatedBaseChange_sVar]
  obtain ⟨k1, k1'⟩ := hT.2.2.2.1 L' L'' o.fd' h2 h1
  obtain ⟨k2, k2'⟩ := hT.2.2.2.1 L L'' o.fd h2 (o.le.trans h1)
  have s1 : Gal (kp L'') ≤ Gal (kp L') := gal_anti k1
  have gh : IsBlockInducedHom pol L'' (Gal (kp L'')) (fun g => algebraMap _ Λ.R (a' g)) fun g => (rt g).map κ :=
    gHom_map_restrict o.gh κ s1 (fun g hg => by rw [k1']; exact ⟨fun y => y.2, fun y => ⟨hg, y⟩⟩)
      fun g hg => by rw [κa, ea g hg]
  have xm : algebraMap _ Λ.R x' ∈ maximalIdeal Λ.R := Λ.lam x' (xc ▸ x1)
  have xN : algebraMap _ Λ.R x' ^ N = 0 := by rw [← ex, ← κa, ← map_pow, x_pow, map_zero]
  have lN : (l : Λ.R) ^ N = 0 := by
    obtain ⟨c, hc⟩ := xl
    have : (l : Λ.R) = algebraMap _ Λ.R x' * algebraMap _ Λ.R (upO hE c) := by
      rw [← ex, ← map_mul, ← map_mul, ← hc, map_natCast, map_natCast]
    rw [this, mul_pow, xN, zero_mul]
  have triv : ∀ g ∈ Gal (kp L''), g ∈ Gal M → (rt g).map κ = 1 := fun g hg hM => by
    rw [((o.ker g (s1 hg)).1 hM).1]; exact Matrix.map_one _ (map_zero κ) (map_one κ)
  obtain ⟨w1, w2⟩ := hSW m Λ.R pol L'' _ _ _ gh
  have mσ' : σ₀ ∈ Gal (kp L'') := gal_anti (k := kp L'') inf_le_left mσ
  refine ⟨A, Λ, t, j, a₀, a₁', fun g => (rt g).map κ, fun g => algebraMap _ _ (integralCyclotomicChar E g), dA, t0, t1,
    Finite.of_equiv _ e.toEquiv, lN, ⟨gh, fun K => ⟨M, o.fdM, fun g hg hM i i' => ?_⟩, fun g hg i i' => ?_⟩,
    triv, fun g hg i i' s hs => ?_, fun g _ n hn => ?_, ?_, (w2 σ₀ mσ' mσ (hasScalarDiagonalBlocks_map κ bσ)).1, ?_⟩
  · rw [triv g hg hM, sub_self]; exact zero_mem _
  · obtain ⟨c, hc⟩ := map_dvd κ ((o.pth g (s1 hg)).2.2 i i')
    rw [map_sub, map_sub, map_pow, κa, κa, κs, ex, ← (eq g hg i i').2] at hc
    change κ (rt g i i') - _ ∈ _
    rw [hc]
    exact Ideal.mul_mem_right _ _ (sub_mem sm (Ideal.pow_mem_of_mem _ xm 2 two_pos))
  · have p := o.pth g (s1 hg)
    have p1 := map_dvd b (p.2.1 i i')
    have p2 := map_dvd b (p.2.2 i i')
    rw [map_sub, truncatedBaseChange_sVar, truncatedBaseChange_algebraMap, ← (eq g hg i i').1] at p1
    rw [map_sub, map_sub, map_pow, truncatedBaseChange_sVar, truncatedBaseChange_algebraMap, truncatedBaseChange_algebraMap, ex, ← (eq g hg i i').2] at p2
    exact ⟨(ends _ _ s hs).2 p2, (ends _ _ s hs).1 p1⟩
  · have l0 : (l : OE E) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    obtain ⟨c, hc⟩ : (l : OE E) ^ N ∣ integralCyclotomicChar E g - n := dvd_of_nrm l0 (by simpa [integralCyclotomicChar] using (hC l).2.1 N n g hn)
    have := congrArg (algebraMap _ Λ.R) hc
    rw [map_sub, map_mul, map_pow, map_natCast, map_natCast, lN, zero_mul, sub_eq_zero] at this
    exact this
  · have cj : ∃ c ∈ Gal (kp L''), c ∉ Gal L'' := by
      obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
      obtain ⟨c, hc⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
        (NumberField.ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
      have : GreenbergWilesCohomology.Conj c.symm := ⟨φ, fun y => congrArg (fun f : Qb →+* ℂ => f y) hc⟩
      exact ⟨_, ((hT.2.2.2.2.1 L'' h2).2 _ this).1, h2.1.cx _ this⟩
    refine w1 u h _ cj ?_
    have hF : ∀ k, hh k ∈ Gal (kp L) := fun k => gal_anti (k := kp L) inf_le_left (hH k).1
    have I := fun k => hI m _ x N pol (hh k ∈ Gal L) (a (hh k)) (r (hh k)) (r' (hh k)) (isUnit_of_gHom g1 (hF k))
      (isUnit_of_gHom g2 (hF k)) (shp_of_gHom g1 (hF k)) (shp_of_gHom g2 (hF k)) (hx _ (hF k))
    choose γ hγ using fun k => (I k).1
    have mem : ∀ k γ', Pth x N pol (hh k ∈ Gal L) (a (hh k)) (r (hh k)) (r' (hh k)) γ' →
        γ'.toBlocks₁₁.map κ ∈ Set.range fun i => ((rt (h i)).map κ).toBlocks₁₁ := fun k γ' p => by
      obtain ⟨i, hi⟩ := all k γ' p
      exact ⟨i, by rw [← hi]; rfl⟩
    let f : OE E₁ →+* Λ.R := κ.comp (algebraMap _ _)
    have fx : f x = algebraMap _ Λ.R x' := by change κ _ = _; rw [κa, ex]
    refine hSL m a₁ Λ.R _ (κ (sVar x N)) _ (fun k => (γ (true, k)).toBlocks₁₁.map κ)
      (fun k => (γ (false, k)).toBlocks₁₁.map κ) (fun k => (r (hh (true, k))).toBlocks₁₁.map f)
      (fun k => (r' (hh (false, k))).toBlocks₁₁.map f) (fun k => ⟨mem _ _ (hγ _), mem _ _ (hγ _)⟩)
      (fun k i i' => ⟨?_, ?_⟩) ?_ ?_ fun k => ?_
    · have := map_dvd κ ((hγ (true, k)).2.1 (Sum.inl i) (Sum.inl i'))
      rw [map_sub] at this; exact this
    · have := map_dvd κ ((hγ (false, k)).2.2 (Sum.inl i) (Sum.inl i'))
      rw [map_sub, map_sub, map_pow] at this
      rw [← fx]; exact this
    · rw [det_crdM_map, ← fx, ← map_pow]; exact map_dvd f d1
    · rw [det_crdM_map, ← fx, ← map_pow]; exact map_dvd f d2
    · obtain ⟨u1, u2⟩ := ((I (true, k)).2.2.2 _ (hγ _)).2 (hH _).1
      refine ⟨u1.map κ.mapMatrix, fun i i' => ?_⟩
      obtain ⟨γ', p, e'⟩ := u2 (Matrix.single i i' 1)
      have := mem _ _ p
      rw [e', Matrix.map_mul] at this
      have q : (1 + (sVar x N * (sVar x N - algebraMap (OE E₁) _ x ^ 2)) •
          (Matrix.single i i' 1 : Matrix (Fin m) (Fin m) (Lam (OE E₁) x N))).map κ =
          1 + (κ (sVar x N) * (κ (sVar x N) - algebraMap _ Λ.R x' ^ 2)) • Matrix.single i i' 1 := by
        ext s s'
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.single_apply,
          smul_eq_mul, map_add, map_mul, map_sub, map_pow, κa, ex]
        split_ifs <;> simp
      rw [q] at this
      exact this
  · have xp : 0 < ‖(x : Ql l)‖ := norm_pos_iff.2 fun e => x0 (Subtype.ext e)
    have n0 : integralCyclotomicChar E σ₀ - 1 ≠ 0 := fun e => by
      have : eps l σ₀ - 1 = 0 := by simpa [integralCyclotomicChar] using congrArg (fun o : OE E => (o : Ql l)) e
      rw [this, norm_zero] at eσ
      exact absurd eσ (not_le.2 (pow_pos xp _))
    have : integralCyclotomicChar E σ₀ - 1 ∣ x' ^ (a₁ + 2) := dvd_of_nrm n0 (by
      have : ‖(x : Ql l)‖ ^ (a₁ + 2) ≤ ‖(x : Ql l)‖ ^ a₁ := pow_le_pow_of_le_one xp.le x1.le (by omega)
      simpa [integralCyclotomicChar, xc] using this.trans eσ)
    have := map_dvd (algebraMap _ Λ.R) this
    rwa [map_sub, map_one, map_pow] at this
end FramedDeformation.LinearPaths.AsC
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPaths.PathExistence
open FramedDeformation.LinearPaths.EvaluationMap FramedDeformation.LinearPaths.PathMiddleStep FramedDeformation.LinearPaths.AsC
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
theorem apply_eq_coe_of_agr {E : Cf l} {H : Subgroup G} {r : G → BlockMatrix₃ m (OE E)} {R : G → BlockMatrix₃ m (Ql l)} (h : AgreesOn₂ H r R)
    {g : G} (hg : g ∈ H) (i j) : R g i j = (r g i j : Ql l) := by rw [← h g hg]; rfl

theorem pathEx_of (hPk : Pick) (hPL : PLift) (hT : Tower) (hI : Interp) (hSL : SpanOfLifts) (hSW : FirstBlockSpansLieAlgebra)
    (hLam : TruncatedAndPowerSeriesRings₂) (hC : Cyclo) (hP : Pert) : FramedDeformation.T.PathEx := by
  intro l _ m pol L B a R R' pr
  obtain ⟨E₁, x, a₁, a', r, r', hb, hb', σ, fE, x0, x1, xl, ea, ar, ar', g1, g2, sy, hx, hH, d1, d2, mσ, s1, s2,
    e1, e2⟩ := hPk l m pol L B a R R' pr
  have xp : 0 < ‖(x : Ql l)‖ := norm_pos_iff.2 fun e => x0 (Subtype.ext e)
  refine ⟨x, a₁ + 2, fun e => x0 (Subtype.ext e), x1, fun g hg i j => ?_, fun N Y fY gY => ?_⟩
  · rw [apply_eq_coe_of_agr ar hg, apply_eq_coe_of_agr ar' hg]
    simpa using nrm_pow_of_dvd (hx g hg i j)
  obtain ⟨Ns, hN, hN'⟩ : ∃ Ns, N ≤ Ns ∧ a₁ < Ns := ⟨max N (a₁ + 1), by omega, by omega⟩
  have N0 : 0 < Ns := by omega
  have fi := (hLam l E₁ x x Ns 0 fE x0 x1 N0).1
  have lt : ‖(x : Ql l)‖ ^ Ns < ‖(x : Ql l)‖ ^ a₁ := pow_lt_pow_right_of_lt_one₀ xp x1 hN'
  obtain ⟨N₁, -, c1, c2⟩ := (hC l).2.2.2 (‖(x : Ql l)‖ ^ a₁) (Nat.card (BlockMatrix₃ m (Lam (OE E₁) x Ns))ˣ)
    (pow_pos xp _) Nat.card_pos
  obtain ⟨K, fK, hK⟩ := pr.cont (‖(x : Ql l)‖ ^ Ns) (pow_pos xp _)
  have one_ap : ∀ (X : BlockMatrix₃ m (OE E₁)) i j, (((X - 1) i j : OE E₁) : Ql l) =
      (X i j : Ql l) - (1 : BlockMatrix₃ m (Ql l)) i j := fun X i j => by
    simp only [Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> simp
  obtain ⟨L', M, rt, tw, fd', dj, fM, gM, lM, ker, gh, pth, onto⟩ := hPL l E₁ m Ns N₁ x pol L Y a' r r' fE pr.pos
    x0 x1 N0 pr.fd fY gY g1 g2 sy ⟨K, fK, fun g hg hk i j => by
      obtain ⟨p1, p2⟩ := hK g hg hk i j
      rw [Matrix.sub_apply, apply_eq_coe_of_agr ar hg, ← one_ap] at p1
      rw [Matrix.sub_apply, apply_eq_coe_of_agr ar' hg, ← one_ap] at p2
      exact ⟨dvd_of_nrm (pow_ne_zero _ x0) (by simpa using p1), dvd_of_nrm (pow_ne_zero _ x0) (by simpa using p2)⟩⟩ hx
  have le := hT.2.2.1 L L' tw
  have o : Out pol L L' M N₁ a' r r' rt := ⟨pr.fd, fd', le, fM, gM, lM, ker, gh, pth, onto⟩
  have sF : Gal (kp L') ≤ Gal (kp L) := gal_anti (hT.2.2.2.1 L L' pr.fd fd' le).1
  have near : ∀ g ∈ Gal (kp L'), ∀ g₀ ∈ Gal (kp L), Pth x Ns pol (g₀ ∈ Gal L) (a' g₀) (r g₀) (r' g₀) (rt g) →
      ∀ i j, ‖R g₀ i j - R g i j‖ ≤ ‖(x : Ql l)‖ ^ Ns ∧ ‖R' g₀ i j - R' g i j‖ ≤ ‖(x : Ql l)‖ ^ Ns :=
    fun g hg g₀ h₀ p i j => by
      obtain ⟨p1, p2⟩ := pth_cong p (pth g hg) i j
      rw [apply_eq_coe_of_agr ar h₀, apply_eq_coe_of_agr ar' h₀, apply_eq_coe_of_agr ar (sF hg), apply_eq_coe_of_agr ar' (sF hg)]
      exact ⟨by simpa using nrm_pow_of_dvd p1, by simpa using nrm_pow_of_dvd p2⟩
  have int : ∀ g ∈ Gal (kp L), ∀ i j, ‖R g i j‖ ≤ 1 ∧ ‖R' g i j‖ ≤ 1 := fun g hg i j => by
    rw [apply_eq_coe_of_agr ar hg, apply_eq_coe_of_agr ar' hg]; exact ⟨nrm_le _, nrm_le _⟩
  refine ⟨L', M, Ns, E₁, tw, fd', dj, fM, gM, lM, fE, (mem_coefficientRing_iff.1 x.2).1, fun g hg i j => ?_,
    fun L'' h1 h2 h3 => ?_⟩
  · have hg' : g ∈ Gal (kp L') := gal_anti gM.1 hg
    have p := pth 1 (one_mem _)
    rw [gh.one, ← ((ker g hg').1 hg).1] at p
    obtain ⟨p1, p2⟩ := near g hg' 1 (one_mem _) p i j
    rw [pr.gh.one, norm_sub_rev] at p1
    rw [pr.gh'.one, norm_sub_rev] at p2
    have := pow_le_pow_of_le_one xp.le x1.le hN
    exact ⟨p1.trans this, p2.trans this⟩
  let hh : Bool × Fin m × Fin m → G := fun k => if k.1 then hb k.2 else hb' k.2
  have hH' : ∀ k, hh k ∈ CyclotomicTowerGroup l L ∧ ‖(x : Ql l)‖ ^ a₁ ≤ ‖(R' (hh k)).toBlocks₁₁.charpoly.discr‖ := by
    rintro ⟨_ | _, k⟩
    · exact ⟨(hH k).2.1, (hH k).2.2.2⟩
    · exact ⟨(hH k).1, (hH k).2.2.1⟩
  have epsq : ∀ σ₀ : G, σ⁻¹ * σ₀ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) → ‖eps l σ₀ - 1‖ = ‖eps l σ - 1‖ := fun σ₀ h => by
    have q := ((hC l).1 N₁ σ σ₀ h).trans_lt (c1.trans_le e1)
    have : eps l σ₀ - 1 = (eps l σ - 1) + -(eps l σ - eps l σ₀) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact q.ne'), norm_neg,
      max_eq_left q.le]
  obtain ⟨u, h, σ₀, kk, mh, m₀, b₀, c₀, ph, all⟩ := mid o hT hI h1 h2 h3 g1 g2 hx hh (fun k => (hH' k).1) mσ s1 s2
    fun σ₀ g H q1 q2 q3 q4 => c2 σ₀ g H (epsq σ₀ q1 ▸ e1) (epsq σ₀ q1 ▸ e2) q2 q3 q4
  have sub : Gal L'' ≤ Gal (kp L') := fun g hg => gal_anti (k := kp L') inf_le_left (gal_anti h1 hg)
  have hF : ∀ k, hh k ∈ Gal (kp L) := fun k => gal_anti (k := kp L) inf_le_left (hH' k).1.1
  have pick : ∀ k, ∃ i, ∀ s t, ‖R (hh k) s t - R (h i) s t‖ ≤ ‖(x : Ql l)‖ ^ Ns ∧
      ‖R' (hh k) s t - R' (h i) s t‖ ≤ ‖(x : Ql l)‖ ^ Ns := fun k => by
    obtain ⟨γ, hγ⟩ := (hI m _ x Ns pol (hh k ∈ Gal L) (a' (hh k)) (r (hh k)) (r' (hh k)) (isUnit_of_gHom g1 (hF k))
      (isUnit_of_gHom g2 (hF k)) (shp_of_gHom g1 (hF k)) (shp_of_gHom g2 (hF k)) (hx _ (hF k))).1
    obtain ⟨i, -, hi⟩ := all k γ hγ
    exact ⟨i, near _ (sub (mh i).1) _ (hF k) (hi ▸ hγ)⟩
  choose ix hix using pick
  have detq : ∀ (q : G → BlockMatrix₃ m (OE E₁)) (Q : G → BlockMatrix₃ m (Ql l)) (b : Bool), AgreesOn₂ (Gal (kp L)) q Q →
      (coordinateMatrix₃ fun k => (q (hh (b, k))).toBlocks₁₁).det ∣ x ^ a₁ →
      ‖(x : Ql l)‖ ^ Ns < ‖(coordinateMatrix₃ fun k => (Q (hh (b, k))).toBlocks₁₁).det‖ := fun q Q b aq d => by
    have : (fun k => (Q (hh (b, k))).toBlocks₁₁) =
        fun k => (q (hh (b, k))).toBlocks₁₁.map (OE E₁).subtype := funext fun k => by rw [← aq _ (hF _)]; rfl
    rw [this, det_crdM_map]
    exact lt.trans_le (by simpa using nrm_of_dvd d)
  refine ⟨u, h, σ₀, (ix (true, ⟨0, pr.pos⟩, ⟨0, pr.pos⟩)).pos, mh, m₀, fun g hg => ?_, fun i g hg => ?_, ?_, ?_, ?_⟩
  · have mg := sub hg
    have m0 := sub m₀
    refine (ker _ (mul_mem (mul_mem (mul_mem m0 mg) (inv_mem m0)) (inv_mem mg))).2 ⟨?_, (hC l).2.2.1 _ _ _⟩
    exact ((hSW m _ pol L' _ _ rt gh).2 σ₀ m0 (gal_anti h1 m₀) b₀).2 g mg (gal_anti h1 hg)
  · have hg' : g ∈ Gal (kp L') := gal_anti gM.1 hg
    have mi := sub (mh i).1
    have p := ph i
    rw [← mul_one (rt (h i)), ← ((ker g hg').1 hg).1, ← gh.hom _ mi _ hg'] at p
    have n := near _ (mul_mem mi hg') _ (hF (kk i)) p
    rw [(hP l m (‖(x : Ql l)‖ ^ Ns)).1 (R' (hh (kk i))).toBlocks₁₁ (R' (h i * g)).toBlocks₁₁
      (fun s t => ⟨(int _ (hF _) _ _).2, (int _ (sF (mul_mem mi hg')) _ _).2, (n _ _).2⟩)
      (lt.trans_le (hH' _).2)]
    exact (pow_le_pow_of_le_one xp.le x1.le (by omega)).trans (hH' _).2
  · rw [eq_top_iff, ← (hP l m (‖(x : Ql l)‖ ^ Ns)).2 (fun k => (R (hh (true, k))).toBlocks₁₁)
      (fun k => (R (h (ix (true, k)))).toBlocks₁₁)
      (fun k s t => ⟨(int _ (hF _) _ _).1, (int _ (sF (sub (mh _).1)) _ _).1, (hix _ _ _).1⟩)
      (detq r R true ar d1)]
    exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, mh _, rfl⟩)
  · rw [eq_top_iff, ← (hP l m (‖(x : Ql l)‖ ^ Ns)).2 (fun k => (R' (hh (false, k))).toBlocks₁₁)
      (fun k => (R' (h (ix (false, k)))).toBlocks₁₁)
      (fun k s t => ⟨(int _ (hF _) _ _).2, (int _ (sF (sub (mh _).1)) _ _).2, (hix _ _ _).2⟩)
      (detq r' R' false ar' d2)]
    exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, mh _, rfl⟩)
  intro E hE fE' x' ϖ N' a'' q q' ex hϖ ea' aq aq'
  have s2' : Gal (kp L'') ≤ Gal (kp L) := (gal_anti (hT.2.2.2.1 L' L'' fd' h2 h1).1).trans sF
  exact fin o hT hI hSL hSW hLam hC h1 h2 g1 g2 hx x0 x1 xl N0 hh (fun k => (hH' k).1) d1 d2 h σ₀ m₀ b₀
    (epsq σ₀ c₀ ▸ e1) (fun k γ p => (all k γ p).imp fun _ y => y.2) hE fE' x' ϖ N' a'' q q'
    (Subtype.ext ex.symm) (hϖ.trans (pow_dvd_pow _ hN))
    (fun g hg => Subtype.ext (by rw [ea' g hg, coe_integersInclusion, ea g (s2' hg)]))
    fun g hg i j => ⟨Subtype.ext (by rw [coe_integersInclusion, ← apply_eq_coe_of_agr aq hg, apply_eq_coe_of_agr ar (s2' hg)]),
      Subtype.ext (by rw [coe_integersInclusion, ← apply_eq_coe_of_agr aq' hg, apply_eq_coe_of_agr ar' (s2' hg)])⟩
end FramedDeformation.LinearPaths.PathExistence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial Filter Topology FramedDeformation.LinearPaths.EvaluationMap

noncomputable section
namespace FramedDeformation.LpPiA
section
variable {m : ℕ} {A A' : Type} [CommRing A] [CommRing A']
theorem toBlocks_inl_inl_mul (X Y : BlockMatrix₃ m A) : (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  ext i j; simp [Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Fintype.sum_sum_type]
theorem toBlocks_inr_inr_mul (X Y : BlockMatrix₃ m A) : (X * Y).toBlocks₂₂ = X.toBlocks₂₁ * Y.toBlocks₁₂ + X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  ext i j; simp [Matrix.mul_apply, Matrix.toBlocks₂₂, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Fintype.sum_sum_type]
theorem toBlocks_inr_inl_mul (X Y : BlockMatrix₃ m A) : (X * Y).toBlocks₂₁ = X.toBlocks₂₁ * Y.toBlocks₁₁ + X.toBlocks₂₂ * Y.toBlocks₂₁ := by
  ext i j; simp [Matrix.mul_apply, Matrix.toBlocks₂₂, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Fintype.sum_sum_type]
theorem toBlocks_inl_inl_one : (1 : BlockMatrix₃ m A).toBlocks₁₁ = 1 := by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
theorem toBlocks_inr_inr_one : (1 : BlockMatrix₃ m A).toBlocks₂₂ = 1 := by ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
theorem gHom_of_map_injective {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {a' : G → A'} {r : G → BlockMatrix₃ m A}
    {R : G → BlockMatrix₃ m A'} (f : A →+* A') (inj : Function.Injective f) (h : IsBlockInducedHom pol L H a' R)
    (ha : ∀ g ∈ H, f (a g) = a' g) (hr : ∀ g ∈ H, (r g).map f = R g) : IsBlockInducedHom pol L H a r := by
  have mi : ∀ {p q : Type} {X Y : Matrix p q A}, X.map f = Y.map f → X = Y := fun e => Matrix.map_injective inj e
  have z : ∀ {X : Matrix (Fin m) (Fin m) A}, X.map f = 0 → X = 0 := fun e =>
    mi (e.trans (Matrix.map_zero _ (map_zero f)).symm)
  refine ⟨fun g hg g' hg' => mi ?_, mi ?_, fun g hg hl => ?_, fun g hg hl => ?_, fun hp g hg => mi ?_⟩
  · rw [Matrix.map_mul, hr _ (mul_mem hg hg'), hr g hg, hr g' hg', h.hom g hg g' hg']
  · rw [hr 1 (one_mem _), h.one, Matrix.map_one _ (map_zero f) (map_one f)]
  · have := h.ev g hg hl
    rw [← hr g hg] at this
    exact ⟨z this.1, z this.2⟩
  · have := h.od g hg hl
    rw [← hr g hg] at this
    exact ⟨z this.1, z this.2⟩
  · have := h.orth hp g hg
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hr g hg, map_splitSymmetricForm₂, this, ← ha g hg, ← map_splitSymmetricForm₂ f]
    ext i j; simp
end
theorem basis_of {m : ℕ} {F ι : Type} [Field F] (v : ι → Matrix (Fin m) (Fin m) F) (S : Set ι)
    (h : Submodule.span F (v '' S) = ⊤) :
    ∃ k : Fin m × Fin m → ι, (∀ i, k i ∈ S) ∧ (FramedDeformation.LinearPaths.coordinateMatrix₃ fun i => v (k i)).det ≠ 0 := by
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' F fun s : S => v s
  have : Finite κ := li.finite
  have := Fintype.ofFinite κ
  have e : (Set.range fun s : S => v s) = v '' S := by ext; simp
  rw [e, h] at sp
  have c := Module.finrank_eq_card_basis (Module.Basis.mk li sp.ge)
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← Fintype.card_prod] at c
  let q := Fintype.equivOfCardEq c
  refine ⟨fun i => a (q i), fun i => (a (q i)).2, ?_⟩
  let u : Matrix (Fin m) (Fin m) F →ₗ[F] (Fin m × Fin m → F) :=
    { toFun := fun X ij => X ij.1 ij.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have := (li.comp q q.injective).map' u (LinearMap.ker_eq_bot'.2 fun X hX => by
    ext i j; exact congrFun hX (i, j))
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 this)).ne_zero
theorem discr_ne {m : ℕ} {F : Type} [Field F] [CharZero F] (hm : 0 < m) (X : Matrix (Fin m) (Fin m) F)
    (h : X.charpoly.Separable) : X.charpoly.discr ≠ 0 := fun e => by
  have h1 := resultant_deriv (f := X.charpoly) (by simpa using hm)
  rw [e, mul_zero, ← natDegree_derivative] at h1
  exact (resultant_eq_zero_iff.1 h1).2 h
variable {l : ℕ} [Fact l.Prime]
theorem eps_pow (g : G) (k : ℕ) : eps l (g ^ k) = eps l g ^ k := by
  induction k with
  | zero =>
    have : (1 : G).toRingEquiv = 1 := rfl
    simp [eps, this]
  | succ k ih => rw [pow_succ, pow_succ, LocalLiftingRing.B.eps_mul, ih]
theorem eps_small (g : G) : ∃ k : ℕ, 0 < k ∧ ‖eps l g ^ k - 1‖ ≤ ‖(l : Ql l)‖ ^ 2 := by
  let u : ℤ_[l]ˣ := cyclotomicCharacter Qb l g.toRingEquiv
  refine ⟨Nat.card (ZMod (l ^ 2))ˣ, Nat.card_pos, ?_⟩
  have h1 : (Units.map (PadicInt.toZModPow 2 : ℤ_[l] →+* _).toMonoidHom u) ^ Nat.card (ZMod (l ^ 2))ˣ = 1 :=
    pow_card_eq_one'
  have h2 : (u : ℤ_[l]) ^ Nat.card (ZMod (l ^ 2))ˣ - 1 ∈ RingHom.ker (PadicInt.toZModPow 2 : ℤ_[l] →+* _) := by
    rw [RingHom.mem_ker, map_sub, map_one, map_pow, sub_eq_zero]
    have := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val] at this
    exact this
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  have := congrArg (fun z : ℤ_[l] => algebraMap ℚ_[l] (Ql l) z) hc
  simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_natCast, map_sub,
    map_pow, map_one, map_mul, map_natCast] at this
  change ‖algebraMap ℚ_[l] (Ql l) (u : ℤ_[l]) ^ _ - 1‖ ≤ _
  rw [this, norm_mul, norm_pow, norm_algebraMap']
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
theorem contOn {m : ℕ} {H : Subgroup G} {R : G → BlockMatrix₃ m (Ql l)} (hom : IsHom H R)
    (int : ∀ g ∈ H, ∀ i j, ‖R g i j‖ ≤ 1)
    (h : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j, ‖(R g - 1) i j‖ ≤ ε)
    (i j) : ContinuousOn (fun g => R g i j) H := fun g₀ h₀ => by
  refine Metric.continuousWithinAt_iff'.2 fun ε e0 => ?_
  obtain ⟨N, fN, hN⟩ := h (ε / 2) (half_pos e0)
  have o : IsOpen ((fun g => g₀⁻¹ * g) ⁻¹' (Gal N : Set G)) :=
    (IntermediateField.fixingSubgroup_isOpen N).preimage (continuous_const.mul continuous_id)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds (by simp)), self_mem_nhdsWithin] with g h1 h2
  have m1 : g₀⁻¹ * g ∈ H := mul_mem (inv_mem h₀) h2
  have e : R g - R g₀ = R g₀ * (R (g₀⁻¹ * g) - 1) := by
    rw [Matrix.mul_sub, ← hom _ h₀ _ m1, mul_inv_cancel_left, mul_one]
  rw [dist_eq_norm, ← Matrix.sub_apply, e, Matrix.mul_apply]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos e0).le fun s _ => ?_)
    (half_lt_self e0)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (int _ h₀ _ _)).trans (hN _ m1 h1 _ _)
theorem span22 {m : ℕ} {pol : Prop} {F L : Fld} {a : G → Ql l} {R : G → BlockMatrix₃ m (Ql l)} (cm : CM F L)
    (gh : IsBlockInducedHom pol L (Gal F) a R) {c : G} (hc : c ∈ Gal F) (hc' : c ∉ Gal L) (c2 : c * c = 1)
    (h : Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' Gal L) = ⊤) :
    Submodule.span (Ql l) ((fun g => (R g).toBlocks₂₂) '' Gal L) = ⊤ := by
  obtain ⟨z1, z2⟩ := gh.od c hc hc'
  have e : (R c).toBlocks₂₁ * (R c).toBlocks₁₂ = 1 := by
    have := congrArg Matrix.toBlocks₂₂ (gh.hom c hc c hc)
    rw [c2, gh.one, toBlocks_inr_inr_one, toBlocks_inr_inr_mul, z2, mul_zero, add_zero] at this
    exact this.symm
  have key : ∀ X ∈ Submodule.span (Ql l) ((fun g => (R g).toBlocks₁₁) '' Gal L),
      (R c).toBlocks₂₁ * X * (R c).toBlocks₁₂ ∈ Submodule.span (Ql l) ((fun g => (R g).toBlocks₂₂) '' Gal L) := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨g, hg, rfl⟩ := hX
      have hF := gal_anti cm.le hg
      have n : c * g ∉ Gal L := fun y => hc' (by simpa using mul_mem y (inv_mem hg))
      refine Submodule.subset_span ⟨c * g * c, cm.two _ (mul_mem hc hF) c hc n hc', ?_⟩
      change (R (c * g * c)).toBlocks₂₂ = _
      rw [gh.hom _ (mul_mem hc hF) c hc, gh.hom c hc g hF, toBlocks_inr_inr_mul, z2, mul_zero, add_zero, toBlocks_inr_inl_mul, z2, zero_mul,
        add_zero]
    | zero => simp
    | add X Y _ _ h1 h2 => rw [mul_add, add_mul]; exact add_mem h1 h2
    | smul s X _ h1 => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1
  refine eq_top_iff.2 fun Z _ => ?_
  have := key ((R c).toBlocks₁₂ * Z * (R c).toBlocks₂₁) (h ▸ Submodule.mem_top)
  rwa [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one] at this
theorem ex_conj : ∃ c, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (NumberField.ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨c.symm, φ, fun y => congrArg (fun f : Qb →+* ℂ => f y) hc⟩
end FramedDeformation.LpPiA
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial Filter Topology FramedDeformation.LinearPaths.EvaluationMap FramedDeformation.LpPiA

noncomputable section
namespace FramedDeformation.LinearPaths
theorem AuxiliaryExistence.exs (hS : FramedDeformation.T.Scal) (hT : Tower) {l : ℕ} [Fact l.Prime] {m : ℕ} {pol : Prop} {L : Fld} {B : Finset ℕ}
    {a : G → Ql l} {R R' : G → BlockMatrix₃ m (Ql l)} (pr : Pair pol L B a R R') :
    ∃ σ ∈ Gal L, ((∃ z : Ql l, (R σ).toBlocks₁₁ = z • 1) ∧ (∃ z : Ql l, (R σ).toBlocks₂₂ = z • 1) ∧
      (∃ z : Ql l, (R' σ).toBlocks₁₁ = z • 1) ∧ ∃ z : Ql l, (R' σ).toBlocks₂₂ = z • 1) ∧
      ∀ j : ℕ, 0 < j → eps l σ ^ j ≠ 1 := by
  obtain ⟨E₀, f₀, h₀⟩ := pr.rat
  have sub : Gal L ≤ Gal (kp L) := gal_anti (k := kp L) inf_le_left
  obtain ⟨c, hc⟩ := ex_conj
  obtain ⟨cF, c2⟩ := (hT.2.2.2.2.1 L pr.fd).2 c hc
  have top : ∀ Q : G → BlockMatrix₃ m (Ql l), Submodule.span (Ql l) ((fun h => (Q h).toBlocks₁₁) '' RegSet L R') = ⊤ →
      Submodule.span (Ql l) ((fun h => (Q h).toBlocks₁₁) '' Gal L) = ⊤ := fun Q hQ =>
    eq_top_iff.2 (hQ ▸ Submodule.span_mono (Set.image_mono fun g hg => hg.1.1))
  have blk : ∀ Q : G → BlockMatrix₃ m (Ql l), IsBlockInducedHom pol L (Gal (kp L)) a Q → (∀ g ∈ Gal (kp L), ∀ i j, Q g i j ∈ OE E₀) →
      (∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal (kp L), g ∈ Gal N → ∀ i j, ‖(Q g - 1) i j‖ ≤ ε) →
      Submodule.span (Ql l) ((fun h => (Q h).toBlocks₁₁) '' RegSet L R') = ⊤ → ∀ b : Bool,
      let ρ : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => if b then (Q g).toBlocks₁₁ else (Q g).toBlocks₂₂
      IsHom (Gal L) ρ ∧ ρ 1 = 1 ∧ ContinuousOn ρ (Gal L) ∧ (∀ g ∈ Gal L, ∀ s t, ρ g s t ∈ OE E₀) ∧
        Submodule.span (Ql l) (ρ '' Gal L) = ⊤ := fun Q gh hQ cQ sQ b => by
    have co := contOn gh.hom (fun g hg i j => (mem_coefficientRing_iff.1 (hQ g hg i j)).2) cQ
    cases b
    · refine ⟨fun g hg g' hg' => ?_, by simp [gh.one, toBlocks_inr_inr_one], continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (co (Sum.inr i) (Sum.inr j)).mono sub, fun g hg s t => hQ g (sub hg) _ _,
        span22 pr.fd.1 gh cF (pr.fd.1.cx c hc) c2 (top Q sQ)⟩
      simp only [Bool.false_eq_true, if_false]
      rw [gh.hom g (sub hg) g' (sub hg'), toBlocks_inr_inr_mul, (gh.ev g (sub hg) hg).2, zero_mul, zero_add]
    · refine ⟨fun g hg g' hg' => ?_, by simp [gh.one, toBlocks_inl_inl_one], continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (co (Sum.inl i) (Sum.inl j)).mono sub, fun g hg s t => hQ g (sub hg) _ _, top Q sQ⟩
      simp only [if_true]
      rw [gh.hom g (sub hg) g' (sub hg'), toBlocks_inl_inl_mul, (gh.ev g (sub hg) hg).1, zero_mul, add_zero]
  have b1 := blk R pr.gh (fun g hg i j => ((h₀ g hg).2 i j).1)
    (fun ε e => (pr.cont ε e).imp fun _ q => ⟨q.1, fun g h1 h2 i j => (q.2 g h1 h2 i j).1⟩) pr.big
  have b2 := blk R' pr.gh' (fun g hg i j => ((h₀ g hg).2 i j).2)
    (fun ε e => (pr.cont ε e).imp fun _ q => ⟨q.1, fun g h1 h2 i j => (q.2 g h1 h2 i j).2⟩) pr.big'
  obtain ⟨σ, mσ, sc, inf⟩ := hS l E₀ L (Bool × Bool) (fun _ => m)
    (fun i g => if i.2 then ((if i.1 then R else R') g).toBlocks₁₁ else ((if i.1 then R else R') g).toBlocks₂₂)
    f₀ pr.fd.1.fd (by rintro ⟨_ | _, b⟩; exacts [b2 b, b1 b])
  exact ⟨σ, mσ, ⟨sc (true, true), sc (true, false), sc (false, true), sc (false, false)⟩, inf⟩
theorem AuxiliaryExistence.exE {l : ℕ} [Fact l.Prime] {E₀ : Cf l} (f₀ : FiniteDimensional ℚ_[l] E₀) :
    ∃ (E : Cf l) (y : Ql l), E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ y ∈ OE E ∧ y ≠ 0 ∧ ‖y‖ < 1 ∧
      ∀ z ∈ OE E₀, ‖z‖ < 1 → ‖z‖ ≤ ‖y‖ ^ 2 := by
  obtain ⟨ϖ, w0, w1, w2⟩ := LocalLiftingRing.unif f₀
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ : Ql l) two_pos
  have ny : ‖y‖ ^ 2 = ‖(ϖ : Ql l)‖ := by rw [← hy, norm_pow]
  have y0 : y ≠ 0 := fun e => w0 (by rw [← hy, e]; simp)
  have y1 : ‖y‖ < 1 := by
    by_contra c
    have q : 1 ≤ ‖y‖ ^ 2 := one_le_pow₀ (not_lt.1 c)
    rw [ny] at q
    exact absurd q (not_le.2 w1)
  have fy : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {y}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[l]) y).isIntegral
  have m1 : y ∈ IntermediateField.adjoin ℚ_[l] {y} := IntermediateField.mem_adjoin_simple_self ℚ_[l] y
  generalize IntermediateField.adjoin ℚ_[l] {y} = E₁ at fy m1
  have m2 : E₁ ≤ E₀ ⊔ E₁ := le_sup_right
  have f2 : FiniteDimensional ℚ_[l] (E₀ ⊔ E₁ : Cf l) := IntermediateField.finiteDimensional_sup E₀ E₁
  refine ⟨E₀ ⊔ E₁, y, le_sup_left, f2, mem_coefficientRing_iff.2 ⟨m2 m1, y1.le⟩, y0, y1, fun z hz h => ?_⟩
  have := nrm_of_dvd (w2 ⟨z, hz⟩ h)
  rw [ny]
  exact this
theorem AuxiliaryExistence.exf {l : ℕ} [Fact l.Prime] {E : Cf l} {H : Subgroup G} (a : G → Ql l) (h : ∀ g ∈ H, a g ∈ OE E) :
    ∃ a' : G → OE E, ∀ g ∈ H, (a' g : Ql l) = a g :=
  ⟨fun g => if hg : g ∈ H then ⟨a g, h g hg⟩ else 0, fun g hg => by simp only [dif_pos hg]⟩
theorem pick_holds (hS : FramedDeformation.T.Scal) (hT : Tower) : Pick := by
  intro l _ m pol L B a R R' pr
  obtain ⟨E₀, f₀, h₀⟩ := pr.rat
  obtain ⟨E, y, le, fE, my, y0, y1, sm⟩ := AuxiliaryExistence.exE f₀
  have yp : 0 < ‖y‖ := norm_pos_iff.2 y0
  have up : ∀ {z : Ql l}, z ∈ OE E₀ → z ∈ OE E := fun hz => mem_coefficientRing_iff.2 ⟨le (mem_coefficientRing_iff.1 hz).1, (mem_coefficientRing_iff.1 hz).2⟩
  obtain ⟨x, rfl⟩ : ∃ x : OE E, (x : Ql l) = y := ⟨⟨y, my⟩, rfl⟩
  have x0 : x ≠ 0 := fun e => y0 (congrArg Subtype.val e)
  obtain ⟨a', ea⟩ := AuxiliaryExistence.exf a fun g h => up (h₀ g h).1
  choose r₀ hr using fun i j => AuxiliaryExistence.exf (fun g => R g i j) fun g h => up ((h₀ g h).2 i j).1
  choose r₀' hr' using fun i j => AuxiliaryExistence.exf (fun g => R' g i j) fun g h => up ((h₀ g h).2 i j).2
  obtain ⟨r, er⟩ : ∃ r : G → BlockMatrix₃ m (OE E), ∀ g ∈ Gal (kp L), ∀ i j, (r g i j : Ql l) = R g i j :=
    ⟨fun g i j => r₀ i j g, fun g h i j => hr i j g h⟩
  obtain ⟨r', er'⟩ : ∃ r : G → BlockMatrix₃ m (OE E), ∀ g ∈ Gal (kp L), ∀ i j, (r g i j : Ql l) = R' g i j :=
    ⟨fun g i j => r₀' i j g, fun g h i j => hr' i j g h⟩
  have ar : AgreesOn₂ (Gal (kp L)) r R := fun g h => Matrix.ext fun i j => er g h i j
  have ar' : AgreesOn₂ (Gal (kp L)) r' R' := fun g h => Matrix.ext fun i j => er' g h i j
  have sub : Gal L ≤ Gal (kp L) := gal_anti (k := kp L) inf_le_left
  obtain ⟨h, mh, dh⟩ := basis_of _ _ pr.big
  obtain ⟨h', mh', dh'⟩ := basis_of _ _ pr.big'
  obtain ⟨σ, mσ, ⟨s1, s2, s3, s4⟩, inf⟩ := AuxiliaryExistence.exs hS hT pr
  obtain ⟨k, k0, hk⟩ := eps_small (l := l) σ
  have g1 : IsBlockInducedHom pol L (Gal (kp L)) a' r := gHom_of_map_injective (OE E).subtype Subtype.val_injective pr.gh ea ar
  have g2 : IsBlockInducedHom pol L (Gal (kp L)) a' r' := gHom_of_map_injective (OE E).subtype Subtype.val_injective pr.gh' ea ar'
  have scal : ∀ X : Matrix (Fin m) (Fin m) (OE E), (∃ z : Ql l, X.map ((↑) : OE E → Ql l) = z • 1) →
      ∃ z : OE E, X = z • 1 := fun X ⟨z, hz⟩ => ⟨X ⟨0, pr.pos⟩ ⟨0, pr.pos⟩, by
    ext i j
    have e1 := congrFun (congrFun hz i) j
    have e2 := congrFun (congrFun hz ⟨0, pr.pos⟩) ⟨0, pr.pos⟩
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, if_true, mul_one] at e1 e2 ⊢
    rw [e1, Subring.coe_mul, e2]; split_ifs <;> simp⟩
  have bs : ∀ q : G → BlockMatrix₃ m (OE E), IsBlockInducedHom pol L (Gal (kp L)) a' q → HasScalarDiagonalBlocks (q σ) → ∀ j, HasScalarDiagonalBlocks (q (σ ^ j)) :=
    fun q gh ⟨z, z', e1, e2⟩ j => by
      induction j with
      | zero => exact ⟨1, 1, by simp [gh.one, toBlocks_inl_inl_one], by simp [gh.one, toBlocks_inr_inr_one]⟩
      | succ j ih =>
        obtain ⟨w, w', q1, q2⟩ := ih
        have mj := pow_mem mσ j
        refine ⟨w * z, w' * z', ?_, ?_⟩
        · rw [pow_succ, gh.hom _ (sub mj) _ (sub mσ), toBlocks_inl_inl_mul, (gh.ev _ (sub mj) mj).1, zero_mul, add_zero, q1, e1]
          simp [smul_smul, mul_comm]
        · rw [pow_succ, gh.hom _ (sub mj) _ (sub mσ), toBlocks_inr_inr_mul, (gh.ev _ (sub mj) mj).2, zero_mul, zero_add, q2, e2]
          simp [smul_smul, mul_comm]
  have mk : ∀ (q : G → BlockMatrix₃ m (OE E)) (Q : G → BlockMatrix₃ m (Ql l)), AgreesOn₂ (Gal (kp L)) q Q →
      (∃ z : Ql l, (Q σ).toBlocks₁₁ = z • 1) → (∃ z : Ql l, (Q σ).toBlocks₂₂ = z • 1) → HasScalarDiagonalBlocks (q σ) :=
    fun q Q aq s1 s2 => by
      rw [← aq σ (sub mσ)] at s1 s2
      obtain ⟨z, e⟩ := scal (q σ).toBlocks₁₁ s1
      obtain ⟨z', e'⟩ := scal (q σ).toBlocks₂₂ s2
      exact ⟨z, z', e, e'⟩
  have ev : ∀ {z : Ql l}, z ≠ 0 → ∀ᶠ n : ℕ in atTop, ‖(x : Ql l)‖ ^ n ≤ ‖z‖ := fun hz =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one yp.le y1).eventually (ge_mem_nhds (norm_pos_iff.2 hz))
  obtain ⟨a₁, ⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩ := (((eventually_all.2 fun i => ev (discr_ne pr.pos _ (mh i).2)).and
    (eventually_all.2 fun i => ev (discr_ne pr.pos _ (mh' i).2))).and (((ev dh).and (ev dh')).and
    (ev (sub_ne_zero.2 (inf k k0))))).exists
  have dd : ∀ (q : G → BlockMatrix₃ m (OE E)) (Q : G → BlockMatrix₃ m (Ql l)) (t : Fin m × Fin m → G), AgreesOn₂ (Gal (kp L)) q Q →
      (∀ i, t i ∈ RegSet L R') → ‖(x : Ql l)‖ ^ a₁ ≤ ‖(coordinateMatrix₃ fun i => (Q (t i)).toBlocks₁₁).det‖ →
      (coordinateMatrix₃ fun i => (q (t i)).toBlocks₁₁).det ∣ x ^ a₁ := fun q Q t aq mt p => by
    have : (fun i => (Q (t i)).toBlocks₁₁) = fun i => (q (t i)).toBlocks₁₁.map (OE E).subtype :=
      funext fun i => by rw [← aq _ (sub (mt i).1.1)]; rfl
    rw [this, det_crdM_map] at p
    refine dvd_of_nrm (fun e => ?_) (by simpa using p)
    rw [e, map_zero, norm_zero] at p
    exact absurd p (not_le.2 (pow_pos yp _))
  refine ⟨E, x, a₁, a', r, r', h, h', σ ^ k, fE, x0, y1, dvd_of_nrm x0 ?_, ea, ar, ar', g1, g2,
    fun hp c hc => Subtype.ext ?_, fun g hg i j => dvd_of_nrm (pow_ne_zero _ x0) ?_,
    fun i => ⟨(mh i).1, (mh' i).1, p1 i, p2 i⟩, dd r R h ar mh p3, dd r' R' h' ar' mh' p4, pow_mem mσ k,
    bs r g1 (mk r R ar s1 s2) k,
    bs r' g2 (mk r' R' ar' s3 s4) k, by rwa [eps_pow], by rwa [eps_pow]⟩
  · have := sm (l : Ql l) (natCast_mem _ l) LocalLiftingRing.norm_l
    simpa using this.trans (pow_le_of_le_one yp.le y1.le two_ne_zero)
  · rw [ea c ((hT.2.2.2.2.1 L pr.fd).2 c hc).1, pr.sym hp c hc]; rfl
  · have := sm _ (sub_mem ((h₀ g hg).2 i j).1 ((h₀ g hg).2 i j).2) (pr.cong g hg i j)
    simpa [er g hg, er' g hg] using this
end FramedDeformation.LinearPaths
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.SpanOfDeterminantNear
def phi {m : ℕ} {A : Type} [CommRing A] (X : Matrix (Fin m) (Fin m) A) : A :=
  resultant X.charpoly X.charpoly.derivative m (m - 1)
theorem phi_map {m : ℕ} {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (X : Matrix (Fin m) (Fin m) A) :
    phi (X.map f) = f (phi X) := by
  rw [phi, phi, Matrix.charpoly_map, derivative_map, resultant_map_map]
variable {l : ℕ} [Fact l.Prime]
theorem phi_nrm {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) (Ql l)) : ‖X.charpoly.discr‖ = ‖phi X‖ := by
  have h := resultant_deriv (f := X.charpoly) (by simpa using hm)
  rw [X.charpoly_monic.leadingCoeff, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  rw [phi, h]; simp
def OO (l : ℕ) [Fact l.Prime] : Subring (Ql l) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := norm_one.le
  add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun ha => by simpa using ha
def ball (ε : ℝ) (h : 0 ≤ ε) : Ideal (OO l) where
  carrier := {x | ‖(x : Ql l)‖ ≤ ε}
  add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simpa using h
  smul_mem' := fun c x hx => by
    change ‖(c : Ql l) * x‖ ≤ ε
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans hx
theorem near {κ : Type} (F : ∀ (A : Type) [CommRing A], Matrix κ κ A → A)
    (hF : ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') X, F A' (X.map f) = f (F A X))
    {ε : ℝ} (e0 : 0 ≤ ε) (X Y : Matrix κ κ (Ql l)) (h : ∀ i j, ‖X i j‖ ≤ 1 ∧ ‖Y i j‖ ≤ 1 ∧ ‖X i j - Y i j‖ ≤ ε)
    (lt : ε < ‖F _ X‖) : ‖F _ Y‖ = ‖F _ X‖ := by
  let X' : Matrix κ κ (OO l) := fun i j => ⟨X i j, (h i j).1⟩
  let Y' : Matrix κ κ (OO l) := fun i j => ⟨Y i j, (h i j).2.1⟩
  have e : X'.map (Ideal.Quotient.mk (ball ε e0)) = Y'.map (Ideal.Quotient.mk (ball ε e0)) := by
    ext i j; exact Ideal.Quotient.eq.2 (h i j).2.2
  have q : ‖((F _ X' - F _ Y' : OO l) : Ql l)‖ ≤ ε := by
    have := hF _ _ (Ideal.Quotient.mk (ball ε e0)) X'
    rw [e, hF] at this
    exact Ideal.Quotient.eq.1 this.symm
  have x : F _ X = (F _ X' : OO l) := hF _ _ (OO l).subtype X'
  have y : F _ Y = (F _ Y' : OO l) := hF _ _ (OO l).subtype Y'
  rw [AddSubgroupClass.coe_sub, ← x, ← y] at q
  have : F _ Y = F _ X + -(F _ X - F _ Y) := by ring
  have q' := q.trans_lt lt
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact q'.ne'), norm_neg,
    max_eq_left q'.le]
theorem span_of_det {m : ℕ} {F : Type} [Field F] (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) F)
    (h : (FramedDeformation.LinearPaths.coordinateMatrix₃ Y).det ≠ 0) : Submodule.span F (Set.range Y) = ⊤ := by
  refine eq_top_iff.2 fun Z _ => ?_
  have u : IsUnit (FramedDeformation.LinearPaths.coordinateMatrix₃ Y).det := isUnit_iff_ne_zero.2 h
  let c : Fin m × Fin m → F := (fun ij : Fin m × Fin m => Z ij.1 ij.2) ᵥ* (FramedDeformation.LinearPaths.coordinateMatrix₃ Y)⁻¹
  have : Z = ∑ k, c k • Y k := by
    ext i j
    have e : c ᵥ* FramedDeformation.LinearPaths.coordinateMatrix₃ Y = fun ij : Fin m × Fin m => Z ij.1 ij.2 := by
      simp only [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ u, Matrix.vecMul_one]
    have := congrFun e (i, j)
    simp only [Matrix.vecMul, dotProduct, FramedDeformation.LinearPaths.coordinateMatrix₃, Matrix.of_apply] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact this.symm
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
end FramedDeformation.SpanOfDeterminantNear

namespace FramedDeformation.LinearPaths
open FramedDeformation.SpanOfDeterminantNear
theorem pert_holds : Pert := by
  intro l _ m ε
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun X Y _ _ => by rw [Subsingleton.elim X Y], fun X Y _ _ => Subsingleton.elim _ _⟩
  refine ⟨fun X Y h lt => ?_, fun X Y h lt => span_of_det Y ?_⟩
  · rw [phi_nrm hm] at lt ⊢
    rw [phi_nrm hm]
    exact near (fun A _ X => phi X) (fun _ _ _ _ f X => phi_map f X)
      ((norm_nonneg _).trans (h ⟨0, hm⟩ ⟨0, hm⟩).2.2) X Y h lt
  · have e0 : 0 ≤ ε := (norm_nonneg _).trans (h (⟨0, hm⟩, ⟨0, hm⟩) ⟨0, hm⟩ ⟨0, hm⟩).2.2
    have := near (fun A _ X => X.det) (fun _ _ _ _ f X => (f.map_det X).symm) e0 (coordinateMatrix₃ X) (coordinateMatrix₃ Y)
      (fun k ij => h k ij.1 ij.2) lt
    exact norm_pos_iff.1 (this ▸ e0.trans_lt lt)
end FramedDeformation.LinearPaths
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.ConjStableClosure

theorem conj_stable (K : Fld) [h : Normal ℚ K] (g : G) : ∀ k ∈ Gal K, g * k * g⁻¹ ∈ Gal K := by
  intro k hk
  have hm := (IntermediateField.normal_iff_forall_map_le').1 h
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => ?_
  have h1 : g⁻¹ y ∈ K := hm g⁻¹ ⟨y, hy, rfl⟩
  have h2 : k (g⁻¹ y) = g⁻¹ y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ h1
  change g (k (g⁻¹ y)) = y
  rw [h2]
  exact AlgEquiv.apply_symm_apply g y

theorem exists_closure (K : Fld) (hK : FiniteDimensional ℚ K) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ K ≤ M ∧ ∀ g : G, ∀ k ∈ Gal M, g * k * g⁻¹ ∈ Gal M :=
  ⟨IntermediateField.normalClosure ℚ K Qb, inferInstance, IntermediateField.le_normalClosure K,
    @conj_stable _ (normalClosure.normal ℚ K Qb)⟩

theorem conj_not_mem {L : Fld} (fd : Fd L) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∉ Gal L := by
  intro hcL
  obtain ⟨-, ⟨E₀, -, hE, d, δ, hd, hδ, hδ2⟩, -⟩ := fd
  obtain ⟨φ, hφ⟩ := hc
  have hfix : c δ = δ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hcL δ (hE hδ)
  have hre : (starRingEnd ℂ) (φ δ) = φ δ := by rw [← hφ, hfix]
  have him : (φ δ).im = 0 := Complex.conj_eq_iff_im.1 hre
  have hsq : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ2]; simp
  have hr := congrArg Complex.re hsq
  rw [pow_two, Complex.mul_re, him] at hr
  simp at hr
  have : (7 : ℝ) ≤ d := by
    have : 7 ≤ d := by omega
    exact_mod_cast this
  nlinarith [sq_nonneg (φ δ).re]

end FramedDeformation.ConjStableClosure
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace FramedDeformation.LpScSt
theorem epsInf_holds : EpsInf := by
  intro l _ L fd k hk
  obtain ⟨P, hP, hl, -, φ, hφ, -⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ L L fd
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ 1 (one_mem _) {l} (by simpa using Fact.out)
  have := hP
  refine ⟨φ, hφ.1, ?_⟩
  rw [LocalLiftingRing.B.eps_frob hP (hl l (by simp)) hφ]
  have h2 : 2 ≤ GaloisComparison.qq L P := GaloisComparison.two_le_residueCard₄ fd hP
  have : 1 < GaloisComparison.qq L P ^ k := Nat.one_lt_pow hk.ne' h2
  exact_mod_cast this.ne'
end FramedDeformation.LpScSt
end
