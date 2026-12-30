import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i)

theorem hkU_S {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₂ : 𝒢 → A) (z z₂ : 𝒢) (c : ∀ n, 𝔇.H n) (j : ℕ)
    (h : ∀ n v, hkF 𝔇 gI V Mi ac hW κ z n j v = c n • hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j v)
    (y : Pk.PlainCohomologyUltraproduct 𝔇 (Pk.finiteQuotientModule V W) j) :
    hkU 𝔇 gI V Mi ac hW κ z j y = c • hkU 𝔇 gI V Mi ac hW κ₂ z₂ j y := by
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    unfold hkU
    rw [ultraproductAddHom_mk, ultraproductAddHom_mk, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show (hkC 𝔇 gI V Mi ac hW κ z n).hm j (y n) = c n • (hkC 𝔇 gI V Mi ac hW κ₂ z₂ n).hm j (y n)
    induction y n using Submodule.Quotient.induction_on with
    | H w =>
      rw [AdditiveChainMap₂.cohomologyMap_mk₃, AdditiveChainMap₂.cohomologyMap_mk₃, ← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (h n w.1))

theorem heckeLimitOp_eq_smul (κ κ₂ : 𝒢 → A) (z z₂ : 𝒢) (c : ∀ n, 𝔇.H n) (j : ℕ)
    (o : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z) (o₂ : ∀ i, OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂)
    (h : ∀ i n v, hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ z n j v =
      c n • hkF 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) κ₂ z₂ n j v) (x : Pk.PlainCohomologyLimit 𝔇 V j) :
    hkL 𝔇 gI V Mi ac hac κ z j x = c • hkL 𝔇 gI V Mi ac hac κ₂ z₂ j x := by
  unfold hkL
  rw [dif_pos o, dif_pos o₂]
  refine Subtype.ext (funext fun W => ?_)
  show Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ z j (x.1 _)) = c • Pk.plainUltraproductMap 𝔇 _ j (hkU 𝔇 gI V Mi ac _ κ₂ z₂ j (x.1 _))
  rw [hkU_S 𝔇 gI V Mi ac _ κ κ₂ z z₂ c j (h _), map_smul]

theorem heckeLevelOp_eq_smul {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ κ₂ : 𝒢 → A) (z z₂ : 𝒢) (a : A)
    (o : OkK 𝔇 gI V Mi ac hW κ z) (o₂ : OkK 𝔇 gI V Mi ac hW κ₂ z₂)
    (h : ∀ y, quotientHeckeKernel 𝔇 gI V Mi ac hW κ z y = a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ y) (n j : ℕ) (v) :
    hkF 𝔇 gI V Mi ac hW κ z n j v = 𝔇.s n a • hkF 𝔇 gI V Mi ac hW κ₂ z₂ n j v := by
  unfold hkF
  rw [dif_pos o, dif_pos o₂]
  have hsum : quotientHeckeKernel 𝔇 gI V Mi ac hW κ z = a • quotientHeckeKernel 𝔇 gI V Mi ac hW κ₂ z₂ := funext h
  rw [heckeOperator_congr 𝔇 n _ _ _ _ o.1 o.2 (hsum ▸ o.1) (hsum ▸ o.2) hsum j v, 𝔇.hk_smul n _ _ _ o₂.1 o₂.2 a _ _ j v]

end

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem heckeKernelOp_eq_smul (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {b b₂ : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b)
    (hb₂ : IsIwahoriBiinvariantKernel m K L b₂) (a : A) (h : ∀ x, b x = a * b₂ x) (k : ℕ) (y : LocalizedLimitCohomology p 𝔇 V j) :
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y = 𝔇.alg p a • hkM p 𝔇 gI V Mi ac hac j m K L ω v b₂ k y := by
  classical
  have hL := heckeLimitOp_eq_smul 𝔇 gI V Mi ac hac _ _ _ _ (fun n => 𝔇.s n a) j (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k) (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb₂ k)
    (fun i n w => heckeLevelOp_eq_smul 𝔇 gI V Mi ac _ _ _ _ _ a (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k i) (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb₂ k i) (fun y => by
      unfold quotientHeckeKernel singlePlaceKernel; split_ifs <;> simp [h, mul_smul]) n j w)
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, hL, alg_smul_mk]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem GB_const_mul {v : Pl} {b : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b) (a : A) : IsIwahoriBiinvariantKernel m K L (fun x => a * b x) := by
  refine ⟨fun x hx y hy g => by simp only; rw [hb.1 x hx y hy g], ?_⟩
  obtain ⟨S, hS⟩ := hb.2
  exact ⟨S, fun x hx => hS x fun h => hx (by simp [h])⟩

theorem heckeKernelOp_succ (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {b : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b)
    (cv : A) (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x) (k : ℕ)
    (hk : ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) (y : LocalizedLimitCohomology p 𝔇 V j) :
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b (k + 1) y = 𝔇.alg p cv • hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y := by
  have hL := heckeLimitOp_eq_smul 𝔇 gI V Mi ac hac _ _ _ _ (fun n => 𝔇.s n cv) j (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb (k + 1)) (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k)
    (fun i n w => heckeLevelOp_eq_smul 𝔇 gI V Mi ac _ _ _ _ _ cv (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb (k + 1) i) (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k i) (fun y => by
      rw [pow_succ']
      exact quotientHeckeKernel_mul_eq_smul 𝔇 gI V Mi ac _ _ _ _ _ cv hcv hk y) n j w)
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, hL, alg_smul_mk]

theorem torsion_heckeKernelOp_eq_of_pow_mul_eq (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {b b' : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b)
    (hb' : IsIwahoriBiinvariantKernel m K L b') (M : ℕ) (h : ∀ x, (p : A) ^ M * b x = (p : A) ^ M * b' x) (k : ℕ) (y : LocalizedLimitCohomology p 𝔇 V j) :
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y = hkM p 𝔇 gI V Mi ac hac j m K L ω v b' k y := by
  have h1 := heckeKernelOp_eq_smul p 𝔇 hac j hs (GB_const_mul hb ((p : A) ^ M)) hb ((p : A) ^ M) (fun x => rfl) k y
  have h2 := heckeKernelOp_eq_smul p 𝔇 hac j hs (GB_const_mul hb ((p : A) ^ M)) hb' ((p : A) ^ M) h k y
  rw [h1] at h2
  have hu : IsUnit (𝔇.alg p ((p : A) ^ M)) := by rw [map_pow]; exact (alg_p_unit p 𝔇).pow M
  exact hu.smul_left_cancel.1 h2

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A : Type} [CommRing A] (p : ℕ) {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {v : Pl}

theorem exists_uniform_pow_mul_eq {b b' : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b) (hb' : IsIwahoriBiinvariantKernel m K L b')
    (h : ∀ x, algebraMap A (Ap A p) (b x) = algebraMap A (Ap A p) (b' x)) :
    ∃ M : ℕ, ∀ x, (p : A) ^ M * b x = (p : A) ^ M * b' x := by
  classical
  obtain ⟨S, hS⟩ := hb.2
  obtain ⟨S', hS'⟩ := hb'.2
  have hs : ∀ s, ∃ M : ℕ, (p : A) ^ M * b s = (p : A) ^ M * b' s := fun s => by
    obtain ⟨⟨c, M, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers ((p : ℕ) : A)) (h s)
    exact ⟨M, hc⟩
  choose Ms hMs using hs
  refine ⟨(S ∪ S').sup Ms, fun x => ?_⟩
  have key : ∀ s ∈ S ∪ S', ∀ a ∈ iwahoriSubgroup (L v) m, ∀ c ∈ iwahoriSubgroup (L v) m, x = a * s * c →
      (p : A) ^ (S ∪ S').sup Ms * b x = (p : A) ^ (S ∪ S').sup Ms * b' x := by
    intro s hs a ha c hc hx
    rw [hx, hb.1 a ha c hc, hb'.1 a ha c hc]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := Ms) hs)
    rw [hd, pow_add, mul_comm ((p : A) ^ Ms s), mul_assoc, mul_assoc, hMs s]
  by_cases h1 : b x = 0
  · by_cases h2 : b' x = 0
    · rw [h1, h2]
    · obtain ⟨s, hs, a, ha, c, hc, hx⟩ := hS' x h2
      exact key s (Finset.mem_union_right _ hs) a ha c hc hx
  · obtain ⟨s, hs, a, ha, c, hc, hx⟩ := hS x h1
    exact key s (Finset.mem_union_left _ hs) a ha c hc hx

theorem numEx {f : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f) :
    ∃ N, ∀ x, ∃ a : A, algebraMap A (Ap A p) a = ((p : ℕ) : Ap A p) ^ N * f x := by
  classical
  obtain ⟨S, hS⟩ := hf.2
  have hs : ∀ s, ∃ N, ∃ a : A, algebraMap A (Ap A p) a = ((p : ℕ) : Ap A p) ^ N * f s := fun s => by
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : A)) (f s)
    refine ⟨N, a, ?_⟩
    rw [← e, mul_comm, map_pow, map_natCast]
  choose Ns a ha using hs
  refine ⟨S.sup Ns, fun x => ?_⟩
  by_cases h0 : f x = 0
  · exact ⟨0, by rw [h0, mul_zero, map_zero]⟩
  obtain ⟨s, hs, b, hb, c, hc, hx⟩ := hS x h0
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := Ns) hs)
  refine ⟨(p : A) ^ d * a s, ?_⟩
  rw [hx, hf.1 b hb c hc, hd, pow_add, map_mul, ha, map_pow, map_natCast]
  ring

theorem algebraMap_numerator_commonDenomExponent {f : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f) (x : GL (Fin m) (K v)) :
    algebraMap A (Ap A p) (invertPrimeNumerator p (commonDenomExponent p m K v f) (f x)) = ((p : ℕ) : Ap A p) ^ commonDenomExponent p m K v f * f x := by
  classical
  have hex := numEx p hf
  have hN : commonDenomExponent p m K v f = Nat.find hex := by unfold commonDenomExponent; rw [dif_pos hex]
  have hsp := Nat.find_spec hex x
  rw [← hN] at hsp
  unfold invertPrimeNumerator
  by_cases h0 : f x = 0
  · rw [if_pos h0, h0, mul_zero, map_zero]
  · rw [if_neg h0, dif_pos hsp]
    exact hsp.choose_spec

theorem isIwahoriBiinvariantKernel_numerator {f : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f) :
    IsIwahoriBiinvariantKernel m K L (fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x)) := by
  refine ⟨fun a ha c hc x => by simp only; rw [hf.1 a ha c hc], ?_⟩
  obtain ⟨S, hS⟩ := hf.2
  refine ⟨S, fun x hx => hS x fun h0 => hx ?_⟩
  simp only [invertPrimeNumerator, h0, if_true]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem entShift {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (x : K) : ∃ k : ℕ, ∀ k' ≥ k, ((L.ϖ : K)) ^ k' * x ∈ L.O := by
  by_cases hx : x = 0
  · exact ⟨0, fun k' _ => by rw [hx, mul_zero]; exact L.O.zero_mem⟩
  obtain ⟨n, u, hu, -, rfl⟩ := L.val x hx
  refine ⟨(-n).toNat, fun k' hk' => ?_⟩
  have hkn : 0 ≤ (k' : ℤ) + n := by omega
  have e : ((L.ϖ : K)) ^ k' * ((L.ϖ ^ n : Kˣ) : K) = ((L.ϖ : K)) ^ ((k' : ℤ) + n).toNat := by
    rw [Units.val_zpow_eq_zpow_val, show ((L.ϖ : K)) ^ k' = ((L.ϖ : K)) ^ (k' : ℤ) from (zpow_natCast _ _).symm,
      ← zpow_add₀ (Units.ne_zero _),
      show ((L.ϖ : K)) ^ ((k' : ℤ) + n).toNat = ((L.ϖ : K)) ^ ((((k' : ℤ) + n).toNat : ℕ) : ℤ) from (zpow_natCast _ _).symm,
      Int.toNat_of_nonneg hkn]
  rw [← mul_assoc, e]
  exact L.O.mul_mem (L.O.pow_mem L.ϖ_mem _) hu

theorem lam_pow_val {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m k : ℕ) :
    (((uniformizerCocharacter L m m) ^ k : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Matrix.diagonal fun _ => (L.ϖ : K) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    have e : ((uniformizerCocharacter L m m : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Matrix.diagonal fun _ => (L.ϖ : K) := by
      rw [uniformizerCocharacter, EichlerShimuraIwahori.DiagonalConjugationEntries.diagonalUnitGL_val]
      congr 1; funext i; rw [if_pos i.2]
    rw [e, Matrix.diagonal_mul_diagonal, pow_succ]

theorem matShift {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (s : GL (Fin m) K) :
    ∃ k : ℕ, ∀ k' ≥ k, hasIntegralEntries₂ L m ((((uniformizerCocharacter L m m) ^ k' : GL (Fin m) K) * s : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
  classical
  choose ks hks using fun ab : Fin m × Fin m => entShift L ((s : Matrix (Fin m) (Fin m) K) ab.1 ab.2)
  refine ⟨Finset.univ.sup ks, fun k' hk' a b => ?_⟩
  rw [Units.val_mul, lam_pow_val, Matrix.diagonal_mul]
  exact hks (a, b) k' (le_trans (Finset.le_sup (f := ks) (Finset.mem_univ (a, b))) hk')

theorem shiftEx {A 𝒢 : Type} [CommRing A] [Group 𝒢] (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type)
    [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (Mi : Submonoid 𝒢)
    (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) (v : Pl)
    {b : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b) :
    ∃ k, ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi := by
  classical
  obtain ⟨S, hS⟩ := hb.2
  choose ks hks using fun s : GL (Fin m) (K v) => matShift (L v) m s
  refine ⟨S.sup ks, fun g hg => ?_⟩
  by_cases hw : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  swap
  · exact absurd (by simp [singlePlaceKernel, hw]) hg
  rw [singlePlaceKernel, if_pos hw] at hg
  obtain ⟨s, hs, a, ha, c, hc, e⟩ := hS _ hg
  rw [hMi]
  intro w
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]
  simp only [singlePlaceShiftElement, MulEquiv.apply_symm_apply]
  by_cases hwv : w = v
  · subst hwv
    rw [Pi.mulSingle_eq_same, e]
    have hcomm : (uniformizerCocharacter (L w) m m) ^ S.sup ks * a = a * (uniformizerCocharacter (L w) m m) ^ S.sup ks :=
      (Commute.pow_left (lamD_self_mul_comm (L w) m a) _).eq
    rw [← mul_assoc, ← mul_assoc, hcomm, mul_assoc a, Units.val_mul, Units.val_mul]
    exact hasIntegralEntries_mul₂ _ _ (hasIntegralEntries_mul₂ _ _ (iwahoriSubgroup_int _ _ ha) (hks s _ (Finset.le_sup hs))) (iwahoriSubgroup_int _ _ hc)
  · rw [Pi.mulSingle_eq_of_ne hwv, one_pow, one_mul]
    exact iwahoriSubgroup_int _ _ (hw w hwv)

theorem shift_mono {𝒢 : Type} [Group 𝒢] (Mi : Submonoid 𝒢) (z : 𝒢) (hz : z ∈ Mi) {S : 𝒢 → Prop} {k : ℕ}
    (h : ∀ g, S g → z ^ k * g ∈ Mi) (d : ℕ) : ∀ g, S g → z ^ (k + d) * g ∈ Mi := fun g hg => by
  rw [add_comm, pow_add, mul_assoc]
  exact Mi.mul_mem (Mi.pow_mem hz d) (h g hg)

theorem shift_pow_mul_mem_of_singlePlaceKernel_ne_zero {A 𝒢 : Type} [CommRing A] [Group 𝒢] (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type)
    [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (Mi : Submonoid 𝒢)
    (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) (v : Pl)
    {b : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b) :
    ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ kS Mi m K L ω v b * g ∈ Mi := by
  classical
  have hex := shiftEx m K L ω Mi hMi v hb
  unfold kS
  rw [dif_pos hex]
  exact Nat.find_spec hex

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem invertPrimeLift_algebraMap (a : A) : apM p (𝔇.alg p) (alg_p_unit p 𝔇) (algebraMap A (Ap A p) a) = 𝔇.alg p a :=
  IsLocalization.lift_eq _ _

theorem invertPrimeLift_invSelf_mul : apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) * 𝔇.alg p p = 1 := by
  rw [← invertPrimeLift_algebraMap, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

theorem kIndep (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {b : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b)
    (cv : A) (ci : Ap A p) (hci : algebraMap A (Ap A p) cv * ci = 1)
    (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x) (k : ℕ)
    (hk : ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) (y : LocalizedLimitCohomology p 𝔇 V j) (d : ℕ) :
    apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ (k + d) • hkM p 𝔇 gI V Mi ac hac j m K L ω v b (k + d) y =
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k • hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, heckeKernelOp_succ p 𝔇 hac j hs hb cv hcv (k + d)
      (shift_mono Mi _ (singlePlaceShiftElement_mem m K L ω Mi hs.hMi v) hk d) y, smul_smul, pow_succ, mul_assoc,
      show apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci * 𝔇.alg p cv = 1 by
        rw [← invertPrimeLift_algebraMap, ← map_mul, mul_comm, hci, map_one], mul_one, ih]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem smul_alg {T X : Type} [CommRing T] [AddCommMonoid X] [Module T X] (u π c : T) (hup : u * π = 1)
    (N N' k k' : ℕ) (X0 X1 Y0 Y1 : X) (s1 : c ^ (k + k') • X0 = c ^ k • Y0) (s2 : c ^ (k + k') • X1 = c ^ k' • Y1)
    (t1 : π ^ N' • X0 = π ^ N • X1) : (c ^ k * u ^ N) • Y0 = (c ^ k' * u ^ N') • Y1 := by
  have key : u ^ N • X0 = u ^ N' • X1 := by
    have : u ^ N • X0 = (u ^ N * u ^ N') • (π ^ N' • X0) := by
      rw [smul_smul, mul_assoc, ← mul_pow, hup, one_pow, mul_one]
    rw [this, t1, smul_smul, mul_comm (u ^ N), mul_assoc, ← mul_pow, hup, one_pow, mul_one]
  rw [mul_comm, mul_smul, ← s1, smul_comm, key, smul_comm, s2, ← mul_smul, mul_comm]

theorem nf_cmp (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {f : GL (Fin m) (K v) → Ap A p}
    (cv : A) (ci : Ap A p) (hci : algebraMap A (Ap A p) cv * ci = 1)
    (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x) {N N' : ℕ} {b b' : GL (Fin m) (K v) → A} {k k' : ℕ}
    (hb : IsIwahoriBiinvariantKernel m K L b) (hN : ∀ x, algebraMap A (Ap A p) (b x) = ((p : ℕ) : Ap A p) ^ N * f x)
    (hk : ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi)
    (hb' : IsIwahoriBiinvariantKernel m K L b') (hN' : ∀ x, algebraMap A (Ap A p) (b' x) = ((p : ℕ) : Ap A p) ^ N' * f x)
    (hk' : ∀ g, singlePlaceKernel m K L ω v b' g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k' * g ∈ Mi) (y : LocalizedLimitCohomology p 𝔇 V j) :
    (apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k *
        apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N) •
        hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y =
    (apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k' *
        apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N') •
        hkM p 𝔇 gI V Mi ac hac j m K L ω v b' k' y := by
  have s1 := kIndep p 𝔇 hac j hs hb cv ci hci hcv k hk y k'
  have s2 := kIndep p 𝔇 hac j hs hb' cv ci hci hcv k' hk' y k
  rw [add_comm k' k] at s2
  have hb1 := GB_const_mul hb ((p : A) ^ N')
  have hb2 := GB_const_mul hb' ((p : A) ^ N)
  obtain ⟨M, hM⟩ := exists_uniform_pow_mul_eq p hb1 hb2 (fun x => by
    simp only [map_mul, map_pow, map_natCast, hN, hN']; ring)
  have t1 := torsion_heckeKernelOp_eq_of_pow_mul_eq p 𝔇 hac j hs hb1 hb2 M hM (k + k') y
  rw [heckeKernelOp_eq_smul p 𝔇 hac j hs hb1 hb _ (fun x => rfl), heckeKernelOp_eq_smul p 𝔇 hac j hs hb2 hb' _ (fun x => rfl)] at t1
  have hup := invertPrimeLift_invSelf_mul p 𝔇
  rw [map_pow, map_pow] at t1
  exact smul_alg _ _ _ hup N N' k k' _ _ _ _ s1 s2 t1

theorem nf (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {f : GL (Fin m) (K v) → Ap A p}
    (hf : GoodK (iwahoriSubgroup (L v) m) f) (cv : A) (ci : Ap A p) (hci : algebraMap A (Ap A p) cv * ci = 1)
    (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x) {N : ℕ} {b : GL (Fin m) (K v) → A} {k : ℕ}
    (hb : IsIwahoriBiinvariantKernel m K L b) (hN : ∀ x, algebraMap A (Ap A p) (b x) = ((p : ℕ) : Ap A p) ^ N * f x)
    (hk : ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y =
      (apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k *
        apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N) •
        hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y := by
  have e0 : additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y =
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) (scale₃ p Mi m K L ω v ci f) •
        hkM p 𝔇 gI V Mi ac hac j m K L ω v (fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x))
          (kS Mi m K L ω v (fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x))) y := rfl
  rw [e0, scale₃, map_mul, map_pow, map_pow]
  exact nf_cmp p 𝔇 hac j hs cv ci hci hcv (isIwahoriBiinvariantKernel_numerator p hf) (algebraMap_numerator_commonDenomExponent p hf)
    (shift_pow_mul_mem_of_singlePlaceKernel_ne_zero m K L ω Mi hs.hMi v (isIwahoriBiinvariantKernel_numerator p hf)) hb hN hk y

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ} {R : Type} [CommRing R]

theorem goodInd (g : GL (Fin m) K) : GoodK (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := R) (iwahoriSubgroup L m) g) := by
  classical
  refine ⟨fun a ha b hb x => ?_, ⟨{g}, fun x hx => ?_⟩⟩
  · unfold doubleCosetIndicator₃
    congr 1
    refine propext ⟨fun ⟨c, hc, d, hd, e⟩ => ⟨a⁻¹ * c, (iwahoriSubgroup L m).mul_mem ((iwahoriSubgroup L m).inv_mem ha) hc, d * b⁻¹,
      (iwahoriSubgroup L m).mul_mem hd ((iwahoriSubgroup L m).inv_mem hb), ?_⟩, fun ⟨c, hc, d, hd, e⟩ => ⟨a * c, (iwahoriSubgroup L m).mul_mem ha hc,
      d * b, (iwahoriSubgroup L m).mul_mem hd hb, by rw [e]; group⟩⟩
    rw [show x = a⁻¹ * (a * x * b) * b⁻¹ by group, e]; group
  · unfold doubleCosetIndicator₃ at hx
    split_ifs at hx with h
    · obtain ⟨c, hc, d, hd, e⟩ := h
      exact ⟨g, Finset.mem_singleton_self g, c, hc, d, hd, e⟩
    · exact absurd rfl hx

theorem goodAdd {f g : GL (Fin m) K → R} (hf : GoodK (iwahoriSubgroup L m) f) (hg : GoodK (iwahoriSubgroup L m) g) :
    GoodK (iwahoriSubgroup L m) (f + g) := by
  classical
  obtain ⟨S, hS⟩ := hf.2
  obtain ⟨S', hS'⟩ := hg.2
  refine ⟨fun a ha b hb x => by simp only [Pi.add_apply]; rw [hf.1 a ha b hb, hg.1 a ha b hb], S ∪ S', fun x hx => ?_⟩
  by_cases h : f x = 0
  · have : g x ≠ 0 := fun h' => hx (by simp [h, h'])
    obtain ⟨s, hs, e⟩ := hS' x this
    exact ⟨s, Finset.mem_union_right _ hs, e⟩
  · obtain ⟨s, hs, e⟩ := hS x h
    exact ⟨s, Finset.mem_union_left _ hs, e⟩

theorem goodSmul {f : GL (Fin m) K → R} (hf : GoodK (iwahoriSubgroup L m) f) (c : R) : GoodK (iwahoriSubgroup L m) (c • f) := by
  obtain ⟨S, hS⟩ := hf.2
  exact ⟨fun a ha b hb x => by simp only [Pi.smul_apply]; rw [hf.1 a ha b hb],
    S, fun x hx => hS x fun h => hx (by simp [h])⟩

theorem supFin (hD : IwahoriDoubleCosetFinite) {b : GL (Fin m) K → R} (hb : GoodK (iwahoriSubgroup L m) b) :
    {c : GL (Fin m) K ⧸ iwahoriSubgroup L m | b (Quotient.out c) ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := hb.2
  refine (Set.Finite.biUnion S.finite_toSet fun s _ => hD K L m s).subset fun c hc => ?_
  obtain ⟨s, hs, a, ha, d, hd, e⟩ := hS _ hc
  refine Set.mem_biUnion hs ⟨⟨a, ha⟩, ?_⟩
  show (QuotientGroup.mk (a * s) : GL (Fin m) K ⧸ iwahoriSubgroup L m) = c
  conv_rhs => rw [← QuotientGroup.out_eq' c, e]
  rw [QuotientGroup.eq, show (a * s)⁻¹ * (a * s * d) = d by group]
  exact hd

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)
  (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))

theorem heckeKernelOp_alg_smul (v : Pl) (b : GL (Fin m) (K v) → A) (k : ℕ) (a : A) (y : LocalizedLimitCohomology p 𝔇 V j) :
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b k (𝔇.alg p a • y) = 𝔇.alg p a • hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y := by
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [alg_smul_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, alg_smul_mk, limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (fun n => 𝔇.s0 n a)]

theorem comm_gen {T X : Type} [CommRing T] [AddCommMonoid X] [Module T X] (F : X →+ X) (π u : T) (hup : u * π = 1)
    (hπ : ∀ z, F (π • z) = π • F z) (n : ℕ) (z : X) : F (u ^ n • z) = u ^ n • F z := by
  have hu : ∀ z, F (u • z) = u • F z := fun z => by
    have h1 : F z = π • F (u • z) := by rw [← hπ, smul_smul, mul_comm, hup, one_smul]
    rw [h1, smul_smul, hup, one_smul]
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ih, hu, ← mul_smul]

theorem map_invertPrimeLift_smul (F : LocalizedLimitCohomology p 𝔇 V j →+ LocalizedLimitCohomology p 𝔇 V j) (hF : ∀ (a : A) y, F (𝔇.alg p a • y) = 𝔇.alg p a • F y)
    (r : Ap A p) (y : LocalizedLimitCohomology p 𝔇 V j) :
    F (apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • y) = apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • F y := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : A)) r
  have hup := invertPrimeLift_invSelf_mul p 𝔇
  have hr : apM p (𝔇.alg p) (alg_p_unit p 𝔇) r = 𝔇.alg p a *
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ n := by
    have := congrArg (apM p (𝔇.alg p) (alg_p_unit p 𝔇)) e
    simp only [map_mul, invertPrimeLift_algebraMap, map_pow] at this
    rw [← this, mul_assoc, ← mul_pow, mul_comm (𝔇.alg p p), hup, one_pow, mul_one]
  rw [hr, mul_smul, hF, comm_gen F _ _ hup (hF p) n y, ← mul_smul]

theorem additiveKernelOperator_smul {v : Pl} (ci : Ap A p) (f : GL (Fin m) (K v) → Ap A p) (r : Ap A p) (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f (apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • y) =
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y := by
  have e : ∀ z, additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f z = apM p (𝔇.alg p) (alg_p_unit p 𝔇) (scale₃ p Mi m K L ω v ci f) •
      hkM p 𝔇 gI V Mi ac hac j m K L ω v (fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x))
        (kS Mi m K L ω v (fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x))) z := fun z => rfl
  rw [e, e, map_invertPrimeLift_smul p 𝔇 V j _ (heckeKernelOp_alg_smul p 𝔇 gI V Mi ac hac j m K L ω v _ _) r y, smul_comm]

theorem placeKernelOperator_eq_additive {v : Pl} (ci : Ap A p) {f : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f)
    (y : LocalizedLimitCohomology p 𝔇 V j) : placeKernelOperator₂ p 𝔇 gI V Mi ac hac j m K L ω v ci f y = additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y := by
  unfold placeKernelOperator₂
  rw [dif_pos ⟨hf, fun r z => additiveKernelOperator_smul p 𝔇 gI V Mi ac hac j m K L ω ci f r z⟩]
  rfl

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
