import Gln.Reciprocity.RegularWeight.Families.Patching.KernelScalarIdentities
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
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

theorem ind_alg (v : Pl) (h x : GL (Fin m) (K v)) :
    algebraMap A (Ap A p) (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) h x) =
      ((p : ℕ) : Ap A p) ^ 0 * doubleCosetIndicator₃ (A := Ap A p) (iwahoriSubgroup (L v) m) h x := by
  classical
  unfold doubleCosetIndicator₃; split_ifs <;> simp

theorem ind_int (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl) (h : GL (Fin m) (K v))
    (hh : hasIntegralEntries₂ (L v) m (h : Matrix (Fin m) (Fin m) (K v))) :
    ∀ g, singlePlaceKernel m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) h) g ≠ 0 → singlePlaceShiftElement m K L ω v ^ 0 * g ∈ Mi := by
  classical
  intro g hg
  rw [pow_zero, one_mul, hs.hMi]
  by_cases hw : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  swap
  · exact absurd (by simp [singlePlaceKernel, hw]) hg
  rw [singlePlaceKernel, if_pos hw] at hg
  unfold doubleCosetIndicator₃ at hg
  split_ifs at hg with hx
  · obtain ⟨a, ha, c, hc, e⟩ := hx
    intro w
    by_cases hwv : w = v
    · subst hwv; rw [e, Units.val_mul, Units.val_mul]
      exact hasIntegralEntries_mul₂ _ _ (hasIntegralEntries_mul₂ _ _ (iwahoriSubgroup_int _ _ ha) hh) (iwahoriSubgroup_int _ _ hc)
    · exact iwahoriSubgroup_int _ _ (hw w hwv)
  · exact absurd rfl hg

theorem rho_ind (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl) (cv : A) (ci : Ap A p)
    (hci : algebraMap A (Ap A p) cv * ci = 1) (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x)
    (h : GL (Fin m) (K v)) (hh : hasIntegralEntries₂ (L v) m (h : Matrix (Fin m) (Fin m) (K v))) (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci (doubleCosetIndicator₃ (A := Ap A p) (iwahoriSubgroup (L v) m) h) y =
      hkM p 𝔇 gI V Mi ac hac j m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) h) 0 y := by
  rw [nf p 𝔇 hac j hs (goodInd h) cv ci hci hcv (goodInd h) (ind_alg p v h) (ind_int 𝔇 hs v h hh) y, pow_zero,
    pow_zero, mul_one, one_smul]

theorem lam_int (v : Pl) (k : ℕ) : hasIntegralEntries₂ (L v) m ((uniformizerCocharacter (L v) m k : GL (Fin m) (K v)) : Matrix (Fin m) (Fin m) (K v)) :=
  integral_lamD _ _ _

theorem one_int (v : Pl) : hasIntegralEntries₂ (L v) m ((1 : GL (Fin m) (K v)) : Matrix (Fin m) (Fin m) (K v)) := integral_one_matrix₂ _ _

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

theorem add_alg {T X : Type} [CommRing T] [AddCommMonoid X] [Module T X] (u π c : T) (hup : u * π = 1)
    (Nf Ng k : ℕ) (Xf Xg : X) :
    (c ^ k * u ^ (Nf + Ng)) • (π ^ Ng • Xf + π ^ Nf • Xg) = (c ^ k * u ^ Nf) • Xf + (c ^ k * u ^ Ng) • Xg := by
  rw [smul_add, smul_smul, smul_smul]
  congr 2
  · rw [pow_add, mul_assoc, mul_assoc, ← mul_pow, hup, one_pow, mul_one]
  · rw [pow_add, mul_assoc, mul_comm (u ^ Nf), mul_assoc, ← mul_pow, hup, one_pow, mul_one]

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem kap_lin (v : Pl) (b₁ b₂ : GL (Fin m) (K v) → A) (a₁ a₂ : A) (g : 𝒢) :
    singlePlaceKernel m K L ω v (fun x => a₁ * b₁ x + a₂ * b₂ x) g = a₁ * singlePlaceKernel m K L ω v b₁ g + a₂ * singlePlaceKernel m K L ω v b₂ g := by
  classical
  unfold singlePlaceKernel; split_ifs <;> simp

theorem GB_add_fun {v : Pl} {b₁ b₂ : GL (Fin m) (K v) → A} (h₁ : IsIwahoriBiinvariantKernel m K L b₁) (h₂ : IsIwahoriBiinvariantKernel m K L b₂) :
    IsIwahoriBiinvariantKernel m K L (fun x => b₁ x + b₂ x) := goodAdd (L := L v) (m := m) h₁ h₂

theorem numData (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl) {f : GL (Fin m) (K v) → Ap A p}
    (hf : GoodK (iwahoriSubgroup (L v) m) f) : ∃ (N : ℕ) (b : GL (Fin m) (K v) → A) (k : ℕ), IsIwahoriBiinvariantKernel m K L b ∧
      (∀ x, algebraMap A (Ap A p) (b x) = ((p : ℕ) : Ap A p) ^ N * f x) ∧
      (∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) :=
  ⟨_, _, _, isIwahoriBiinvariantKernel_numerator p hf, algebraMap_numerator_commonDenomExponent p hf, shift_pow_mul_mem_of_singlePlaceKernel_ne_zero m K L ω Mi hs.hMi v (isIwahoriBiinvariantKernel_numerator p hf)⟩

theorem rho_add (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl) (cv : A) (ci : Ap A p)
    (hci : algebraMap A (Ap A p) cv * ci = 1) (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x)
    {f g : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f) (hg : GoodK (iwahoriSubgroup (L v) m) g) (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci (f + g) y =
      additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y + additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci g y := by
  obtain ⟨Nf, bf, kf, hbf, hNf, hkf⟩ := numData p 𝔇 hs v hf
  obtain ⟨Ng, bg, kg, hbg, hNg, hkg⟩ := numData p 𝔇 hs v hg
  have zm := singlePlaceShiftElement_mem m K L ω Mi hs.hMi v
  have hb : IsIwahoriBiinvariantKernel m K L (fun x => (p : A) ^ Ng * bf x + (p : A) ^ Nf * bg x) :=
    GB_add_fun (GB_const_mul hbf ((p : A) ^ Ng)) (GB_const_mul hbg ((p : A) ^ Nf))
  have hN : ∀ x, algebraMap A (Ap A p) ((p : A) ^ Ng * bf x + (p : A) ^ Nf * bg x) =
      ((p : ℕ) : Ap A p) ^ (Nf + Ng) * (f + g) x := fun x => by
    simp only [map_add, map_mul, map_pow, map_natCast, hNf, hNg, Pi.add_apply]; ring
  have hk : ∀ x, singlePlaceKernel m K L ω v (fun x => (p : A) ^ Ng * bf x + (p : A) ^ Nf * bg x) x ≠ 0 →
      singlePlaceShiftElement m K L ω v ^ (kf + kg) * x ∈ Mi := by
    intro x hx
    rw [kap_lin] at hx
    by_cases h1 : singlePlaceKernel m K L ω v bf x = 0
    · have h2 : singlePlaceKernel m K L ω v bg x ≠ 0 := fun h2 => hx (by rw [h1, h2]; ring)
      have := shift_mono Mi _ zm hkg kf x h2
      rwa [add_comm] at this
    · exact shift_mono Mi _ zm hkf kg x h1
  have hkg' : ∀ x, singlePlaceKernel m K L ω v bg x ≠ 0 → singlePlaceShiftElement m K L ω v ^ (kf + kg) * x ∈ Mi := fun x h => by
    have := shift_mono Mi _ zm hkg kf x h
    rwa [add_comm] at this
  rw [nf p 𝔇 hac j hs (goodAdd hf hg) cv ci hci hcv hb hN hk y,
    nf p 𝔇 hac j hs hf cv ci hci hcv hbf hNf (shift_mono Mi _ zm hkf kg) y,
    nf p 𝔇 hac j hs hg cv ci hci hcv hbg hNg hkg' y,
    heckeKernelOp_add_smul p 𝔇 hac j hs hb (GB_const_mul hbf _) hbg ((p : A) ^ Nf) (fun x => rfl) (kf + kg) y,
    heckeKernelOp_eq_smul p 𝔇 hac j hs (GB_const_mul hbf _) hbf _ (fun x => rfl) _ y, map_pow, map_pow]
  exact add_alg _ _ _ (invertPrimeLift_invSelf_mul p 𝔇) Nf Ng (kf + kg) _ _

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

theorem mul_pow_add_smul_smul_eq_of_mul_eq_one {T X : Type} [CommRing T] [AddCommMonoid X] [Module T X] (u π c ar aa : T) (hup : u * π = 1)
    (n N k : ℕ) (hr : ar * π ^ n = aa) (Y : X) :
    (c ^ k * u ^ (N + n)) • (aa • Y) = ar • ((c ^ k * u ^ N) • Y) := by
  have har : ar = aa * u ^ n := by
    rw [← hr, mul_assoc, ← mul_pow, mul_comm π, hup, one_pow, mul_one]
  rw [smul_smul, smul_smul, har, pow_add]
  congr 1
  ring

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) {P : HeckeMonoidDatum Γ 𝒢 Tp} {e : P.Δ ≃* Δ}
  {m : ℕ} {Pl : Type} [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)}
  {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem rho_smul (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl) (cv : A) (ci : Ap A p)
    (hci : algebraMap A (Ap A p) cv * ci = 1) (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x)
    {f : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f) (r : Ap A p) (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci (r • f) y =
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers ((p : ℕ) : A)) r
  simp only at e
  obtain ⟨Nf, bf, kf, hbf, hNf, hkf⟩ := numData p 𝔇 hs v hf
  have hb := GB_const_mul hbf a
  have hN : ∀ x, algebraMap A (Ap A p) (a * bf x) = ((p : ℕ) : Ap A p) ^ (Nf + n) * (r • f) x := fun x => by
    rw [map_mul, ← e, hNf, Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]; ring
  have hk : ∀ x, singlePlaceKernel m K L ω v (fun x => a * bf x) x ≠ 0 → singlePlaceShiftElement m K L ω v ^ kf * x ∈ Mi := fun x hx => by
    have : singlePlaceKernel m K L ω v (fun x => a * bf x) x = a * singlePlaceKernel m K L ω v bf x := by
      have := kap_lin (L := L) (ω := ω) v bf bf a 0 x
      simpa using this
    exact hkf x fun h => hx (by rw [this, h, mul_zero])
  rw [nf p 𝔇 hac j hs (goodSmul hf r) cv ci hci hcv hb hN hk y, nf p 𝔇 hac j hs hf cv ci hci hcv hbf hNf hkf y,
    heckeKernelOp_eq_smul p 𝔇 hac j hs hb hbf a (fun x => rfl) kf y]
  have hr : apM p (𝔇.alg p) (alg_p_unit p 𝔇) r * 𝔇.alg p p ^ n = 𝔇.alg p a := by
    have := congrArg (apM p (𝔇.alg p) (alg_p_unit p 𝔇)) e
    simpa only [map_mul, invertPrimeLift_algebraMap, map_pow] using this
  exact mul_pow_add_smul_smul_eq_of_mul_eq_one _ _ _ _ _ (invertPrimeLift_invSelf_mul p 𝔇) n Nf kf hr _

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
variable {A : Type} [CommRing A] (p : ℕ) {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem map_cosetKernelConvolution_eq_pow_mul (hD : IwahoriDoubleCosetFinite) {f g : GL (Fin m) K → Ap A p} (hf : GoodK (iwahoriSubgroup L m) f)
    {bf bg : GL (Fin m) K → A} {Nf Ng : ℕ} (hbf : GoodK (iwahoriSubgroup L m) bf)
    (hNf : ∀ x, algebraMap A (Ap A p) (bf x) = ((p : ℕ) : Ap A p) ^ Nf * f x)
    (hNg : ∀ x, algebraMap A (Ap A p) (bg x) = ((p : ℕ) : Ap A p) ^ Ng * g x) (x : GL (Fin m) K) :
    algebraMap A (Ap A p) (cosetKernelConvolution₂ (iwahoriSubgroup L m) bf bg x) = ((p : ℕ) : Ap A p) ^ (Nf + Ng) * cosetKernelConvolution₂ (iwahoriSubgroup L m) f g x := by
  unfold cosetKernelConvolution₂
  have h1 : (Function.support fun y : GL (Fin m) K ⧸ iwahoriSubgroup L m => bf (Quotient.out y) * bg ((Quotient.out y)⁻¹ * x)).Finite :=
    (supFin hD hbf).subset fun y hy h0 => hy (by simp only [Set.mem_setOf_eq] at h0 ⊢; rw [h0, zero_mul])
  have h2 : (Function.support fun y : GL (Fin m) K ⧸ iwahoriSubgroup L m => f (Quotient.out y) * g ((Quotient.out y)⁻¹ * x)).Finite :=
    (supFin hD hf).subset fun y hy h0 => hy (by simp only [Set.mem_setOf_eq] at h0 ⊢; rw [h0, zero_mul])
  rw [map_finsum _ h1, mul_finsum' _ _ h2]
  refine finsum_congr fun y => ?_
  simp only [map_mul, hNf, hNg]
  ring

theorem exists_ne_zero_of_cosetKernelConvolution_ne_zero {f g : GL (Fin m) K → A} {x : GL (Fin m) K} (h : cosetKernelConvolution₂ (iwahoriSubgroup L m) f g x ≠ 0) :
    ∃ y : GL (Fin m) K, f y ≠ 0 ∧ g (y⁻¹ * x) ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  unfold cosetKernelConvolution₂
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  by_cases h0 : f (Quotient.out y) = 0
  · rw [h0, zero_mul]
  · rw [hc _ h0, mul_zero]

end

theorem pow_mul_mem_of_cosetKernelConvolution_ne_zero {A 𝒢 : Type} [CommRing A] [Group 𝒢] (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type)
    [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (Mi : Submonoid 𝒢) (v : Pl)
    {bf bg : GL (Fin m) (K v) → A} {kf kg : ℕ}
    (hkf : ∀ g, singlePlaceKernel m K L ω v bf g ≠ 0 → singlePlaceShiftElement m K L ω v ^ kf * g ∈ Mi)
    (hkg : ∀ g, singlePlaceKernel m K L ω v bg g ≠ 0 → singlePlaceShiftElement m K L ω v ^ kg * g ∈ Mi) :
    ∀ g, singlePlaceKernel m K L ω v (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) bf bg) g ≠ 0 → singlePlaceShiftElement m K L ω v ^ (kf + kg) * g ∈ Mi := by
  classical
  intro g hg
  by_cases hw : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  swap
  · exact absurd (by simp [singlePlaceKernel, hw]) hg
  rw [singlePlaceKernel, if_pos hw] at hg
  obtain ⟨y, hy1, hy2⟩ := exists_ne_zero_of_cosetKernelConvolution_ne_zero hg
  set x1 : 𝒢 := ω.symm (Pi.mulSingle v y)
  have e1 : singlePlaceKernel m K L ω v bf x1 = bf y := by
    unfold singlePlaceKernel
    rw [if_pos (fun w hwv => by simp [x1, Pi.mulSingle_eq_of_ne hwv, (iwahoriSubgroup (L w) m).one_mem])]
    simp [x1]
  have e2 : singlePlaceKernel m K L ω v bg (x1⁻¹ * g) = bg (y⁻¹ * ω g v) := by
    unfold singlePlaceKernel
    rw [if_pos (fun w hwv => by simp [x1, Pi.mulSingle_eq_of_ne hwv, hw w hwv])]
    simp [x1]
  have m1 := hkf x1 (by rw [e1]; exact hy1)
  have m2 := hkg (x1⁻¹ * g) (by rw [e2]; exact hy2)
  have : singlePlaceShiftElement m K L ω v ^ (kf + kg) * g = (singlePlaceShiftElement m K L ω v ^ kf * x1) * (singlePlaceShiftElement m K L ω v ^ kg * (x1⁻¹ * g)) := by
    have hc := singlePlaceShiftElement_pow_mul_comm m K L ω v kg x1
    rw [show singlePlaceShiftElement m K L ω v ^ kf * x1 * (singlePlaceShiftElement m K L ω v ^ kg * (x1⁻¹ * g)) =
      singlePlaceShiftElement m K L ω v ^ kf * (x1 * singlePlaceShiftElement m K L ω v ^ kg) * x1⁻¹ * g by group, ← hc, pow_add]
    group
  rw [this]
  exact Mi.mul_mem m1 m2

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

theorem heckeKernelOp_scaled_eq {v : Pl} (b : GL (Fin m) (K v) → A) (k : ℕ) (ci : Ap A p) (N k' : ℕ) (y : LocalizedLimitCohomology p 𝔇 V j) :
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b k ((apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k' *
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N) • y) =
    (apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k' *
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N) •
      hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y := by
  have e : apM p (𝔇.alg p) (alg_p_unit p 𝔇) ci ^ k' *
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N =
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) (ci ^ k' * IsLocalization.Away.invSelf ((p : ℕ) : A) ^ N) := by
    rw [map_mul, map_pow, map_pow]
  rw [e]
  exact map_invertPrimeLift_smul p 𝔇 V j _ (heckeKernelOp_alg_smul p 𝔇 gI V Mi ac hac j m K L ω v b k) _ y

theorem rho_mul (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v : Pl) (cv : A) (ci : Ap A p)
    (hci : algebraMap A (Ap A p) cv * ci = 1) (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x)
    (hC : ∀ (b b' : GL (Fin m) (K v) → A) (k k' : ℕ), IsIwahoriBiinvariantKernel m K L b → IsIwahoriBiinvariantKernel m K L b' →
      (∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) →
      (∀ g, singlePlaceKernel m K L ω v b' g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k' * g ∈ Mi) →
      IsIwahoriBiinvariantKernel m K L (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b') ∧ ∀ y, hkM p 𝔇 gI V Mi ac hac j m K L ω v (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b') (k + k') y =
        hkM p 𝔇 gI V Mi ac hac j m K L ω v b k (hkM p 𝔇 gI V Mi ac hac j m K L ω v b' k' y))
    {f g : GL (Fin m) (K v) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f) (hg : GoodK (iwahoriSubgroup (L v) m) g) :
    GoodK (iwahoriSubgroup (L v) m) (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) f g) ∧ ∀ y,
      additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) f g) y =
        additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f (additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci g y) := by
  obtain ⟨Nf, bf, kf, hbf, hNf, hkf⟩ := numData p 𝔇 hs v hf
  obtain ⟨Ng, bg, kg, hbg, hNg, hkg⟩ := numData p 𝔇 hs v hg
  obtain ⟨hGB, hcomp⟩ := hC bf bg kf kg hbf hbg hkf hkg
  have hN := map_cosetKernelConvolution_eq_pow_mul p hs.hD hf hbf hNf hNg
  have hk := pow_mul_mem_of_cosetKernelConvolution_ne_zero m K L ω Mi v hkf hkg
  have hpu : IsUnit (((p : ℕ) : Ap A p) ^ (Nf + Ng)) := by
    refine IsUnit.pow _ ?_
    have := IsLocalization.Away.algebraMap_isUnit (S := Ap A p) ((p : ℕ) : A)
    simpa using this
  have hgood : GoodK (iwahoriSubgroup (L v) m) (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) f g) := by
    refine ⟨fun a ha c hc x => hpu.mul_left_cancel (by rw [← hN, ← hN, hGB.1 a ha c hc]), ?_⟩
    obtain ⟨S, hS⟩ := hGB.2
    exact ⟨S, fun x hx => hS x fun h0 => hx (hpu.mul_left_cancel (by rw [← hN, h0, map_zero, mul_zero]))⟩
  refine ⟨hgood, fun y => ?_⟩
  rw [nf p 𝔇 hac j hs hg cv ci hci hcv hbg hNg hkg y, nf p 𝔇 hac j hs hf cv ci hci hcv hbf hNf hkf,
    nf p 𝔇 hac j hs hgood cv ci hci hcv hGB hN hk y, hcomp y, heckeKernelOp_scaled_eq, smul_smul]
  congr 1
  ring

theorem rho_comm (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) (v w : Pl) (cv cw : A) (ci cj : Ap A p)
    (hci : algebraMap A (Ap A p) cv * ci = 1) (hcv : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv • x)
    (hcj : algebraMap A (Ap A p) cw * cj = 1) (hcw : ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi w⟩ x = cw • x)
    (hCm : ∀ (b : GL (Fin m) (K v) → A) (b' : GL (Fin m) (K w) → A) (k k' : ℕ), IsIwahoriBiinvariantKernel m K L b → IsIwahoriBiinvariantKernel m K L b' →
      (∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) →
      (∀ g, singlePlaceKernel m K L ω w b' g ≠ 0 → singlePlaceShiftElement m K L ω w ^ k' * g ∈ Mi) →
      ∀ y, hkM p 𝔇 gI V Mi ac hac j m K L ω v b k (hkM p 𝔇 gI V Mi ac hac j m K L ω w b' k' y) =
        hkM p 𝔇 gI V Mi ac hac j m K L ω w b' k' (hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y))
    {f : GL (Fin m) (K v) → Ap A p} {g : GL (Fin m) (K w) → Ap A p} (hf : GoodK (iwahoriSubgroup (L v) m) f)
    (hg : GoodK (iwahoriSubgroup (L w) m) g) (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f (additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω w cj g y) =
      additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω w cj g (additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y) := by
  obtain ⟨Nf, bf, kf, hbf, hNf, hkf⟩ := numData p 𝔇 hs v hf
  obtain ⟨Ng, bg, kg, hbg, hNg, hkg⟩ := numData p 𝔇 hs w hg
  rw [nf p 𝔇 hac j hs hg cw cj hcj hcw hbg hNg hkg y, nf p 𝔇 hac j hs hf cv ci hci hcv hbf hNf hkf,
    nf p 𝔇 hac j hs hf cv ci hci hcv hbf hNf hkf y, nf p 𝔇 hac j hs hg cw cj hcj hcw hbg hNg hkg, heckeKernelOp_scaled_eq, heckeKernelOp_scaled_eq,
    hCm bf bg kf kg hbf hbg hkf hkg y, smul_smul, smul_smul, mul_comm]

theorem rho_cen {v : Pl} (ci : Ap A p) (f : GL (Fin m) (K v) → Ap A p) (c : ∀ n, 𝔇.H n) (hc : ∀ n, c n ∈ 𝔇.H0 n)
    (y : LocalizedLimitCohomology p 𝔇 V j) :
    additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c • y) =
      algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c • additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y := by
  have hM : ∀ (b : GL (Fin m) (K v) → A) k (z : LocalizedLimitCohomology p 𝔇 V j), hkM p 𝔇 gI V Mi ac hac j m K L ω v b k
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c • z) = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c •
      hkM p 𝔇 gI V Mi ac hac j m K L ω v b k z := fun b k z => by
    induction z using LocalizedModule.induction_on with
    | h x t =>
      unfold hkM
      rw [algebraMap_smul, LocalizedModule.smul'_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, algebraMap_smul, LocalizedModule.smul'_mk,
        limitHecke_smul 𝔇 gI V Mi ac hac _ _ j c hc]
  show apM p (𝔇.alg p) (alg_p_unit p 𝔇) (scale₃ p Mi m K L ω v ci f) • hkM p 𝔇 gI V Mi ac hac j m K L ω v _ _ _ =
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) c • (apM p (𝔇.alg p) (alg_p_unit p 𝔇) (scale₃ p Mi m K L ω v ci f) •
      hkM p 𝔇 gI V Mi ac hac j m K L ω v _ _ _)
  rw [hM, smul_comm]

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

def KernelConvolutionComp : Prop := ∀ (A Δ Tp Γ : Type) [CommRing A] [Monoid Δ] [One Tp] [Group Γ] (U : Ultrafilter ℕ) (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (𝒢 : Type) [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
  (m : ℕ) (Pl : Type) [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)), StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω →
  ∀ (v : Pl) (b b' : GL (Fin m) (K v) → A) (k k' : ℕ), IsIwahoriBiinvariantKernel m K L b → IsIwahoriBiinvariantKernel m K L b' →
  (∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) →
  (∀ g, singlePlaceKernel m K L ω v b' g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k' * g ∈ Mi) →
  IsIwahoriBiinvariantKernel m K L (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b') ∧ ∀ y, hkM p 𝔇 gI V Mi ac hac j m K L ω v (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) b b') (k + k') y =
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b k (hkM p 𝔇 gI V Mi ac hac j m K L ω v b' k' y)

def HeckeOperatorsCommute₃ : Prop := ∀ (A Δ Tp Γ : Type) [CommRing A] [Monoid Δ] [One Tp] [Group Γ] (U : Ultrafilter ℕ) (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (𝒢 : Type) [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
  (m : ℕ) (Pl : Type) [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)), StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω →
  ∀ (v w : Pl), v ≠ w → ∀ (b : GL (Fin m) (K v) → A) (b' : GL (Fin m) (K w) → A) (k k' : ℕ), IsIwahoriBiinvariantKernel m K L b → IsIwahoriBiinvariantKernel m K L b' →
  (∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi) →
  (∀ g, singlePlaceKernel m K L ω w b' g ≠ 0 → singlePlaceShiftElement m K L ω w ^ k' * g ∈ Mi) →
  ∀ y, hkM p 𝔇 gI V Mi ac hac j m K L ω v b k (hkM p 𝔇 gI V Mi ac hac j m K L ω w b' k' y) = hkM p 𝔇 gI V Mi ac hac j m K L ω w b' k' (hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y)

def IwahoriIndicatorIdentity₂ : Prop := ∀ (A Δ Tp Γ Y : Type) [CommRing A] [Monoid Δ] [One Tp] [Group Γ] [MulAction Γ Y] (U : Ultrafilter ℕ) (p : ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (𝔇 : PatchedFunctor A Δ Tp U)
  (𝒢 : Type) [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
  (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (m : ℕ) (Pl : Type) [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)), IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω →
  (∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))) →
  ∀ v y, hkM p 𝔇 gI V Mi ac hac j m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) 1) 0 y = y

def UtH : Prop := ∀ (A Δ Tp Γ Y : Type) [CommRing A] [Monoid Δ] [One Tp] [Group Γ] [MulAction Γ Y] (U : Ultrafilter ℕ) (p : ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (𝔇 : PatchedFunctor A Δ Tp U)
  (𝒢 : Type) [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
  (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (m : ℕ) (Pl : Type) [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)), IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω →
  (∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))) →
  ∀ (nv : P.Δ → A) (tU : Pl → ℕ → Tp), (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') →
  ∀ v, ∀ k ≤ m, ∀ y, hkM p 𝔇 gI V Mi ac hac j m K L ω v (doubleCosetIndicator₃ (A := A) (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k)) 0 y =
    (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) • y

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

set_option maxHeartbeats 1000000 in
theorem heckeAction_of_indicator_laws (hConv : KernelConvolutionComp) (hComm : HeckeOperatorsCommute₃) (hOne : IwahoriIndicatorIdentity₂) (hUt : UtH) : PaA := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L ω tU Mi
    V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 hac0 hcvN hci g1 g2 g3
  have hKM : ∀ g ∈ P.K, g ∈ Mi := fun g hg => (hMi g).2 fun v => iwahoriSubgroup_int _ _ ((hKi g).1 hg v)
  have hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω :=
    ⟨g1, g2, hKM, ac_eq_act_of_mem_K 𝔇 V Mi ac P e nv hP.cls hacn hnvc hn1, hKi, hMi, IwahoriDoubleCosetFiniteness.iwahori_doubleCoset_finite_holds⟩
  have hcv : ∀ v x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv v • x := fun v x => hac0 v _ rfl x
  have hC := hConv A Δ Tp Γ U p 𝔇 𝒢 gI V Mi ac hacF j P e m Pl K L ω hs
  have hCm := hComm A Δ Tp Γ U p 𝔇 𝒢 gI V Mi ac hacF j P e m Pl K L ω hs
  have h1 := hOne A Δ Tp Γ Y U p R 𝒳 𝒜 ℬ 𝔇 𝒢 gI V Mi ac hacF j P e φ ε m Pl K L ω hP hs g3
  have hU := hUt A Δ Tp Γ Y U p R 𝒳 𝒜 ℬ 𝔇 𝒢 gI V Mi ac hacF j P e φ ε m Pl K L ω hP hs g3 nv tU ht hacn hnvc
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  refine ⟨fun v => LinearMap.ext fun y => ?_, fun v f g hf hg => LinearMap.ext fun y => ?_,
    fun v c f hf y => ?_, fun v f g hf hg => LinearMap.ext fun y => ?_, fun v k hk y => ?_,
    fun v w hvw f g hf hg => LinearMap.ext fun y => ?_, fun r v f hf y => ?_⟩
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodInd 1), rho_ind p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v)
      1 (one_int v) y, Module.End.one_apply]
    exact h1 v y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodAdd hf hg), LinearMap.add_apply,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg]
    exact rho_add p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v) hf hg y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodSmul hf c), placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf]
    exact rho_smul p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v) hf c y
  · obtain ⟨hgood, hm⟩ := rho_mul p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v) (hC v) hf hg
    rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hgood, Module.End.mul_apply,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg]
    exact hm y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodInd _), rho_ind p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v)
      _ (lam_int v k) y]
    exact hU v k hk y
  · rw [Module.End.mul_apply, Module.End.mul_apply, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg]
    exact rho_comm p 𝔇 hacF j hs v w (cv v) (cv w) (civ v) (civ w) (hci v) (hcv v) (hci w) (hcv w) (hCm v w hvw) hf hg y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf]
    exact rho_cen p 𝔇 hacF j (civ v) f _ (fun n => (hP.h0 n _).2 ⟨r n, rfl⟩) y

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace ChangeOfWeight
namespace InducedFunctionInclusion

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)
  (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl)

omit [DecidableEq Pl] in
theorem commonDenomExponent_indicator : commonDenomExponent p m K v (maximalCompactIndicator (L v) m (Ap A p)) = 0 := by
  classical
  have hex : ∃ N, ∀ x, ∃ a : A, algebraMap A (Ap A p) a = ((p : ℕ) : Ap A p) ^ N * maximalCompactIndicator (L v) m (Ap A p) x :=
    ⟨0, fun x => by
      unfold maximalCompactIndicator
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩⟩
  unfold commonDenomExponent
  rw [dif_pos hex, Nat.find_eq_zero]
  intro x
  unfold maximalCompactIndicator
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

theorem kap_one : singlePlaceKernel m K L ω v (fun x => invertPrimeNumerator p 0 (maximalCompactIndicator (L v) m (Ap A p) x)) =
    iwahoriOutsideKernel L ω (invertPrimeNumerator p 0 (1 : Ap A p)) {v} := by
  funext g
  unfold singlePlaceKernel iwahoriOutsideKernel maximalCompactIndicator
  by_cases h1 : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  · rw [if_pos h1]
    dsimp only
    by_cases h2 : ω g v ∈ integralGL₂ (L v) m
    · have hs : isIwahoriOutside L ω {v} g := ⟨fun w => by
          by_cases hw : w = v
          · subst hw; exact h2
          · exact (h1 w hw).1, fun w hw => h1 w (by simpa using hw)⟩
      rw [if_pos h2, if_pos hs, Finset.card_singleton, pow_one]
    · have hs : ¬ isIwahoriOutside L ω {v} g := fun h => h2 (h.1 v)
      rw [if_neg h2, if_neg hs]
      unfold invertPrimeNumerator
      rw [if_pos rfl]
  · have hs : ¬ isIwahoriOutside L ω {v} g := fun h => h1 fun w hw => h.2 w (by simpa using hw)
    rw [if_neg h1, if_neg hs]

theorem shiftExponent_indicator (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) :
    kS Mi m K L ω v (fun x => invertPrimeNumerator p 0 (maximalCompactIndicator (L v) m (Ap A p) x)) = 0 := by
  have h0 : ∀ g, singlePlaceKernel m K L ω v (fun x => invertPrimeNumerator p 0 (maximalCompactIndicator (L v) m (Ap A p) x)) g ≠ 0 →
      singlePlaceShiftElement m K L ω v ^ 0 * g ∈ Mi := fun g hg => by
    rw [kap_one] at hg
    unfold iwahoriOutsideKernel at hg
    split_ifs at hg with hs
    · rw [pow_zero]; exact one_mul_mem_of_isIwahoriOutside hMi hs
    · exact absurd rfl hg
  classical
  unfold kS
  rw [dif_pos ⟨0, h0⟩, Nat.find_eq_zero]
  exact h0

theorem placeKernelOperator_indicator (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) (ci : Ap A p) :
    letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
    letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
    placeKernelOperator₂ p 𝔇 gI V Mi ac hac j m K L ω v ci (maximalCompactIndicator (L v) m (Ap A p)) = 0 ∨
      ∀ y, placeKernelOperator₂ p 𝔇 gI V Mi ac hac j m K L ω v ci (maximalCompactIndicator (L v) m (Ap A p)) y =
        awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (iwahoriOutsideKernel L ω (invertPrimeNumerator p 0 (1 : Ap A p)) {v}) 1 j)
          (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇)) y := by
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  unfold placeKernelOperator₂
  split_ifs with h
  · right
    intro y
    show additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci (maximalCompactIndicator (L v) m (Ap A p)) y = _
    have hs : scale₃ p Mi m K L ω v ci (maximalCompactIndicator (L v) m (Ap A p)) = 1 := by
      unfold scale₃
      rw [commonDenomExponent_indicator, shiftExponent_indicator p Mi m K L ω v hMi, pow_zero, pow_zero, mul_one]
    unfold additiveKernelOperator
    rw [AddMonoidHom.comp_apply, DistribMulAction.toAddMonoidHom_apply, hs, map_one, one_smul]
    unfold opB
    refine awayLocalizedAddHom_congr _ _ _ _ _ (fun x => ?_) y
    rw [commonDenomExponent_indicator, kap_one, shiftExponent_indicator p Mi m K L ω v hMi, pow_zero]
  · left; rfl

end
end InducedFunctionInclusion
end ChangeOfWeight
end
end
