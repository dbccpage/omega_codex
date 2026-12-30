import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace GrothendieckMonodromy₂

section expo
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem pow_intertw (M M' Y : Matrix (Fin n) (Fin n) K) (h : M * Y = Y * M') (i : ℕ) :
    M ^ i * Y = Y * M' ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

theorem exp_intertw {M M' Y : Matrix (Fin n) (Fin n) K} (hM : IsNilpotent M) (hM' : IsNilpotent M')
    (h : M * Y = Y * M') : IsNilpotent.exp M * Y = Y * IsNilpotent.exp M' := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨b, hb⟩ := hM'
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left a b) ha), IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right a b) hb),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, pow_intertw M M' Y h]

theorem exp_transpose {M : Matrix (Fin n) (Fin n) K} (hM : IsNilpotent M) : (IsNilpotent.exp M)ᵀ = IsNilpotent.exp Mᵀ := by
  obtain ⟨a, ha⟩ := hM
  have hT : Mᵀ ^ a = 0 := by rw [← Matrix.transpose_pow, ha, Matrix.transpose_zero]
  rw [IsNilpotent.exp_eq_sum ha, IsNilpotent.exp_eq_sum hT, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

theorem dual_exp (u Y : GL (Fin n) K) (N : Matrix (Fin n) (Fin n) K) (t : K) (hN : IsNilpotent N)
    (hu : u.val = IsNilpotent.exp (t • N)) (hY : -Nᵀ * Y.val = Y.val * N) : (u⁻¹).valᵀ = Y.val * u.val * (Y⁻¹).val := by
  have hn : IsNilpotent (t • N) := by
    obtain ⟨a, ha⟩ := hN; exact ⟨a, by rw [smul_pow, ha, smul_zero]⟩
  have hinv : (u⁻¹).val = IsNilpotent.exp (-(t • N)) := by
    have h1 : u.val * IsNilpotent.exp (-(t • N)) = 1 := by rw [hu, IsNilpotent.exp_mul_exp_neg_self hn]
    calc (u⁻¹).val = (u⁻¹).val * (u.val * IsNilpotent.exp (-(t • N))) := by rw [h1, mul_one]
      _ = IsNilpotent.exp (-(t • N)) := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hT : (-(t • N))ᵀ = t • (-Nᵀ) := by rw [Matrix.transpose_neg, Matrix.transpose_smul, smul_neg]
  have hnT : IsNilpotent (t • (-Nᵀ)) := by
    obtain ⟨a, ha⟩ := hn.neg; exact ⟨a, by rw [← hT, ← Matrix.transpose_pow, ha, Matrix.transpose_zero]⟩
  rw [hinv, exp_transpose hn.neg, hT]
  have := exp_intertw hnT hn (show t • (-Nᵀ) * Y.val = Y.val * (t • N) by rw [smul_mul_assoc, hY, mul_smul_comm])
  rw [← hu] at this
  calc IsNilpotent.exp (t • -Nᵀ) = IsNilpotent.exp (t • -Nᵀ) * Y.val * (Y⁻¹).val := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = Y.val * u.val * (Y⁻¹).val := by rw [this]
end expo

section groth
variable {l n : ℕ} [Fact l.Prime]

theorem rep_one {F : DworkFamily.St.Fld} {ρ : DworkFamily.St.Rep l n} (hρ : DworkFamily.St.IsRep F ρ) : ρ 1 = 1 := by
  have := hρ.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem grothendieck_monodromy_exp (F : DworkFamily.St.Fld) [hF : FiniteDimensional ℚ F] (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal)
    (hl : (l : DworkFamily.St.Zb) ∉ P) (ρ : DworkFamily.St.Rep l n) (hρ : DworkFamily.St.IsRep F ρ) :
    ∃ (L : DworkFamily.St.Fld) (N0 : Matrix (Fin n) (Fin n) (DworkFamily.St.Ql l)) (t : DworkFamily.St.AbsGaloisRat → DworkFamily.St.Ql l), FiniteDimensional ℚ L ∧
      IsNilpotent N0 ∧ ∀ g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal F, g ∈ DworkFamily.St.Gal L → (ρ g).val = IsNilpotent.exp (t g • N0) := by
  have hGal : ∀ g, g ∈ CharactersWithLocalConditions.Gal F → g ∈ DworkFamily.St.Gal F := fun g h => h
  obtain ⟨⟨V, hV⟩, -⟩ := WeilDeligneTheory.groth l n (WeilDeligneTheory.ptP F hF P hP) (fun g => (ρ g).val) hl
    (fun a ha b hb => by
      show (ρ (a * b)).val = (ρ a).val * (ρ b).val
      rw [hρ.1 a (hGal a ha.2) b (hGal b hb.2), Units.val_mul])
    (by show (ρ 1).val = 1; rw [rep_one hρ, Units.val_one])
    (hρ.2.mono fun g hg => hGal g hg.2)
  obtain ⟨Fr, t, -, -, hw⟩ := hV
  obtain ⟨L, hL, hs⟩ := V.smooth
  refine ⟨L, V.N, t, hL, V.nil, fun g hg hgL => ?_⟩
  haveI := hP
  have hII : g ∈ WeilDeligneTheory.LocalInertiaGroup F P := hg
  have hWW := WeilDeligneTheory.localInertiaGroup_le_weilGroup hII
  have := hw 0 g hII ⟨g, hWW⟩ (by simp)
  rw [hs ⟨g, hWW⟩ hII hgL, one_mul] at this
  exact this
end groth

end GrothendieckMonodromy₂
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace NonPolarizableAndCovers.TateSeparationTensor
open PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem tate_sep {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {w w' : ℤ} (hne : w ≠ w') {z : ℂ_[p]}
    (hz : z ≠ 0) : ∃ g ∈ U, eC g ^ (-w) * σC g z ≠ eC g ^ (-w') * z := by
  by_contra hc
  push Not at hc
  refine hz ((PadicHodge.tate U hU z).2 (w - w') (sub_ne_zero.2 hne) fun g hg => ?_)
  have e := hc g hg
  rw [coe_epsL_zpow_eq_eC_zpow]
  have h0 := cyclotomicCharacter_padicComplex_ne_zero g
  calc σC g z = eC g ^ w * (eC g ^ (-w) * σC g z) := by
        rw [← mul_assoc, ← zpow_add₀ h0, add_neg_cancel, zpow_zero, one_mul]
    _ = eC g ^ (w - w') * z := by rw [e, ← mul_assoc, ← zpow_add₀ h0, sub_eq_add_neg]

def cM (Y : Matrix (Fin n) (Fin m) (Qp p)) : Matrix (Fin n) (Fin m) ℂ_[p] := Y.map (cA (p := p))

theorem cM_add (X Y : Matrix (Fin n) (Fin m) (Qp p)) : cM (X + Y) = cM X + cM Y := by
  ext i k; simp [cM]
theorem cM_smul (c : Qp p) (Y : Matrix (Fin n) (Fin m) (Qp p)) : cM (c • Y) = cA c • cM Y := by
  ext i k; simp [cM]
theorem cM_zero : cM (0 : Matrix (Fin n) (Fin m) (Qp p)) = 0 := by ext i k; simp [cM]

def SpanOverCp (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))) : Submodule ℂ_[p] (Matrix (Fin n) (Fin m) ℂ_[p]) :=
  Submodule.span ℂ_[p] (cM '' T)

theorem TC_eq_span_image (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))) (s : Set (Matrix (Fin n) (Fin m) (Qp p)))
    (hs : Submodule.span (Qp p) s = T) : SpanOverCp T = Submodule.span ℂ_[p] (cM '' s) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Y, hY, rfl⟩
    rw [← hs] at hY
    induction hY using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [cM_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [cM_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [cM_smul]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono (hs ▸ Submodule.subset_span))

theorem map_smul_galois (g : Γ p) (c : ℂ_[p]) (X : Matrix (Fin n) (Fin m) ℂ_[p]) :
    (c • X).map (σC g) = σC g c • X.map (σC g) := by ext i k; simp

theorem cM_fix {g : Γ p} {y : Matrix (Fin n) (Fin m) (Qp p)} (h : ∀ i k, g (y i k) = y i k) :
    (cM y).map (σC g) = cM y := by
  ext i k
  change σC g (cA (y i k)) = cA (y i k)
  exact (σC_coe g _).trans (congrArg _ (h i k))

theorem semilinear_action_mem_TC (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ (R1 : Matrix (Fin n) (Fin n) ℂ_[p])
      (R2 : Matrix (Fin m) (Fin m) ℂ_[p]), (∀ Y ∈ T, R1 * cM Y * R2ᵀ ∈ SpanOverCp T) →
      ∀ X ∈ SpanOverCp T, R1 * X.map (σC g) * R2ᵀ ∈ SpanOverCp T := by
  obtain ⟨s, hfin, hs⟩ := Submodule.fg_def.1 (IsNoetherian.noetherian T)
  have : Finite s := hfin.to_subtype
  obtain ⟨U, hU, hfix⟩ := PadicHodge.open_fin (ι := s × Fin n × Fin m)
    (P := fun i g => g ((i.1 : Matrix (Fin n) (Fin m) (Qp p)) i.2.1 i.2.2) = (i.1 : Matrix (Fin n) (Fin m) (Qp p)) i.2.1 i.2.2)
    fun _ => open_stab _
  refine ⟨U, hU, fun g hg R1 R2 hR X hX => ?_⟩
  rw [TC_eq_span_image T s hs] at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [cM_fix fun i k => hfix g hg (⟨y, hy⟩, i, k)]
    exact hR y (hs ▸ Submodule.subset_span hy)
  | zero =>
    rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul_galois, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

theorem linear_action_mem_TC (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))) (M1 : Matrix (Fin n) (Fin n) (Qp p))
    (M2 : Matrix (Fin m) (Fin m) (Qp p)) (h : ∀ Y ∈ T, M1 * Y * M2ᵀ ∈ T) :
    ∀ X ∈ SpanOverCp T, M1.map (cA (p := p)) * X * (M2.map (cA (p := p)))ᵀ ∈ SpanOverCp T := by
  intro X hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have e : M1.map (cA (p := p)) * cM y * (M2.map (cA (p := p)))ᵀ = cM (M1 * y * M2ᵀ) := by
      simp only [cM, Matrix.map_mul, Matrix.transpose_map]
    rw [e]; exact Submodule.subset_span ⟨_, h y hy, rfl⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

theorem mem_of_mem_span_baseChange (T : Submodule (Qp p) (Matrix (Fin n) (Fin m) (Qp p))) (Y : Matrix (Fin n) (Fin m) (Qp p))
    (h : cM Y ∈ SpanOverCp T) : Y ∈ T := by
  by_contra hY
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hY
  have hfY : ∀ Y' : Matrix (Fin n) (Fin m) (Qp p), f Y' = ∑ i, ∑ k, f (single i k 1) * Y' i k := fun Y' => by
    conv_lhs => rw [matrix_eq_sum_single Y']
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show single i k (Y' i k) = Y' i k • single i k (1 : Qp p) by rw [smul_single, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, mul_comm]
  let F : Matrix (Fin n) (Fin m) ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun X => ∑ i, ∑ k, cA (f (single i k 1)) * X i k
      map_add' := fun X X' => by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring }
  have hF : ∀ Y' : Matrix (Fin n) (Fin m) (Qp p), F (cM Y') = cA (f Y') := fun Y' => by
    rw [hfY]
    simp only [map_sum, map_mul]
    rfl
  have hle : SpanOverCp T ≤ LinearMap.ker F := Submodule.span_le.2 (by
    rintro _ ⟨Y', hY', rfl⟩
    change F (cM Y') = 0
    rw [hF, LinearMap.mem_ker.1 (hf2 hY'), map_zero])
  have := LinearMap.mem_ker.1 (hle h)
  rw [hF] at this
  exact hf1 ((map_eq_zero_iff _ (cA (p := p)).toRingHom.injective).1 this)

end NonPolarizableAndCovers.TateSeparationTensor
end
end
