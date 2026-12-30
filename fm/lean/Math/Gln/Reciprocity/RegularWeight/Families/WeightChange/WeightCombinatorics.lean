import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Classical

namespace PeriodModule
namespace MonotoneWeightCombinatorics
variable {m : ℕ}

theorem eq_of_mono {a b : Fin m → ℤ} (ha : Monotone a) (hb : Monotone b)
    (h : Finset.univ.val.map a = Finset.univ.val.map b) : a = b := by
  have h1 : (List.ofFn a : Multiset ℤ) = (List.ofFn b : Multiset ℤ) := by
    rw [← Fin.univ_val_map, ← Fin.univ_val_map]; exact h
  exact List.ofFn_injective ((Multiset.coe_eq_coe.1 h1).eq_of_pairwise' ha.sortedLE_ofFn.pairwise hb.sortedLE_ofFn.pairwise)

theorem monotone_rev_add_of_antitone {ν : Fin m → ℤ} (h : Antitone ν) : Monotone fun l : Fin m => ν l.rev + (l.val : ℤ) := fun a b hab => by
  have h1 : ν a.rev ≤ ν b.rev := h (Fin.rev_le_rev.2 hab)
  have h2 : (a.val : ℤ) ≤ b.val := by exact_mod_cast hab
  show ν a.rev + (a.val : ℤ) ≤ ν b.rev + (b.val : ℤ)
  omega

theorem exists_eq_of_multiset_map_eq {a b : Fin m → ℤ} (h : Finset.univ.val.map a = Finset.univ.val.map b) (l : Fin m) : ∃ l', a l = b l' := by
  have : a l ∈ Finset.univ.val.map b := h ▸ Multiset.mem_map_of_mem a (Finset.mem_univ l)
  obtain ⟨l', -, e⟩ := Multiset.mem_map.1 this
  exact ⟨l', e.symm⟩

theorem initialSum_add (a b : Fin m → ℤ) (i : ℕ) : partialWeightSum (fun l => a l + b l) i = partialWeightSum a i + partialWeightSum b i := by
  unfold partialWeightSum; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

theorem initialSum_sum {r : ℕ} (n : Fin r → ℤ) (a : Fin r → Fin m → ℤ) (i : ℕ) :
    partialWeightSum (fun b => ∑ l, n l * a l b) i = ∑ l, n l * partialWeightSum (a l) i := by
  unfold partialWeightSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

theorem sw_rev_eq_sum_sub_sum (a : Fin m → ℤ) (i : ℕ) :
    partialWeightSum (fun l => a l.rev) i = ∑ k, a k - ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val + i < m), a k := by
  unfold partialWeightSum
  rw [← Equiv.sum_comp Fin.revPerm, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := k.2
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  split_ifs <;> first | omega | simp

theorem sw_rev_le_of_domLe {w lam : Fin m → ℤ} (h : PhiModuleTheory.O.DomLe w lam) (i : ℕ) :
    partialWeightSum (fun l => lam l.rev) i ≤ partialWeightSum (fun l => w l.rev) i := by
  rw [sw_rev_eq_sum_sub_sum, sw_rev_eq_sum_sub_sum, h.1]
  by_cases hi : i < m
  · have := h.2 ⟨m - 1 - i, by omega⟩
    have e : Finset.univ.filter (fun k : Fin m => k.val + i < m) =
        Finset.univ.filter (· ≤ (⟨m - 1 - i, by omega⟩ : Fin m)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [e]; omega
  · have e : Finset.univ.filter (fun k : Fin m => k.val + i < m) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [e]; simp

theorem mul_le_initialSum {a : Fin m → ℤ} {lo : ℤ} (h : ∀ l, lo ≤ a l) {i : ℕ} (hi : i ≤ m) : i * lo ≤ partialWeightSum a i := by
  have e : (i : ℤ) * lo = ∑ l : Fin m, if l.val < i then lo else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hi]; simp
  rw [e]; unfold partialWeightSum
  exact Finset.sum_le_sum fun l _ => by split_ifs; exacts [h l, le_rfl]

theorem box {w lam a : Fin m → ℤ} {lo hi : ℤ} (hl : Antitone lam) (hw : PhiModuleTheory.O.InBox w lam)
    (hm : Finset.univ.val.map (fun l : Fin m => lam l.rev + (l.val : ℤ)) = Finset.univ.val.map a)
    (hb : ∀ l, lo + (m : ℕ) ≤ a l ∧ a l + (m : ℕ) ≤ hi) (b : Fin m) :
    lo ≤ w b.rev + (b.val : ℤ) ∧ w b.rev + (b.val : ℤ) ≤ hi := by
  obtain ⟨x, y, h1, h2⟩ := hw b.rev
  have hp : 0 < m := b.pos
  obtain ⟨l0, e0⟩ := exists_eq_of_multiset_map_eq hm ⟨0, hp⟩
  obtain ⟨l1, e1⟩ := exists_eq_of_multiset_map_eq hm ⟨m - 1, by omega⟩
  have a0 : lam (⟨0, hp⟩ : Fin m).rev ≤ lam x := hl (by rw [Fin.le_def, Fin.val_rev]; have := x.2; simp only; omega)
  have a1 : lam y ≤ lam (⟨m - 1, by omega⟩ : Fin m).rev := hl (by rw [Fin.le_def, Fin.val_rev]; simp only; omega)
  have b0 := (hb l0).1
  have b1 := (hb l1).2
  have := b.2
  simp only at e0 e1
  constructor <;> omega

end MonotoneWeightCombinatorics
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def stepDim {E : PadicCoeffField p} {m : ℕ} (D : FramedDeformation.GlobalLiftingData p E m) {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R Em Tp) : ℕ :=
  D.dim (Fintype.card Pd.V * m ^ 2 + ∑ v, (Pd.H v).index * (m * (m - 1) / 2))

def StepRingP : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (D : FramedDeformation.GlobalLiftingData p E m) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (a c : ℕ)
  (g : Pd.V → ℕ) (IsB : Pd.V → Sg E → Prop) (kB : Pd.V → ℕ → Sg E → ℕ) (IsA : Pd.V → Γ p → Prop)
  (lo hi : Pd.V → Γ p → ℤ) (nB : ℕ) (blk : Pd.V → Fin m → Fin nB) (θ : Pd.V → Fin nB → Γ p → (PadicHodge.OE E)ˣ)
  (ρe : Fin 2 → Pd.V → Γ p → GL (Fin m) (PadicHodge.OE E)) (ηe : Fin 2 → Pd.V → ℕ → Γ p → (PadicHodge.OE E)ˣ)
  (ew₀ : Pd.V → ℕ → Γ p → ℤ) (u₀ : Tp → LocalLiftingRing.OE E)
  (Θ : Pd.V → ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (eΘ : Pd.V → ℕ → Fin r → Γ p → ℤ) (wΘ : Pd.V → ℕ → Fin r → LocalLiftingRing.OE E)
  (ν₀ : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n₁ : Fin r → ℕ)
  (wt : Fin 2 → Pd.V → Γ p → Fin m → ℤ) (ew : Fin 2 → Pd.V → ℕ → Γ p → ℤ)
  (Φ : (Fin r → ℕ) → (Em → Fin m → ℤ) → Prop) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → ¬ D.pol → FramedDeformation.Unif ϖ → Pd.Ok E → Pd.k = D.L →
  (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R)) →
  (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  Pd.IsMultiplicativelyDetermined (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) → (∀ v (i : Fin (m + 1)), u₀ (Pd.tU v i) ≠ 0) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c →
  (∀ v b, ChR (Pd.H v) (θ v b) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((θ v b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v, Rp (Pd.H v) (fun h => (ρe 0 v h).val) ∧ (∀ h ∈ Pd.H v, ∀ s t, (ρe 0 v h).val s t ≠ 0 → blk v s = blk v t) ∧
    ∀ h ∈ Pd.H v, ∀ s t, ‖((((ρe 0 v h).val - 1) s t : PadicHodge.OE E) : Qp p)‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ (c + 2)) →
  (∀ v, ∀ h ∈ Pd.H v, ∀ s t, (((ρe 1 v h).val s t : PadicHodge.OE E) : Qp p) =
    (((θ v (blk v s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
  (∀ v i, ChR (Pd.H v) (ηe 0 v i) ∧ ∀ h ∈ Pd.H v, ‖(((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖) →
  (∀ v i, ∀ h ∈ Pd.H v, (((ηe 1 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * ∏ l, (((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n₁ l) →
  (∀ v i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (ηe 0 v i) (Pd.aU ν₀ (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) v i) (ew₀ v i)) →
  (∀ v i l, ChR (Pd.H v) (Θ v i l) ∧ ∀ h ∈ Pd.H v, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ v i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) →
  (∀ v i l, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (Θ v i l)
      (((wΘ v i l : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ Pd.T v, Pd.π v δ ^ partialWeightSum (fun b : Fin m => dir l (Pd.em v δ) b.rev) i) (eΘ v i l) ∧
    (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ wΘ v i l - 1) →
  (∀ s v, BasePointHypotheses (Pd.H v) m (g v) (IsB v) (kB v) (IsA v) (lo v) (hi v) (ρe s v) (ηe s v) (wt s v) (ew s v)) →
  (∃ K : Set ℤ, K.Infinite ∧ ∀ k ∈ K, ∀ v (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ),
    (∀ h ∈ Pd.H v, ∀ s t, (((ρ h).val s t : PadicHodge.OE E) : Qp p) =
      ((((θ v (blk v s) h ^ k : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p) * (((ρe 0 v h).val s t : PadicHodge.OE E) : Qp p)) →
    (∀ i, ∀ h ∈ Pd.H v, (((η i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
      (((ηe 0 v i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
        ∏ l, ((((Θ v i l h ^ (k * (n₁ l : ℤ)) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p)) →
    (∀ i, 1 ≤ i → i ≤ m → HasPer (Pd.H v) (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (g v) (kB v i)) ∧
      ∀ δ, IsA v δ → PhiModuleTheory.T.IsTauDeRham (Pd.H v) (toL ρ) δ (lo v δ) (hi v δ)) →
  (∀ n w, Φ n w → ∀ v, (∀ i δ, 1 ≤ i → i ≤ m →
      ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ ≤ g v + partialWeightSum (Pd.hw w v δ) i) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB v i σ : ℤ) ≤ g v + partialWeightSum (Pd.hw w v δ) i - (ew₀ v i δ + ∑ l, (n l : ℤ) * eΘ v i l δ)) ∧
    ∀ δ, IsA v δ → ∀ b, lo v δ ≤ Pd.hw w v δ b ∧ Pd.hw w v δ b ≤ hi v δ) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
    (ρe e v γ).val.map (fun o : PadicHodge.OE E => (o : Qp p))) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  ∃ (Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (σR : Fin r → Rt.R) (bR : Tp → Rt.R) (J₁ : Ideal Rt.R)
    (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt) (XP : PolarisedDeformation.Pt Rt → Prop) (nY : ℕ) (tY : Fin nY → Tp) (cY : ℕ),
    (∀ i, σR i ∈ IsLocalRing.maximalIdeal Rt.R) ∧ (∀ i, dg 0 (σR i) = 0 ∧ dg 1 (σR i) = sc * (n₁ i : LocalLiftingRing.OE E)) ∧
    (∃ eY : Fin nY ≃ Pd.V × Fin m, ∀ j, tY j = Pd.tU (eY j).1 (eY j).2.succ) ∧
    (∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (Pd.tU v i) ^ Pd.ex t v i) ∧ (∀ v, bR (Pd.tU v 0) = 1) ∧
    (∀ t, dg 0 (bR t) = u₀ t ∧ ∃ y ∈ IsLocalRing.maximalIdeal Rt.R, bR t = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ t) * (1 + y)) ∧
    (∀ v (i : Fin m), dg 1 (bR (Pd.tU v i.succ)) = u₀ (Pd.tU v i.succ) * ∏ l, wΘ v (i.val + 1) l ^ n₁ l) ∧
    (dg 0).comp ιR = y₀ ∧ (dg 1).comp ιR = y₁ ∧ d₀.comp ιR = yS ∧ (∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) ∧
    (∀ (s : Fin 2) (k : ℕ), k ≤ r → FramedDeformation.TanLe (J₁ ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
      x = σR i - algebraMap (LocalLiftingRing.OE E) Rt.R (dg s (σR i))}) (stepDim p D Pd + (r - k)) (dg s)) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ x : B.R, x ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y x ≠ 0 ∧ XP (y.comp f)) → J₁ ≤ RingHom.ker f) ∧
    (∀ (s : Fin 2) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (uv : Fin nY → B.R),
      (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
      (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (dg s (ιR x)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      (∀ i, σv i - algebraMap (LocalLiftingRing.OE E) B.R (dg s (σR i)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      (∀ j, uv j - algebraMap (LocalLiftingRing.OE E) B.R (dg s (bR (tY j))) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ιR = φ ∧ (∀ i, v (σR i) = σv i) ∧ ∀ j, v (bR (tY j)) = uv j) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
      v.comp ιR = v'.comp ιR → (∀ i, v (σR i) = v' (σR i)) → (∀ j, v (bR (tY j)) = v' (bR (tY j))) → v = v') ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R),
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, x ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
      ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ιR = x ∧ ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (s : B.R →ₐ[LocalLiftingRing.OE E] C.R),
        s.comp x = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp yS → s.comp v = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp d₀) ∧
    (∀ (n : Fin r → ℕ) (y : PolarisedDeformation.Pt D.R₀) (x : PolarisedDeformation.Pt Rt) (β : FramedDeformation.FramedPlace D.F D.T → FramedDeformation.BlockMatrix₃ m (Qp p)),
      Pd.IsLimitOfRefinedPoints (Φ n) (ChangeOfWeight.wtN ν₀ dir n) (y : D.R₀.R →+* Qp p) (fun t => x (bR t)) →
      (∀ w, FramedDeformation.IsIdentityComponentMultiplierOne D.pol (β w) ∧ IsUnit (β w)) →
      (∀ w, ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w h).map (x.comp ιR) * β w = β w * (D.ρ w h).map y) →
      (∀ i, x (σR i) = ((sc * (n i : LocalLiftingRing.OE E) : LocalLiftingRing.OE E) : Qp p)) → XP x) ∧
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : Rt.R →ₐ[LocalLiftingRing.OE E] B.R) (b b' : FramedDeformation.OPt B), IsDomain B.R ∧ (p : B.R) ≠ 0 ∧
      J₁ ≤ RingHom.ker φ ∧ (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (d₀ x) ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R) ∧
      b.comp φ = dg 0 ∧ b'.comp φ = dg 1

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section loc
variable {n₀ mC : ℕ}
def blockIndex₃ (n₀ mC : ℕ) (s : Fin (n₀ * mC)) : Fin n₀ := (finProdFinEquiv.symm s).1
structure StepWeightFacts (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) : Prop where
  mono : ∀ k ≤ 1, ∀ δ, S.IsB δ → StrictMono (S.wt k δ)
  kB : ∀ i δ, 1 ≤ i → i ≤ n₀ * mC → S.IsB δ → (S.kB i δ : ℤ) = S.g + partialWeightSum (S.w δ) i - S.ew i δ
  kA : ∀ i δ, ¬ S.IsB δ → S.kB i δ = 0
structure IntegralEndPointData {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC) (H : Subgroup (Γ p))
    (f d : ℕ) (θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ) (ρe : Fin 2 → Γ p → GL (Fin (n₀ * mC)) (PadicHodge.OE E))
    (ηe : Fin 2 → ℕ → Γ p → (PadicHodge.OE E)ˣ) : Prop where
  th : ∀ b, Classicality.IsCrystallineCharacter H f (θ b) (S.bθ b ^ f) (S.dθ b) ∧ ∀ h ∈ H, (((θ b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = S.θ b h ∧
    (p : PadicHodge.OE E) ^ d ∣ ((θ b h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1
  rp : Rp H fun h => (ρe 0 h).val
  val : ∀ e : Fin 2, ∀ h ∈ H, toL (ρe e) h = S.pt C e.val h
  blk : ∀ h s t, (S.pt C 0 h).val s t ≠ 0 → blockIndex₃ n₀ mC s = blockIndex₃ n₀ mC t
  ptk : ∀ (k : ℕ) h s t, (S.pt C k h).val s t = ((S.θ (blockIndex₃ n₀ mC s) h : (Qp p)ˣ) : Qp p) ^ k * (S.pt C 0 h).val s t
  et : ∀ i, ChR H (ηe 0 i) ∧ ∀ e : Fin 2, ∀ h ∈ H,
    (((ηe e i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = if i ≤ n₀ * mC then ((S.eta e.val i h : (Qp p)ˣ) : Qp p) else 1
  cr : ∀ i ≤ n₀ * mC, Classicality.IsCrystallineCharacter H f (ηe 0 i) ((∏ l : Fin (n₀ * mC), if l.val < i then S.β l else 1) ^ f) (S.ew i)
  base : ∀ e : Fin 2, BasePointHypotheses H (n₀ * mC) S.g (fun σ => S.IsB (SemistableCompatibility.dOf σ)) (fun i σ => S.kB i (SemistableCompatibility.dOf σ)) (fun δ => ¬ S.IsB δ)
    S.lo S.hi (ρe e) (ηe e) (S.wt e.val) fun i => if i ≤ n₀ * mC then S.shiftedStepWeight e.val i else 0
structure DirectionCharacterData {E : PadicCoeffField p} (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (H : Subgroup (Γ p)) (f d : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) {r : ℕ}
    (l₀ : Fin r) (dr : Fin r → Γ p → Fin (n₀ * mC) → ℤ) (Θ : ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ)
    (wΘ : ℕ → Fin r → LocalLiftingRing.OE E) : Prop where
  chr : ∀ i l, ChR H (Θ i l) ∧ ∀ h ∈ H, (p : PadicHodge.OE E) ^ d ∣ ((Θ i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1
  cr : ∀ i l, 1 ≤ i → i ≤ n₀ * mC → Classicality.IsCrystallineCharacter H f (Θ i l)
      (((wΘ i l : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ T, π δ ^ partialWeightSum (dr l δ) i) (fun δ => partialWeightSum (dr l δ) i) ∧
    (p : LocalLiftingRing.OE E) ^ d ∣ wΘ i l - 1
  val : ∀ i, ∀ h ∈ H, (((Θ i l₀ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
    if i ≤ n₀ * mC then ∏ a, ((S.θ a h : (Qp p)ˣ) : Qp p) ^ S.cnt i a else 1
  frb : ∀ i, 1 ≤ i → i ≤ n₀ * mC → ((wΘ i l₀ : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ T, π δ ^ partialWeightSum (dr l₀ δ) i =
    ∏ l : Fin (n₀ * mC), if l.val < i then S.bθ (S.blk l) ^ f else 1
end loc

def IsStepFamilyAtPlaces {n₀ mC : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp) (E : PadicCoeffField p) (d : ℕ)
    (S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Pd.V → Fin n₀ → LRep p mC) : Prop :=
  ∀ v, (∃ Hv c', Pd.H v ≤ Hv ∧ (S v).Ok Hv (C v) c') ∧ StepCongruentAtDepth (S v) (C v) (Pd.H v) E d ∧
    ∃ ϖv, SemistableCompatibility.UnifOf (Pd.H v) ϖv ∧ ∀ δ ∈ Pd.T v, Pd.π v δ = δ ϖv
def HasHodgeTateWeightsOfStep {n₀ mC : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp)
    (S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC) (k : ℕ) (ν : Em → Fin (n₀ * mC) → ℤ) : Prop :=
  ∀ v δ, Antitone (ν (Pd.em v δ)) ∧ Finset.univ.val.map (Pd.hw ν v δ) = Finset.univ.val.map ((S v).wt k δ)

def StepRingConclusion {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} (D : FramedDeformation.GlobalLiftingData p E m) {Em Tp : Type}
    (Pd : ChangeOfWeight.PlacesOverPData p m D.R₀.R Em Tp) {r : ℕ} (ϖ sc : LocalLiftingRing.OE E) (c : ℕ) (u₀ : Tp → LocalLiftingRing.OE E) (ν₀ : Em → Fin m → ℤ)
    (dir : Fin r → Em → Fin m → ℤ) (n₁ : Fin r → ℕ) (Φ : (Fin r → ℕ) → (Em → Fin m → ℤ) → Prop)
    (α₁ : Pd.V → Fin m → Qp p) (y₀ y₁ yS : FramedDeformation.OPt D.R₀) : Prop :=
  ∃ (Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (σR : Fin r → Rt.R) (bR : Tp → Rt.R) (J₁ : Ideal Rt.R)
    (dg : Fin 2 → FramedDeformation.OPt Rt) (d₀ : FramedDeformation.OPt Rt) (XP : PolarisedDeformation.Pt Rt → Prop) (nY : ℕ) (tY : Fin nY → Tp) (cY : ℕ),
    (∀ i, σR i ∈ IsLocalRing.maximalIdeal Rt.R) ∧ (∀ i, dg 0 (σR i) = 0 ∧ dg 1 (σR i) = sc * (n₁ i : LocalLiftingRing.OE E)) ∧
    (∃ eY : Fin nY ≃ Pd.V × Fin m, ∀ j, tY j = Pd.tU (eY j).1 (eY j).2.succ) ∧
    (∀ t, bR t = ∏ v, ∏ i : Fin (m + 1), bR (Pd.tU v i) ^ Pd.ex t v i) ∧ (∀ v, bR (Pd.tU v 0) = 1) ∧
    (∀ t, dg 0 (bR t) = u₀ t ∧ ∃ y ∈ IsLocalRing.maximalIdeal Rt.R, bR t = algebraMap (LocalLiftingRing.OE E) Rt.R (u₀ t) * (1 + y)) ∧
    Pd.Ord (ChangeOfWeight.wtN ν₀ dir n₁) α₁ (fun _ => 1) (fun t => ((dg 1 (bR t) : LocalLiftingRing.OE E) : Qp p)) ∧
    (dg 0).comp ιR = y₀ ∧ (dg 1).comp ιR = y₁ ∧ d₀.comp ιR = yS ∧ (∀ s x, dg s x - d₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E)) ∧
    (∀ (s : Fin 2) (k : ℕ), k ≤ r → FramedDeformation.TanLe (J₁ ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
      x = σR i - algebraMap (LocalLiftingRing.OE E) Rt.R (dg s (σR i))}) (stepDim p D Pd + (r - k)) (dg s)) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (f : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), IsDomain B.R →
      (∀ x : B.R, x ≠ 0 → ∃ y : PolarisedDeformation.Pt B, y x ≠ 0 ∧ XP (y.comp f)) → J₁ ≤ RingHom.ker f) ∧
    (∀ (s : Fin 2) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R) (σv : Fin r → B.R) (uv : Fin nY → B.R),
      (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
      (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (dg s (ιR x)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      (∀ i, σv i - algebraMap (LocalLiftingRing.OE E) B.R (dg s (σR i)) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      (∀ j, uv j - algebraMap (LocalLiftingRing.OE E) B.R (dg s (bR (tY j))) ∈ FramedDeformation.spanAlgebraMapPow ϖ cY B.R) →
      ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ιR = φ ∧ (∀ i, v (σR i) = σv i) ∧ ∀ j, v (bR (tY j)) = uv j) ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (v v' : Rt.R →ₐ[LocalLiftingRing.OE E] B.R), (∀ x : B.R, (p : B.R) * x = 0 → x = 0) →
      v.comp ιR = v'.comp ιR → (∀ i, v (σR i) = v' (σR i)) → (∀ j, v (bR (tY j)) = v' (bR (tY j))) → v = v') ∧
    (∀ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R),
      (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, x ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
      ∃ v : Rt.R →ₐ[LocalLiftingRing.OE E] B.R, v.comp ιR = x ∧ ∀ (C : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (s : B.R →ₐ[LocalLiftingRing.OE E] C.R),
        s.comp x = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp yS → s.comp v = (Algebra.ofId (LocalLiftingRing.OE E) C.R).comp d₀) ∧
    (∀ (n : Fin r → ℕ) (y : PolarisedDeformation.Pt D.R₀) (x : PolarisedDeformation.Pt Rt) (β : FramedDeformation.FramedPlace D.F D.T → FramedDeformation.BlockMatrix₃ m (Qp p)),
      Pd.IsLimitOfRefinedPoints (Φ n) (ChangeOfWeight.wtN ν₀ dir n) (y : D.R₀.R →+* Qp p) (fun t => x (bR t)) →
      (∀ w, FramedDeformation.IsIdentityComponentMultiplierOne D.pol (β w) ∧ IsUnit (β w)) →
      (∀ w, ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w h).map (x.comp ιR) * β w = β w * (D.ρ w h).map y) →
      (∀ i, x (σR i) = ((sc * (n i : LocalLiftingRing.OE E) : LocalLiftingRing.OE E) : Qp p)) → XP x) ∧
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (φ : Rt.R →ₐ[LocalLiftingRing.OE E] B.R) (b b' : FramedDeformation.OPt B), IsDomain B.R ∧ (p : B.R) ≠ 0 ∧
      J₁ ≤ RingHom.ker φ ∧ (∀ x, φ x - algebraMap (LocalLiftingRing.OE E) B.R (d₀ x) ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R) ∧
      b.comp φ = dg 0 ∧ b'.comp φ = dg 1

variable (p)
def StepRing : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ mC : ℕ) (D : FramedDeformation.GlobalLiftingData p E (n₀ * mC)) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) D.R₀.R Em Tp) (a : ℕ), Pd.Ok E → ∃ M : ℕ, 0 < M ∧
  ∀ (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (Yc : Pd.V → GL (Fin (n₀ * mC)) (LocalLiftingRing.OE E)) (r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (c d : ℕ)
  (S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Pd.V → Fin n₀ → LRep p mC) (u₀ : Tp → LocalLiftingRing.OE E)
  (ν₀ : Em → Fin (n₀ * mC) → ℤ) (dir : Fin r → Em → Fin (n₀ * mC) → ℤ) (l₀ : Fin r)
  (Φ : (Fin r → ℕ) → (Em → Fin (n₀ * mC) → ℤ) → Prop) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → ¬ D.pol → FramedDeformation.Unif ϖ → Pd.k = D.L → (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h = ((Yc v)⁻¹ : GL (Fin (n₀ * mC)) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) *
    (if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) *
      (Yc v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R)) →
  (∀ v v' (i i' : Fin (n₀ * mC + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (n₀ * mC + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c → a + 2 ≤ d →
  IsStepFamilyAtPlaces Pd E d S C → HasHodgeTateWeightsOfStep Pd S 0 ν₀ → HasHodgeTateWeightsOfStep Pd S 1 (ChangeOfWeight.wtN ν₀ dir (Pi.single l₀ 1)) →
  (∀ l v δ, ¬ (S v).IsB δ → dir l (Pd.em v δ) = 0) → (∀ l, l ≠ l₀ → ∀ v δ b, (M : ℤ) ∣ dir l (Pd.em v δ) b) →
  Pd.Ord ν₀ (fun v b => (S v).twistedFrobeniusEigenvalue 0 b ^ Pd.f v) (fun _ => 1) (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) →
  (∀ n w, Φ n w → ∀ e, PhiModuleTheory.O.DomLe (w e) (ChangeOfWeight.wtN ν₀ dir n e) ∧ PhiModuleTheory.O.InBox (w e) (ChangeOfWeight.wtN ν₀ dir n e)) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) =
    ((S v).pt (C v) e.val γ).val) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ (n₀ * mC) Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  StepRingConclusion D Pd ϖ sc c u₀ ν₀ dir (Pi.single l₀ 1) Φ
    (fun v b => (S v).twistedFrobeniusEigenvalue 1 b ^ Pd.f v) y₀ y₁ yS

def InitialUValuesIntegral : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ mC : ℕ) (R Em Tp : Type) [CommRing R]
  (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) R Em Tp) (d : ℕ) (S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Pd.V → Fin n₀ → LRep p mC)
  (ν₀ : Em → Fin (n₀ * mC) → ℤ), Pd.Ok E → 1 ≤ d → IsStepFamilyAtPlaces Pd E d S C → HasHodgeTateWeightsOfStep Pd S 0 ν₀ →
  (∀ v (i : Fin (n₀ * mC + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  ∃ u₀ : Tp → LocalLiftingRing.OE E, (∀ t, u₀ t ≠ 0) ∧
    Pd.Ord ν₀ (fun v b => (S v).twistedFrobeniusEigenvalue 0 b ^ Pd.f v) (fun _ => 1) fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)

def IntegralFormsExist : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ mC : ℕ) (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC)
  (Hv H : Subgroup (Γ p)) (c f d : ℕ), S.Ok Hv C c → H ≤ Hv → StepCongruentAtDepth S C H E d → 1 ≤ d → Big H E → RDx H f →
  ∃ (θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ) (ρe : Fin 2 → Γ p → GL (Fin (n₀ * mC)) (PadicHodge.OE E)) (ηe : Fin 2 → ℕ → Γ p → (PadicHodge.OE E)ˣ),
    IntegralEndPointData S C H f d θ ρe ηe
def DirectionCharactersExist : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f d₀ : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p), Big H E → Classicality.EmbeddingRepresentatives H f T π → (∀ δ ∈ T, π δ ∈ E) → ∃ M : ℕ, 0 < M ∧
  ∀ (n₀ mC : ℕ) (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC) (d r : ℕ) (l₀ : Fin r)
    (dr : Fin r → Γ p → Fin (n₀ * mC) → ℤ) (ϖv : Qp p) (θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ)
    (ρe : Fin 2 → Γ p → GL (Fin (n₀ * mC)) (PadicHodge.OE E)) (ηe : Fin 2 → ℕ → Γ p → (PadicHodge.OE E)ˣ),
    d₀ ≤ d → 1 ≤ d₀ → StepCongruentAtDepth S C H E d → IntegralEndPointData S C H f d θ ρe ηe → SemistableCompatibility.UnifOf H ϖv → (∀ δ ∈ T, π δ = δ ϖv) →
    (∀ δ b, dr l₀ δ b = S.dθ (S.blk b) δ) → (∀ l δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → dr l δ = dr l δ') →
    (∀ l, l ≠ l₀ → ∀ δ b, (M : ℤ) ∣ dr l δ b) →
    ∃ (Θ : ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ) (wΘ : ℕ → Fin r → LocalLiftingRing.OE E), DirectionCharacterData S H f d₀ T π l₀ dr Θ wΘ
def WtEx : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ mC : ℕ) (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Fin n₀ → LRep p mC)
  (Hv H : Subgroup (Γ p)) (c f d : ℕ) (θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ)
  (ρe : Fin 2 → Γ p → GL (Fin (n₀ * mC)) (PadicHodge.OE E)) (ηe : Fin 2 → ℕ → Γ p → (PadicHodge.OE E)ˣ),
  S.Ok Hv C c → H ≤ Hv → IsOpen (H : Set (Γ p)) → Big H E → IntegralEndPointData S C H f d θ ρe ηe →
  StepWeightFacts S ∧ ∀ δ (σ : Sg E), Cmp δ σ → (S.IsB (SemistableCompatibility.dOf σ) ↔ S.IsB δ) ∧ ∀ i, S.kB i (SemistableCompatibility.dOf σ) = S.kB i δ
def NewtonAboveHodge : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m g i : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p) (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : Γ p → (PadicHodge.OE E)ˣ) (k : Sg E → ℕ) (wt : Γ p → Fin m → ℤ)
  (ew : Γ p → ℤ), Big H E → Classicality.EmbeddingRepresentatives H f T π → (∀ δ ∈ T, π δ ∈ E) → Rp H (fun h => (ρ h).val) → ChR H η →
  (∀ δ, Monotone (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) → (∀ δ, PhiModuleTheory.T.DBs (chL η) δ ![ew δ]) →
  (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → wt δ = wt δ' ∧ ew δ = ew δ') → 1 ≤ i → i ≤ m →
  HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) η) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k →
  ∑ δ ∈ T, partialWeightSum (wt δ) i ≤ ∑ δ ∈ T, ew δ

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge Topology

namespace PeriodModule
namespace LocalRepContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem p_ne : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem prime_pow_dvd_of_norm_le {E : PadicCoeffField p} {x : OE E} {d : ℕ} (h : ‖(x : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ d) : (p : OE E) ^ d ∣ x := by
  have hp : (p : Qp p) ^ d ≠ 0 := pow_ne_zero _ p_ne
  have hn : 0 < ‖(p : Qp p)‖ ^ d := by rw [← norm_pow]; exact norm_pos_iff.2 hp
  have hx : (x : Qp p) ∈ E := x.2.1
  refine ⟨⟨(x : Qp p) / (p : Qp p) ^ d, div_mem hx (pow_mem (natCast_mem E p) d), ?_⟩, ?_⟩
  · rw [norm_div, norm_pow, div_le_one (by rw [← norm_pow]; exact norm_pos_iff.2 hp)]; rw [← norm_pow] at hn ⊢; exact h.trans (by rw [norm_pow])
  · apply Subtype.ext
    have cp : ((p : OE E) : Qp p) = (p : Qp p) := map_natCast (OE E).val p
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, cp]
    field_simp

def lfM {E : PadicCoeffField p} {n : ℕ} (M : Matrix (Fin n) (Fin n) (Qp p)) (h : ∀ s t, M s t ∈ E ∧ ‖M s t‖ ≤ 1) :
    Matrix (Fin n) (Fin n) (OE E) := fun s t => ⟨M s t, h s t⟩

theorem integralLiftMatrix_apply {E : PadicCoeffField p} {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} (h : ∀ s t, M s t ∈ E ∧ ‖M s t‖ ≤ 1) (s t : Fin n) :
    ((lfM M h s t : OE E) : Qp p) = M s t := rfl

theorem integralLiftMatrix_mul {E : PadicCoeffField p} {n : ℕ} {A B C : Matrix (Fin n) (Fin n) (Qp p)} (hA : ∀ s t, A s t ∈ E ∧ ‖A s t‖ ≤ 1)
    (hB : ∀ s t, B s t ∈ E ∧ ‖B s t‖ ≤ 1) (hC : ∀ s t, C s t ∈ E ∧ ‖C s t‖ ≤ 1) (e : A * B = C) :
    lfM A hA * lfM B hB = lfM C hC := by
  ext s t
  rw [integralLiftMatrix_apply, ← e, Matrix.mul_apply, Matrix.mul_apply]
  simp [lfM]

theorem integralLiftMatrix_one {E : PadicCoeffField p} {n : ℕ} (h : ∀ s t, (1 : Matrix (Fin n) (Fin n) (Qp p)) s t ∈ E ∧ ‖(1 : Matrix (Fin n) (Fin n) (Qp p)) s t‖ ≤ 1) :
    lfM 1 h = 1 := by
  ext s t
  rw [integralLiftMatrix_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem one_int {E : PadicCoeffField p} {n : ℕ} : ∀ s t, (1 : Matrix (Fin n) (Fin n) (Qp p)) s t ∈ E ∧ ‖(1 : Matrix (Fin n) (Fin n) (Qp p)) s t‖ ≤ 1 := by
  intro s t
  rw [Matrix.one_apply]
  split_ifs <;> simp [one_mem, zero_mem]

section gl
variable {E : PadicCoeffField p} {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n}

theorem integralLiftMatrix_congr {A B : Matrix (Fin n) (Fin n) (Qp p)} (hA : ∀ s t, A s t ∈ E ∧ ‖A s t‖ ≤ 1)
    (hB : ∀ s t, B s t ∈ E ∧ ‖B s t‖ ≤ 1) (e : A = B) : lfM A hA = lfM B hB := by
  subst e; rfl

theorem coe_sub_one {A : Matrix (Fin n) (Fin n) (Qp p)} (hA : ∀ s t, A s t ∈ E ∧ ‖A s t‖ ≤ 1) (s t : Fin n) :
    (((lfM A hA - 1) s t : OE E) : Qp p) = (A - 1) s t := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Subalgebra.coe_sub, integralLiftMatrix_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

def HasIntegralEntriesOn (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∀ h ∈ H, ∀ s t, (ρ h).val s t ∈ E ∧ ‖(ρ h).val s t‖ ≤ 1

theorem one_eq (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) : ρ 1 = 1 := by
  have h := hm 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact mul_left_cancel (a := ρ 1) (by rw [mul_one]; exact h.symm)

theorem inv_eq (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {g : Γ p} (hg : g ∈ H) :
    (ρ g).val * (ρ g⁻¹).val = 1 ∧ (ρ g⁻¹).val * (ρ g).val = 1 := by
  rw [← Units.val_mul, ← Units.val_mul, ← hm g hg _ (H.inv_mem hg), ← hm _ (H.inv_mem hg) g hg, mul_inv_cancel,
    inv_mul_cancel, one_eq hm, Units.val_one]
  exact ⟨rfl, rfl⟩

def glOf (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : LRep p n) (hI : HasIntegralEntriesOn E H ρ)
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (g : Γ p) : GL (Fin n) (OE E) :=
  if hg : g ∈ H then
    { val := lfM (ρ g).val (hI g hg)
      inv := lfM (ρ g⁻¹).val (hI _ (H.inv_mem hg))
      val_inv := by rw [integralLiftMatrix_mul _ _ one_int (inv_eq hm hg).1]; exact integralLiftMatrix_one _
      inv_val := by rw [integralLiftMatrix_mul _ _ one_int (inv_eq hm hg).2]; exact integralLiftMatrix_one _ }
  else 1

theorem glOf_val (hI : HasIntegralEntriesOn E H ρ) (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {g : Γ p} (hg : g ∈ H) :
    (glOf E H ρ hI hm g).val = lfM (ρ g).val (hI g hg) := by
  simp [glOf, hg]

theorem coe_integralRep_eq (hI : HasIntegralEntriesOn E H ρ) (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {g : Γ p} (hg : g ∈ H) :
    toL (glOf E H ρ hI hm) g = ρ g := by
  apply Units.ext
  ext s t
  show ((glOf E H ρ hI hm g).val s t : Qp p) = _
  rw [glOf_val hI hm hg, integralLiftMatrix_apply]

theorem exists_open_subgroup_norm_sub_one_le₂ (hr : IsRepL H ρ) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have hc : ContinuousAt (fun g => (ρ g).val) 1 := hr.2.2.continuousAt (hr.1.mem_nhds H.one_mem)
  have h1 : (ρ 1).val = 1 := by rw [one_eq hr.2.1, Units.val_one]
  have hε : 0 < ‖(p : Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 p_ne) k
  have hev : ∀ᶠ g in 𝓝 (1 : Γ p), g ∈ H → ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ‖(p : Qp p)‖ ^ k := by
    have : ∀ i j, ∀ᶠ g in 𝓝 (1 : Γ p), ‖((ρ g).val - 1) i j‖ ≤ ‖(p : Qp p)‖ ^ k := fun i j => by
      have hij : ContinuousAt (fun g => (ρ g).val i j) 1 := (continuous_id.matrix_elem i j).continuousAt.comp hc
      have t := Metric.tendsto_nhds.1 hij _ hε
      refine t.mono fun g hg => ?_
      rw [dist_eq_norm] at hg
      rw [Matrix.sub_apply]
      simp only [h1] at hg
      exact hg.le
    exact (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => this i j).mono fun g hg _ => hg
  obtain ⟨F, _, hF⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hev
  exact ⟨_, F.fixingSubgroup_isOpen, hF⟩

theorem isContinuousRep_integralRep (hr : IsRepL H ρ) (hI : HasIntegralEntriesOn E H ρ) : Rp H fun h => (glOf E H ρ hI hr.2.1 h).val where
  op := hr.1
  one := by
    rw [glOf_val hI hr.2.1 H.one_mem]
    rw [integralLiftMatrix_congr _ one_int (by rw [one_eq hr.2.1, Units.val_one])]
    exact integralLiftMatrix_one _
  mul a ha b hb := by
    rw [glOf_val hI hr.2.1 (H.mul_mem ha hb), glOf_val hI hr.2.1 ha, glOf_val hI hr.2.1 hb]
    exact (integralLiftMatrix_mul _ _ _ (by rw [hr.2.1 a ha b hb, Units.val_mul])).symm
  cts k := by
    obtain ⟨U, hU, h⟩ := exists_open_subgroup_norm_sub_one_le₂ hr k
    refine ⟨U, hU, fun g hg gH i j => prime_pow_dvd_of_norm_le ?_⟩
    rw [glOf_val hI hr.2.1 gH, coe_sub_one]
    exact h g hg gH i j
end gl

end
end LocalRepContinuity
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace BlockProductCrystalline
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_blk {n₀ mC : ℕ} (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) {M : Type} [CommMonoid M] (g : Fin n₀ → M) (i : ℕ) :
    (∏ l : Fin (n₀ * mC), if l.val < i then g (S.blk l) else 1) = ∏ a, g a ^ S.cnt i a := by
  rw [← Finset.prod_filter, ← Finset.prod_fiberwise (Finset.univ.filter fun l : Fin (n₀ * mC) => l.val < i) S.blk]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g a) (fun l hl => by rw [(Finset.mem_filter.1 hl).2]), Finset.prod_const,
    SemistableCompatibility.WeightChangeStepData.cnt, Finset.filter_filter]

theorem initialSum_block_eq_sum_count_mul {n₀ mC : ℕ} (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (e : Fin n₀ → ℤ) (i : ℕ) :
    partialWeightSum (fun l => e (S.blk l)) i = ∑ a, (S.cnt i a : ℤ) * e a := by
  unfold partialWeightSum
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise (Finset.univ.filter fun l : Fin (n₀ * mC) => l.val < i) S.blk]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => e a) (fun l hl => by rw [(Finset.mem_filter.1 hl).2]), Finset.sum_const,
    SemistableCompatibility.WeightChangeStepData.cnt, Finset.filter_filter, nsmul_eq_mul]

theorem crys_one (hL : CrystallineCharacterLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p}
    {e : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η A e) : Classicality.IsCrystallineCharacter H f (1 : Γ p → (OE E)ˣ) 1 0 := by
  simpa using hL.zpow E H f η A e 0 h

theorem crys_prod (hL : CrystallineCharacterLaws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {ι : Type} (s : Finset ι)
    (η : ι → Γ p → (OE E)ˣ) (A : ι → Qp p) (e : ι → Γ p → ℤ) (c : ι → ℕ)
    (h1 : Classicality.IsCrystallineCharacter H f (1 : Γ p → (OE E)ˣ) 1 0) (h : ∀ a ∈ s, Classicality.IsCrystallineCharacter H f (η a) (A a) (e a)) :
    Classicality.IsCrystallineCharacter H f (∏ a ∈ s, η a ^ c a) (∏ a ∈ s, A a ^ c a) (∑ a ∈ s, (c a : ℤ) • e a) := by
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h2 := hL.zpow E H f (η a) (A a) (e a) (c a) (h a (Finset.mem_insert_self a s))
    rw [zpow_natCast, zpow_natCast] at h2
    exact hL.mul E H f _ _ _ _ _ _ h2 (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem dvd_prod {R : Type} [CommRing R] {ι : Type} (q : R) (s : Finset ι) (x : ι → R) (c : ι → ℕ)
    (h : ∀ a ∈ s, q ∣ x a - 1) : q ∣ (∏ a ∈ s, x a ^ c a) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : q ∣ x a ^ c a - 1 := by
      have := sub_dvd_pow_sub_pow (x a) 1 (c a)
      rw [one_pow] at this
      exact (h a (Finset.mem_insert_self a s)).trans this
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have e : x a ^ c a * ∏ b ∈ s, x b ^ c b - 1 = x a ^ c a * (∏ b ∈ s, x b ^ c b - 1) + (x a ^ c a - 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

end
end BlockProductCrystalline
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace NormalizedEigenvalueNormBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_zpow_eq {ι : Type*} (s : Finset ι) (r : ℝ) (hr : r ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, r ^ e i = r ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hr]

theorem norm_eq_one {y : Qp p} (h : ‖y - 1‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y - 1‖ ≠ ‖(1 : Qp p)‖ := by rw [norm_one]; exact h.ne
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [sub_add_cancel, norm_one] at e
  rw [e]; exact max_eq_right h.le

theorem sum_val_lt {m i : ℕ} (hi : i ≤ m) :
    (∑ l : Fin m, if l.val < i then (l.val : ℤ) else 0) = ((i * (i - 1) / 2 : ℕ) : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < i then (l : ℤ) else 0) m, ← Finset.sum_filter]
  have e : (Finset.range m).filter (fun l => l < i) = Finset.range i := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e, ← Finset.sum_range_id, Nat.cast_sum]

theorem sw_rev_add_val {m : ℕ} (ν : Fin m → ℤ) {i : ℕ} (hi : i ≤ m) :
    partialWeightSum (fun l : Fin m => ν l.rev + l.val) i = partialWeightSum (fun l : Fin m => ν l.rev) i + ((i * (i - 1) / 2 : ℕ) : ℤ) := by
  unfold partialWeightSum
  rw [← sum_val_lt hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem monotone_rev_add_index_of_antitone {m : ℕ} {ν : Fin m → ℤ} (h : Antitone ν) : Monotone (fun l : Fin m => ν l.rev + l.val) := by
  intro a b hab
  have h1 := h (Fin.rev_le_rev.2 hab)
  have h2 : (a.val : ℤ) ≤ b.val := by exact_mod_cast hab
  simp only
  linarith

theorem norm_x_le {B q ϖ : Qp p} {T : Finset (Γ p)} {π : Γ p → Qp p} {e s : Γ p → ℤ} {k : ℕ}
    (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (hπ : ∀ δ ∈ T, ‖π δ‖ = ‖ϖ‖) (hq : ‖q‖ = ‖ϖ‖ ^ T.card)
    (hB : ‖B‖ = ‖ϖ‖ ^ (∑ δ ∈ T, e δ)) (hle : ∑ δ ∈ T, (s δ + k) ≤ ∑ δ ∈ T, e δ) :
    ‖B / (q ^ k * ∏ δ ∈ T, π δ ^ s δ)‖ ≤ 1 := by
  have hr : ‖ϖ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [norm_div, norm_mul, norm_pow, norm_prod, hq, hB,
    Finset.prod_congr rfl fun δ hδ => by rw [norm_zpow, hπ δ hδ], prod_zpow_eq _ _ hr, ← pow_mul,
    ← zpow_natCast, ← zpow_add₀ hr, ← zpow_sub₀ hr]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
  refine zpow_le_one₀ (norm_pos_iff.2 h0) h1.le ?_
  push_cast
  linarith

end
end NormalizedEigenvalueNormBound
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
namespace HodgeWeightNormBound
open MonotoneWeightCombinatorics
variable {p : ℕ} [Fact p.Prime] {n₀ mC : ℕ} {S : SemistableCompatibility.WeightChangeStepData p n₀ mC} {C : Fin n₀ → LRep p mC} {Hv : Subgroup (Γ p)} {c : ℕ}

theorem wt0 (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (δ : Γ p) : S.wt 0 δ = S.w δ := by funext l; simp [SemistableCompatibility.WeightChangeStepData.wt]

theorem hwB (hW : StepWeightFacts S) {k : ℕ} (hk : k ≤ 1) {δ : Γ p} (hδ : S.IsB δ) {ν : Fin (n₀ * mC) → ℤ} (hν : Antitone ν)
    (h : Finset.univ.val.map (fun l : Fin (n₀ * mC) => ν l.rev + (l.val : ℤ)) = Finset.univ.val.map (S.wt k δ)) :
    (fun l : Fin (n₀ * mC) => ν l.rev + (l.val : ℤ)) = S.wt k δ :=
  eq_of_mono (monotone_rev_add_of_antitone hν) (hW.mono k hk δ hδ).monotone h

theorem dirL (hS : S.Ok Hv C c) (hW : StepWeightFacts S) {δ : Γ p} {ν ν' dl : Fin (n₀ * mC) → ℤ} (hν : Antitone ν) (hν' : Antitone ν')
    (h : Finset.univ.val.map (fun l : Fin (n₀ * mC) => ν l.rev + (l.val : ℤ)) = Finset.univ.val.map (S.wt 0 δ))
    (h' : Finset.univ.val.map (fun l : Fin (n₀ * mC) => ν' l.rev + (l.val : ℤ)) = Finset.univ.val.map (S.wt 1 δ))
    (he : ∀ b, ν' b = ν b + dl b) (hoff : ¬ S.IsB δ → dl = 0) (b : Fin (n₀ * mC)) : dl b.rev = S.dθ (S.blk b) δ := by
  by_cases hδ : S.IsB δ
  · have e0 := congrFun (hwB hW (by omega) hδ hν h) b
    have e1 := congrFun (hwB hW le_rfl hδ hν' h') b
    have := he b.rev
    simp only [SemistableCompatibility.WeightChangeStepData.wt] at e0 e1
    push_cast at e0 e1
    omega
  · rw [hoff hδ, (hS.th _).2 δ hδ]; rfl

theorem ineq (hS : S.Ok Hv C c) (hW : StepWeightFacts S) {δ : Γ p} {r : ℕ} {ν lam w : Fin (n₀ * mC) → ℤ} (n : Fin r → ℕ)
    (dr : Fin r → Fin (n₀ * mC) → ℤ) (hν : Antitone ν)
    (h : Finset.univ.val.map (fun l : Fin (n₀ * mC) => ν l.rev + (l.val : ℤ)) = Finset.univ.val.map (S.wt 0 δ))
    (hl : ∀ b, lam b = ν b + ∑ l, (n l : ℤ) * dr l b) (hoff : ¬ S.IsB δ → ∀ l, dr l = 0)
    (hd : PhiModuleTheory.O.DomLe w lam) (hb : PhiModuleTheory.O.InBox w lam) :
    (∀ i, 1 ≤ i → i ≤ n₀ * mC → (S.kB i δ : ℤ) ≤ S.g + partialWeightSum (fun l : Fin (n₀ * mC) => w l.rev + (l.val : ℤ)) i -
      (S.ew i δ + ∑ l, (n l : ℤ) * partialWeightSum (fun b => dr l b.rev) i)) ∧
    (¬ S.IsB δ → ∀ b : Fin (n₀ * mC), S.lo δ ≤ w b.rev + (b.val : ℤ) ∧ w b.rev + (b.val : ℤ) ≤ S.hi δ) := by
  have hbox : ¬ S.IsB δ → ∀ b : Fin (n₀ * mC), S.lo δ ≤ w b.rev + (b.val : ℤ) ∧ w b.rev + (b.val : ℤ) ≤ S.hi δ := by
    intro hδ
    have e : lam = ν := funext fun b => by simp [hl b, hoff hδ]
    subst e
    rw [wt0] at h
    exact box hν hb h fun l => hS.box δ l hδ
  refine ⟨fun i h1 h2 => ?_, hbox⟩
  by_cases hδ : S.IsB δ
  · have e0 := hwB hW (by omega) hδ hν h
    rw [wt0] at e0
    have e1 := sw_rev_le_of_domLe hd i
    have e2 : partialWeightSum (fun l => lam l.rev) i = partialWeightSum (fun l => ν l.rev) i + ∑ l, (n l : ℤ) * partialWeightSum (fun b => dr l b.rev) i := by
      rw [← initialSum_sum, ← initialSum_add]; exact congrArg (partialWeightSum · i) (funext fun b => hl _)
    rw [hW.kB i δ h1 h2 hδ, ← e0, initialSum_add (fun l => w l.rev), initialSum_add (fun l => ν l.rev)]
    omega
  · have e1 := mul_le_initialSum (a := fun l : Fin (n₀ * mC) => w l.rev + (l.val : ℤ)) (fun b => (hbox hδ b).1) h2
    have e2 := hS.pole i δ h1 h2 hδ
    have e3 : ∑ l, (n l : ℤ) * partialWeightSum (fun b => dr l b.rev) i = 0 := by simp [hoff hδ, partialWeightSum]
    rw [hW.kA i δ hδ, e3]
    push_cast
    omega

theorem prod_single {M : Type} [CommMonoid M] {r : ℕ} (x : Fin r → M) (l₀ : Fin r) :
    ∏ l, x l ^ (Pi.single l₀ 1 : Fin r → ℕ) l = x l₀ := by
  rw [Finset.prod_eq_single l₀ (fun b _ hb => by simp [hb]) (by simp)]; simp

theorem nrm_le {E : PadicCoeffField p} {ϖ sc : LocalLiftingRing.OE E} {a c d : ℕ} (h1 : sc ∣ (p : LocalLiftingRing.OE E) ^ a) (h2 : sc ∈ FramedDeformation.spanAlgebraMapPow ϖ c (LocalLiftingRing.OE E))
    (h3 : a ≤ d) : ‖(p : Qp p)‖ ^ d ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ c := by
  have h4 : ϖ ^ c ∣ (p : LocalLiftingRing.OE E) ^ d :=
    ((Ideal.mem_span_singleton.1 h2 : ϖ ^ c ∣ sc).trans h1).trans (pow_dvd_pow _ h3)
  obtain ⟨x, hx⟩ := h4
  have e : ((p : Qp p)) ^ d = ((ϖ : LocalLiftingRing.OE E) : Qp p) ^ c * (x : Qp p) := by exact_mod_cast congrArg (fun o : LocalLiftingRing.OE E => (o : Qp p)) hx
  have hx1 : ‖(x : Qp p)‖ ≤ 1 := LocalLiftingRing.nle x
  rw [← norm_pow, e, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) hx1

end HodgeWeightNormBound
end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
namespace PartialEigenvalueProduct
open HodgeWeightNormBound
variable {p : ℕ} [Fact p.Prime] {n₀ mC : ℕ} {S : SemistableCompatibility.WeightChangeStepData p n₀ mC} {C : Fin n₀ → LRep p mC} {H : Subgroup (Γ p)}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {f d d' r : ℕ} {θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ}
  {ρe : Fin 2 → Γ p → GL (Fin (n₀ * mC)) (PadicHodge.OE E)} {ηe : Fin 2 → ℕ → Γ p → (PadicHodge.OE E)ˣ} {T : Finset (Γ p)}
  {π : Γ p → Qp p} {l₀ : Fin r} {dr : Fin r → Γ p → Fin (n₀ * mC) → ℤ} {Θ : ℕ → Fin r → Γ p → (PadicHodge.OE E)ˣ}
  {wΘ : ℕ → Fin r → LocalLiftingRing.OE E}

theorem ent (hA : IntegralEndPointData S C H f d θ ρe ηe) (e : Fin 2) {h : Γ p} (hh : h ∈ H) (s t : Fin (n₀ * mC)) :
    (((ρe e h).val s t : PadicHodge.OE E) : Qp p) = (S.pt C e.val h).val s t := by
  rw [← hA.val e h hh]; rfl

theorem eta_val (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (k i : ℕ) (h : Γ p) : ((S.eta k i h : (Qp p)ˣ) : Qp p) =
    ((S.eta 0 i h : (Qp p)ˣ) : Qp p) * (∏ a, ((S.θ a h : (Qp p)ˣ) : Qp p) ^ S.cnt i a) ^ k := by
  simp only [SemistableCompatibility.WeightChangeStepData.eta, zero_mul, pow_zero, Finset.prod_const_one, mul_one, Units.val_mul, Units.coe_prod,
    Units.val_pow_eq_pow_val, ← Finset.prod_pow, ← pow_mul, mul_comm k]

theorem r1 (hA : IntegralEndPointData S C H f d θ ρe ηe) {h : Γ p} (hh : h ∈ H) (s t : Fin (n₀ * mC)) :
    (((ρe 1 h).val s t : PadicHodge.OE E) : Qp p) =
      (((θ (blockIndex₃ n₀ mC s) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((ρe 0 h).val s t : PadicHodge.OE E) : Qp p) := by
  rw [ent hA 1 hh, ent hA 0 hh, ((hA.th _).2 h hh).1]
  simpa using hA.ptk 1 h s t

theorem e1 (hA : IntegralEndPointData S C H f d θ ρe ηe) (hB : DirectionCharacterData S H f d' T π l₀ dr Θ wΘ) (i : ℕ) {h : Γ p} (hh : h ∈ H) :
    (((ηe 1 i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = (((ηe 0 i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
      ∏ l, (((Θ i l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ (Pi.single l₀ 1 : Fin r → ℕ) l := by
  rw [prod_single, (hA.et i).2 1 h hh, (hA.et i).2 0 h hh, hB.val i h hh]
  split_ifs
  · simpa using eta_val S 1 i h
  · simp

theorem curveCondition (hR : StepCongruentAtDepth S C H E d) (hE : Big H E) (hA : IntegralEndPointData S C H f d θ ρe ηe) (hB : DirectionCharacterData S H f d' T π l₀ dr Θ wΘ)
    (k : ℕ) (ρ : Γ p → GL (Fin (n₀ * mC)) (PadicHodge.OE E)) (η : ℕ → Γ p → (PadicHodge.OE E)ˣ)
    (h1 : ∀ h ∈ H, ∀ s t, (((ρ h).val s t : PadicHodge.OE E) : Qp p) =
      ((((θ (blockIndex₃ n₀ mC s) h ^ (k : ℤ) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p) * (((ρe 0 h).val s t : PadicHodge.OE E) : Qp p))
    (h2 : ∀ i, ∀ h ∈ H, (((η i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = (((ηe 0 i h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) *
      ∏ l, ((((Θ i l h ^ ((k : ℤ) * (((Pi.single l₀ 1 : Fin r → ℕ) l : ℕ) : ℤ)) : (PadicHodge.OE E)ˣ)) : PadicHodge.OE E) : Qp p)) :
    (∀ i, 1 ≤ i → i ≤ n₀ * mC → HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) (η i)) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) S.g
      fun σ => S.kB i (SemistableCompatibility.dOf σ)) ∧ ∀ δ, ¬ S.IsB δ → PhiModuleTheory.T.IsTauDeRham H (toL ρ) δ (S.lo δ) (S.hi δ) := by
  refine hR.curveCondition k ρ η hE (fun h hh => Units.ext (Matrix.ext fun s t => ?_)) fun i hi h hh => ?_
  · refine (h1 h hh s t).trans ?_
    rw [hA.ptk k h s t, ent hA 0 hh, ← ((hA.th _).2 h hh).1]
    simp
  · rw [h2 i h hh, Finset.prod_eq_single l₀ (fun b _ hb => by simp [hb]) (by simp), eta_val S k i h, (hA.et i).2 0 h hh,
      if_pos hi]
    have := hB.val i h hh
    rw [if_pos hi] at this
    rw [← this]
    simp

theorem ord1 (hB : DirectionCharacterData S H f d' T π l₀ dr Θ wΘ) (hπ : ∀ δ ∈ T, π δ ≠ 0) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n₀ * mC)
    (q u : Qp p) (ν : Γ p → Fin (n₀ * mC) → ℤ)
    (h0 : q * u * ∏ δ ∈ T, π δ ^ partialWeightSum (ν δ) i = ∏ l : Fin (n₀ * mC), if l.val < i then S.twistedFrobeniusEigenvalue 0 l ^ f else 1) :
    q * (u * ((wΘ i l₀ : LocalLiftingRing.OE E) : Qp p)) * ∏ δ ∈ T, π δ ^ partialWeightSum (fun b => ν δ b + dr l₀ δ b) i =
      ∏ l : Fin (n₀ * mC), if l.val < i then S.twistedFrobeniusEigenvalue 1 l ^ f else 1 := by
  have e : ∏ δ ∈ T, π δ ^ partialWeightSum (fun b => ν δ b + dr l₀ δ b) i =
      (∏ δ ∈ T, π δ ^ partialWeightSum (ν δ) i) * ∏ δ ∈ T, π δ ^ partialWeightSum (dr l₀ δ) i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun δ hδ => by rw [MonotoneWeightCombinatorics.initialSum_add, zpow_add₀ (hπ δ hδ)]
  have e2 : (∏ l : Fin (n₀ * mC), if l.val < i then S.twistedFrobeniusEigenvalue 1 l ^ f else 1) =
      (∏ l : Fin (n₀ * mC), if l.val < i then S.twistedFrobeniusEigenvalue 0 l ^ f else 1) *
        ∏ l : Fin (n₀ * mC), if l.val < i then S.bθ (S.blk l) ^ f else 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by split_ifs <;> simp [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue, mul_pow]
  rw [e, e2, ← h0, ← hB.frb i h1 h2]
  ring

theorem prod_initial_eigenvalue_pow (S : SemistableCompatibility.WeightChangeStepData p n₀ mC) (f i : ℕ) : (∏ l : Fin (n₀ * mC), if l.val < i then S.twistedFrobeniusEigenvalue 0 l ^ f else 1) =
    (∏ l : Fin (n₀ * mC), if l.val < i then S.β l else 1) ^ f := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun l _ => by split_ifs <;> simp [SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue]

theorem pi_ne {H : Subgroup (Γ p)} {f : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p} (h : Classicality.EmbeddingRepresentatives H f T π) :
    ∀ δ ∈ T, π δ ≠ 0 := fun δ hδ h0 => by
  have := h.abs δ hδ
  have hc : T.card ≠ 0 := Finset.card_ne_zero.2 ⟨δ, hδ⟩
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [h0, norm_zero, zero_pow hc] at this
  exact pow_ne_zero f (norm_ne_zero_iff.2 hp) this.symm

end PartialEigenvalueProduct
end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def StepRingU : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ mC : ℕ) (D : FramedDeformation.GlobalLiftingData p E (n₀ * mC)) (Em Tp : Type)
  (Pd : ChangeOfWeight.PlacesOverPData p (n₀ * mC) D.R₀.R Em Tp) (a : ℕ) (β : Pd.V → GL (Fin (n₀ * mC)) (LocalLiftingRing.OE E)), Pd.Ok E → ∃ M : ℕ, 0 < M ∧
  ∀ (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) (r : ℕ) (ϖ sc : LocalLiftingRing.OE E) (c d : ℕ)
  (S : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC) (C : Pd.V → Fin n₀ → LRep p mC) (u₀ : Tp → LocalLiftingRing.OE E)
  (ν₀ : Em → Fin (n₀ * mC) → ℤ) (dir : Fin r → Em → Fin (n₀ * mC) → ℤ) (l₀ : Fin r)
  (Φ : (Fin r → ℕ) → (Em → Fin (n₀ * mC) → ℤ) → Prop) (y₀ y₁ yS : FramedDeformation.OPt D.R₀),
  D.Ok → ¬ D.pol → FramedDeformation.Unif ϖ → Pd.k = D.L → (∀ v, Pd.P v = (eV v).1.1.1) →
  (∀ v, ∀ h ∈ loc D.L (Pd.P v), Pd.ρ v h =
    if (eV v).2 then (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₁₁ else (D.ρ (Sum.inl (eV v).1.1) h).toBlocks₂₂) →
  (∀ v v' (i i' : Fin (n₀ * mC + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (n₀ * mC + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  sc ∣ (p : LocalLiftingRing.OE E) ^ a → sc ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (LocalLiftingRing.OE E) → 1 ≤ c → a + 2 ≤ d →
  IsStepFamilyAtPlaces Pd E d S C → HasHodgeTateWeightsOfStep Pd S 0 ν₀ → HasHodgeTateWeightsOfStep Pd S 1 (ChangeOfWeight.wtN ν₀ dir (Pi.single l₀ 1)) →
  (∀ l v δ, ¬ (S v).IsB δ → dir l (Pd.em v δ) = 0) → (∀ l, l ≠ l₀ → ∀ v δ b, (M : ℤ) ∣ dir l (Pd.em v δ) b) →
  Pd.Ord ν₀ (fun v b => (S v).twistedFrobeniusEigenvalue 0 b ^ Pd.f v) (fun _ => 1) (fun t => ((u₀ t : LocalLiftingRing.OE E) : Qp p)) →
  (∀ n w, Φ n w → ∀ e, PhiModuleTheory.O.DomLe (w e) (ChangeOfWeight.wtN ν₀ dir n e) ∧ PhiModuleTheory.O.InBox (w e) (ChangeOfWeight.wtN ν₀ dir n e)) →
  (∀ (e : Fin 2) v, ∀ γ ∈ Pd.H v, ((Pd.ρ v (res (Pd.j v) γ)).map (if e = 0 then y₀ else y₁)).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) *
    (β v).val.map (fun o : LocalLiftingRing.OE E => (o : Qp p)) = (β v).val.map (fun o : LocalLiftingRing.OE E => (o : Qp p)) * ((S v).pt (C v) e.val γ).val) →
  (∀ w : FramedDeformation.FramedPlace D.F D.T, (∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) → ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w,
    (D.ρ w h).map y₀ = (D.ρ w h).map y₁) →
  (∀ P : D.T, (p : Zb) ∉ P.1 → FramedDeformation.OneMod (loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (LocalLiftingRing.OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (loc D.F P.1) fun h => (D.ρ (Sum.inl P) h).map y₀) →
  (∀ x, yS x - y₀ x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (LocalLiftingRing.OE E)) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ h ∈ loc D.L P.1.1, ∀ s t, yS ((D.ρ (Sum.inl P.1) h - 1) s t) = 0) →
  (∃ (Rp : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρp : D.PlacesAboveResidueChar₂ → G → FramedDeformation.BlockMatrix₃ (n₀ * mC) Rp.R) (f : Rp.R →ₐ[LocalLiftingRing.OE E] D.R₀.R), D.AtL Rp ρp f) →
  StepRingConclusion D Pd ϖ sc c u₀ ν₀ dir (Pi.single l₀ 1) Φ
    (fun v b => (S v).twistedFrobeniusEigenvalue 1 b ^ Pd.f v) y₀ y₁ yS

namespace RefinedLimitFrame
variable {p} {E : PadicCoeffField p} {m : ℕ} {R₀ : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Em Tp : Type}
def frm (Pd : ChangeOfWeight.PlacesOverPData p m R₀.R Em Tp) (β : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) : ChangeOfWeight.PlacesOverPData p m R₀.R Em Tp :=
  { Pd with ρ := fun v h => ((β v)⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) R₀.R) * Pd.ρ v h *
      (β v).val.map (algebraMap (LocalLiftingRing.OE E) R₀.R) }

def glQ (β : GL (Fin m) (LocalLiftingRing.OE E)) : GL (Fin m) (Qp p) := Matrix.GeneralLinearGroup.map (LocalLiftingRing.OE E).subtype β

theorem map_frm (Pd : ChangeOfWeight.PlacesOverPData p m R₀.R Em Tp) (β : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) (y : R₀.R →+* Qp p)
    (hy : ∀ o, y (algebraMap (LocalLiftingRing.OE E) R₀.R o) = o) (v : Pd.V) (h : G) :
    ((frm Pd β).ρ v h).map y = ((glQ (β v))⁻¹).val * (Pd.ρ v h).map y * (glQ (β v)).val := by
  have e : ∀ X : Matrix (Fin m) (Fin m) (LocalLiftingRing.OE E), (X.map (algebraMap (LocalLiftingRing.OE E) R₀.R)).map y = X.map (LocalLiftingRing.OE E).subtype :=
    fun X => Matrix.ext fun s t => hy _
  show (_ * _ * _ : Matrix _ _ R₀.R).map y = _
  rw [Matrix.map_mul, Matrix.map_mul, e, e, glQ, ← map_inv]
  rfl

theorem isLimitOfRefinedPoints_frm (Pd : ChangeOfWeight.PlacesOverPData p m R₀.R Em Tp) (β : Pd.V → GL (Fin m) (LocalLiftingRing.OE E)) {Φ : (Em → Fin m → ℤ) → Prop}
    {lam : Em → Fin m → ℤ} (y : PolarisedDeformation.Pt R₀) {u : Tp → Qp p} (h : Pd.IsLimitOfRefinedPoints Φ lam (y : R₀.R →+* Qp p) u) :
    (frm Pd β).IsLimitOfRefinedPoints Φ lam (y : R₀.R →+* Qp p) u := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w, hw, fun v => ?_⟩
  obtain ⟨E', fd, ρ₁, b, h1, h2⟩ := h v
  refine ⟨E', fd, ρ₁, (glQ (β v))⁻¹ * b, fun γ hγ => ?_, h2⟩
  have := map_frm Pd β (y : R₀.R →+* Qp p) (fun o => y.commutes o) v (res (Pd.j v) γ)
  refine (congrArg (· * ((glQ (β v))⁻¹ * b).val) this).trans ?_
  have h3 := h1 γ hγ
  simp only at h3
  rw [Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (glQ (β v)).val, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc]
  exact congrArg _ h3
end RefinedLimitFrame
open RefinedLimitFrame

theorem stepRingU_of (h : StepRing p) : StepRingU p := by
  intro E _ n₀ mC D Em Tp Pd a β hOk
  obtain ⟨M, hM, h⟩ := h E n₀ mC D Em Tp (frm Pd β) a ⟨hOk.ind, hOk.fd, hOk.big, hOk.emb, hOk.mem, hOk.same⟩
  refine ⟨M, hM, ?_⟩
  intro eV r ϖ sc c d S C u₀ ν₀ dir l₀ Φ y₀ y₁ yS hD polarization_condition hU hk hPv hρ t1 t2 t3 s1 s2 s3 s4 hS hW0 hW1 hoff hdv hOrd
    hΦ hy o1 o2 o3 o4 hAt
  obtain ⟨Rt, ιR, σR, bR, J₁, dg, d₀, XP, nY, tY, cY, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
      c16, c17, c18⟩ := h eV β r ϖ sc c d S C u₀ ν₀ dir l₀ Φ y₀ y₁ yS hD polarization_condition hU hk hPv
    (fun (v : Pd.V) g hg => congrArg (fun X => ((β v)⁻¹ : GL (Fin (n₀ * mC)) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R) * X *
      (β v).val.map (algebraMap (LocalLiftingRing.OE E) D.R₀.R)) (hρ v g hg)) t1 t2 t3 s1 s2 s3 s4 hS hW0 hW1 hoff hdv hOrd hΦ
    (fun e (v : Pd.V) γ hγ => by
      have key : ∀ (y : FramedDeformation.OPt D.R₀) (X : Matrix (Fin (n₀ * mC)) (Fin (n₀ * mC)) (Qp p)),
          ((Pd.ρ v (res (Pd.j v) γ)).map y).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) *
            (β v).val.map (fun o : LocalLiftingRing.OE E => (o : Qp p)) = (β v).val.map (fun o : LocalLiftingRing.OE E => (o : Qp p)) * X →
          (((frm Pd β).ρ v (res (Pd.j v) γ)).map y).map (fun o : LocalLiftingRing.OE E => (o : Qp p)) = X := fun y X hX => by
        have h1 := map_frm Pd β ((LocalLiftingRing.OE E).subtype.comp (y : D.R₀.R →+* LocalLiftingRing.OE E))
          (fun o => congrArg Subtype.val (y.commutes o)) v (res (Pd.j v) γ)
        refine Eq.trans h1 ?_
        rw [Matrix.mul_assoc]
        exact (congrArg (((glQ (β v))⁻¹).val * ·) hX).trans (Units.inv_mul_cancel_left (glQ (β v)) _)
      have h2 := hy e v γ hγ
      by_cases he : e = 0
      · rw [if_pos he] at h2 ⊢; exact key y₀ _ h2
      · rw [if_neg he] at h2 ⊢; exact key y₁ _ h2)
    o1 o2 o3 o4 hAt
  exact ⟨Rt, ιR, σR, bR, J₁, dg, d₀, XP, nY, tY, cY, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    c16, fun n y x b hl => c17 n y x b (isLimitOfRefinedPoints_frm Pd β y hl), c18⟩

end
end PeriodModule
end
