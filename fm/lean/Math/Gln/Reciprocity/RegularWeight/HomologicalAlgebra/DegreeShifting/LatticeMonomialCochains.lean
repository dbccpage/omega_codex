import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlternatingMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.LatticeMonomialCochains
open Equiv WeightedShifting.AlternatingMapExtension
variable {Γ Λ M : Type} [Group Γ] [CommRing Λ] [AddCommGroup M] [Module Λ M] {R b : ℕ}

def cf (H : Subgroup Γ) (y : Γ → Fin R → Λ) (f : (Fin b → Fin R) → M) (γ : Fin b → H) : M :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • f e

theorem alternating_sum_monomialCochain (H : Subgroup Γ) (y : Γ → Fin R → Λ) (f : (Fin b → Fin R) → M) (g : Fin b → H) :
    ∑ σ : Perm (Fin b), (Perm.sign σ : ℤ) • cf H y f (fun i => g (σ i)) = alternatingOfStrictMonoValues f (fun i => y (g i).1) := by
  rw [alternatingOfStrictMonoValues_apply]
  unfold cf mono
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, smul_assoc]
  rfl

def muF (f : (Fin b → Fin R) → M) : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) M :=
  ∑ E ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e),
    (LinearMap.toSpanSingleton Λ M (f E)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (E j))

theorem isCocycle_monomialCochain (H : Subgroup Γ) (y : Γ → Fin R → Λ) (hy : ∀ a ∈ H, ∀ c ∈ H, y (a * c) = y a + y c)
    (f : (Fin b → Fin R) → M) : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H M) b (cf H y f) := by
  have hx : ∀ g h : H, y (g * h).1 = y g.1 + Representation.trivial Λ H (Fin R → Λ) g (y h.1) := by
    intro g h
    rw [Subgroup.coe_mul, hy _ g.2 _ h.2]; rfl
  have := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.trivial Λ H M) (Representation.trivial Λ H (Fin R → Λ)) (fun g => y g.1) hx
    (muF f) (fun g v => by simp)
  convert this using 1
  funext γ
  simp [cf, muF, mono]

theorem lat_lin (H : Subgroup Γ) (y : Γ → Fin R → Λ) (hy : ∀ a ∈ H, ∀ c ∈ H, y (a * c) = y a + y c) {r : ℕ}
    (e : Multiplicative (Fin r → ℤ) ≃* H) (B : Module.Basis (Fin r) Λ (Fin R → Λ))
    (hB : ∀ i, B i = y (e (Multiplicative.ofAdd (Pi.single i 1)))) (a : Fin r → ℤ) :
    y (e (Multiplicative.ofAdd a)).1 = Fintype.linearCombination ℤ (fun i => B i) a := by
  have y1 : y 1 = 0 := by simpa using hy 1 H.one_mem 1 H.one_mem
  let Lh : (Fin r → ℤ) →+ (Fin R → Λ) :=
    { toFun := fun a => y (e (Multiplicative.ofAdd a)).1
      map_zero' := by simp [y1]
      map_add' := fun a c => by
        rw [ofAdd_add, map_mul, Subgroup.coe_mul, hy _ (e _).2 _ (e _).2] }
  have : Lh a = ∑ i, a i • Lh (Pi.single i 1) := by
    conv_lhs => rw [ArithmeticGroupCohomology.InitialProductCocycle.int_vec a]
    rw [map_sum]; simp only [map_zsmul]
  show Lh a = _
  rw [this, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB]; rfl

def alternatingRestrictScalarsInt {V : Type} [AddCommGroup V] [Module Λ V] (Ψ : V [⋀^Fin b]→ₗ[Λ] M) : V [⋀^Fin b]→ₗ[ℤ] M :=
  { toMultilinearMap := Ψ.toMultilinearMap.restrictScalars ℤ
    map_eq_zero_of_eq' := fun v i j h hij => Ψ.map_eq_zero_of_eq v h hij }

theorem lattMon : MonomialBasisStatements.LatticeMonomialBasis := by
  intro Γ Λ _ _ R H y hy hL M _ _ b
  obtain ⟨r, e, B, hB⟩ := hL
  have hl := lat_lin H y hy e B hB
  refine ⟨fun f hcob E hE => ?_, fun z hz => ?_⟩
  · have hc := isCocycle_monomialCochain H y hy f
    have hc' := (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) e.toMonoidHom b _).1 hc
    have hb' := (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) e.toMonoidHom b _).2 hcob
    obtain ⟨-, hiff⟩ := ArithmeticGroupCohomology.zrAlt Λ M r b _ hc'
    have hz := hiff.1 hb'
    have key : ∀ v : Fin b → Fin r → ℤ, alternatingOfStrictMonoValues f (fun i => y (e (Multiplicative.ofAdd (v i))).1) = 0 := fun v =>
      (alternating_sum_monomialCochain H y f (fun i => e (Multiplicative.ofAdd (v i)))).symm.trans (hz v)
    have hA : alternatingOfStrictMonoValues f = 0 := B.ext_alternating fun w _ => by
      have := key (fun j => Pi.single (w j) 1)
      simp only [← hB] at this
      rw [this]; rfl
    rw [← alternatingOfStrictMonoValues_single (Λ := Λ) f E hE, hA]; rfl
  · have hc' := (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) e.toMonoidHom b z).1 hz
    obtain ⟨⟨ψ, hψ⟩, -⟩ := ArithmeticGroupCohomology.zrAlt Λ M r b _ hc'
    let f : (Fin b → Fin R) → M := fun E => extA B ψ (fun i => Pi.single (E i) 1)
    refine ⟨f, ?_⟩
    have hAf : alternatingOfStrictMonoValues f = extA B ψ := alternatingOfStrictMonoValues_eq_self (extA B ψ)
    have hψΨ : ψ = (alternatingRestrictScalarsInt (extA B ψ)).compLinearMap (Fintype.linearCombination ℤ (fun i => B i)) :=
      (Pi.basisFun ℤ (Fin r)).ext_alternating fun w _ => by
        simp only [Pi.basisFun_apply, AlternatingMap.compLinearMap_apply]
        rw [show (fun i => Fintype.linearCombination ℤ (fun i => B i) (Pi.single (w i) 1)) = fun i => B (w i) from
          funext fun i => by rw [Fintype.linearCombination_apply_single, one_smul]]
        exact (extA_basis B ψ w).symm
    have h3 := isCocycle_monomialCochain H y hy f
    have hD : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H M) b (z - cf H y f) := by
      unfold ArithmeticGroupCohomology.IsCoc at hz h3 ⊢
      rw [map_sub, hz, h3, sub_zero]
    have hc2 := (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) e.toMonoidHom b _).1 hD
    obtain ⟨-, hiff⟩ := ArithmeticGroupCohomology.zrAlt Λ M r b _ hc2
    have hb := hiff.2 (fun v => by
      have h4 := alternating_sum_monomialCochain H y f (fun i => e (Multiplicative.ofAdd (v i)))
      have h5 := hψ v
      simp only [MulEquiv.coe_toMonoidHom, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib] at h4 h5 ⊢
      have h6 : ψ v = extA B ψ (fun i => Fintype.linearCombination ℤ (fun i => B i) (v i)) :=
        (DFunLike.congr_fun hψΨ v).trans rfl
      rw [h4, ← h5, hAf, h6]
      simp only [hl]
      exact sub_self _)
    have := (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) e.symm.toMonoidHom b _).2 hb
    convert this using 1
    funext γ; simp [cf]

end WeightedShifting.LatticeMonomialCochains
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.CocycleExtensionByZero
variable {Γ Λ M : Type} [Group Γ] [CommRing Λ] [AddCommGroup M] [Module Λ M]

def cochainExtendByZero {A N : Subgroup Γ} (_h : A ≤ N) {n : ℕ} (u : (Fin n → A) → M) (γ : Fin n → N) : M :=
  if hγ : ∀ k, (γ k).1 ∈ A then u (fun k => ⟨(γ k).1, hγ k⟩) else 0

theorem cochainExtendByZero_inclusion {A N : Subgroup Γ} (h : A ≤ N) {n : ℕ} (u : (Fin n → A) → M) (g : Fin n → A) :
    cochainExtendByZero h u (fun k => Subgroup.inclusion h (g k)) = u g := by
  rw [cochainExtendByZero]
  exact (dif_pos (fun k => (g k).2)).trans rfl

theorem dd (H : Type) [Group H] {n : ℕ} (V : (Fin n → H) → M) :
    (inhomogeneousCochains.d (Rep.trivial Λ H M) (n + 1)).hom
      ((inhomogeneousCochains.d (Rep.trivial Λ H M) n).hom V) = 0 := by
  have := congrArg (fun φ => ModuleCat.Hom.hom φ V) (groupCohomology.inhomogeneousCochains.d_comp_d (A := Rep.trivial Λ H M) (n := n))
  simpa using this

theorem exists_cocycle_extension {R : ℕ} (y : Γ → Fin R → Λ) {A A' N : Subgroup Γ} (h1 : A ≤ A') (h2 : A' ≤ N)
    (hy : ∀ a ∈ A', ∀ c ∈ A', y (a * c) = y a + y c) (hMon : HasMonomialCohomologyBasis Λ A y) {n : ℕ} (W : (Fin n → A) → M)
    (hW : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ A M) n W) :
    ∃ K : (Fin n → N) → M, ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ A' M) n (fun g => K fun k => Subgroup.inclusion h2 (g k)) ∧
      (fun g => K fun k => Subgroup.inclusion (h1.trans h2) (g k)) = W := by
  obtain ⟨u, hu⟩ := (hMon M n).2 W hW
  cases n with
  | zero =>
    refine ⟨LatticeMonomialCochains.cf N y u, LatticeMonomialCochains.isCocycle_monomialCochain A' y hy u, ?_⟩
    funext g
    exact (sub_eq_zero.1 (congrFun hu g)).symm
  | succ m =>
    obtain ⟨v, hv⟩ := hu
    refine ⟨LatticeMonomialCochains.cf N y u + (inhomogeneousCochains.d (Rep.trivial Λ N M) m).hom (cochainExtendByZero (h1.trans h2) v), ?_, ?_⟩
    · have e1 : (fun g : Fin (m + 1) → A' => (LatticeMonomialCochains.cf N y u +
          (inhomogeneousCochains.d (Rep.trivial Λ N M) m).hom (cochainExtendByZero (h1.trans h2) v)) fun k => Subgroup.inclusion h2 (g k)) =
          LatticeMonomialCochains.cf A' y u + (inhomogeneousCochains.d (Rep.trivial Λ A' M) m).hom
            (fun g => cochainExtendByZero (h1.trans h2) v fun k => Subgroup.inclusion h2 (g k)) := by
        funext g
        simp only [Pi.add_apply]
        rw [ArithmeticGroupCohomology.InitialProductCocycle.d_pull]
        rfl
      unfold ArithmeticGroupCohomology.IsCoc
      rw [e1, map_add, LatticeMonomialCochains.isCocycle_monomialCochain A' y hy u, dd, add_zero]
    · funext g
      have hg := congrFun hv g
      have e2 : (inhomogeneousCochains.d (Rep.trivial Λ N M) m).hom (cochainExtendByZero (h1.trans h2) v)
          (fun k => Subgroup.inclusion (h1.trans h2) (g k)) = (inhomogeneousCochains.d (Rep.trivial Λ A M) m).hom v g := by
        rw [← ArithmeticGroupCohomology.InitialProductCocycle.d_pull, show (fun h : Fin m → A => cochainExtendByZero (h1.trans h2) v fun i => Subgroup.inclusion (h1.trans h2) (h i)) = v
          from funext fun g' => cochainExtendByZero_inclusion _ v g']
      simp only [Pi.add_apply]
      rw [e2, hg]
      show LatticeMonomialCochains.cf A y u g + (W g - LatticeMonomialCochains.cf A y u g) = W g
      abel

end WeightedShifting.CocycleExtensionByZero
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.LatticeExtensionStep
open WeightedShifting.CocycleExtensionByZero
variable {Γ Λ M : Type} [Group Γ] [CommRing Λ] [AddCommGroup M] [Module Λ M]

theorem step {R : ℕ} (y : Γ → Fin R → Λ) {A A' N : Subgroup Γ} (h1 : A ≤ A') (h2 : A' ≤ N)
    (hy : ∀ a ∈ A', ∀ c ∈ A', y (a * c) = y a + y c) (hMon : HasMonomialCohomologyBasis Λ A y) {n : ℕ}
    (D : (Fin (n + 1) → N) → M) (G : (Fin n → N) → M)
    (hG : (inhomogeneousCochains.d (Rep.trivial Λ A M) n).hom
      (fun g => G fun k => Subgroup.inclusion (h1.trans h2) (g k)) =
        fun g => D fun k => Subgroup.inclusion (h1.trans h2) (g k))
    (hA' : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ A' M) (n + 1) (fun g => D fun k => Subgroup.inclusion h2 (g k))) :
    ∃ G' : (Fin n → N) → M, (inhomogeneousCochains.d (Rep.trivial Λ A' M) n).hom
      (fun g => G' fun k => Subgroup.inclusion h2 (g k)) = (fun g => D fun k => Subgroup.inclusion h2 (g k)) ∧
      ∀ γ : Fin n → N, (∀ k, (γ k).1 ∈ A) → G' γ = G γ := by
  obtain ⟨hh, hhh⟩ := hA'
  have hW : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ A M) n
      (fun g => (cochainExtendByZero h2 hh - G) fun k => Subgroup.inclusion (h1.trans h2) (g k)) := by
    unfold ArithmeticGroupCohomology.IsCoc
    have e1 : (fun g : Fin n → A => (cochainExtendByZero h2 hh - G) fun k => Subgroup.inclusion (h1.trans h2) (g k)) =
        (fun g => hh fun k => Subgroup.inclusion h1 (g k)) -
          fun g => G fun k => Subgroup.inclusion (h1.trans h2) (g k) := by
      funext g
      simp only [Pi.sub_apply]
      rw [← cochainExtendByZero_inclusion h2 hh]
      rfl
    rw [e1, map_sub, hG]
    funext g
    rw [Pi.sub_apply, ArithmeticGroupCohomology.InitialProductCocycle.d_pull, hhh]
    exact sub_self _
  obtain ⟨K, hK1, hK2⟩ := exists_cocycle_extension y h1 h2 hy hMon _ hW
  refine ⟨cochainExtendByZero h2 hh - K, ?_, fun γ hγ => ?_⟩
  · have e2 : (fun g => (cochainExtendByZero h2 hh - K) fun k => Subgroup.inclusion h2 (g k)) =
        hh - fun g => K fun k => Subgroup.inclusion h2 (g k) := by
      funext g
      simp only [Pi.sub_apply]
      rw [cochainExtendByZero_inclusion]
    rw [e2, map_sub, hhh]
    unfold ArithmeticGroupCohomology.IsCoc at hK1
    rw [hK1, sub_zero]
  · have := congrFun hK2 (fun k => ⟨(γ k).1, hγ k⟩)
    have e3 : (fun k => Subgroup.inclusion (h1.trans h2) (⟨(γ k).1, hγ k⟩ : A)) = γ := rfl
    simp only [e3, Pi.sub_apply] at this ⊢
    rw [this, sub_sub_cancel]

end WeightedShifting.LatticeExtensionStep
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.MonomialBasisUnion
open WeightedShifting.CocycleExtensionByZero WeightedShifting.LatticeExtensionStep
variable {Γ Λ M : Type} [Group Γ] [CommRing Λ] [AddCommGroup M] [Module Λ M]

theorem glue {R : ℕ} (y : Γ → Fin R → Λ) (N : Subgroup Γ) (Nc : ℕ → Subgroup Γ)
    (hy : ∀ a ∈ N, ∀ c ∈ N, y (a * c) = y a + y c) (hm : Monotone Nc) (hle : ∀ i, Nc i ≤ N)
    (hcov : ∀ a ∈ N, ∃ i, a ∈ Nc i) (hMon : ∀ i, HasMonomialCohomologyBasis Λ (Nc i) y) {n : ℕ} (D : (Fin (n + 1) → N) → M)
    (hD : ∀ i, ArithmeticGroupCohomology.IsCob (Rep.trivial Λ (Nc i) M) (n + 1) (fun g => D fun k => Subgroup.inclusion (hle i) (g k))) :
    ArithmeticGroupCohomology.IsCob (Rep.trivial Λ N M) (n + 1) D := by
  let P : ℕ → ((Fin n → N) → M) → Prop := fun i G =>
    (inhomogeneousCochains.d (Rep.trivial Λ (Nc i) M) n).hom (fun g => G fun k => Subgroup.inclusion (hle i) (g k)) =
      fun g => D fun k => Subgroup.inclusion (hle i) (g k)
  have hstep : ∀ i G, P i G → ∃ G', P (i + 1) G' ∧ ∀ γ : Fin n → N, (∀ k, (γ k).1 ∈ Nc i) → G' γ = G γ :=
    fun i G hG => step y (hm i.le_succ) (hle (i + 1)) (fun a ha c hc => hy a (hle _ ha) c (hle _ hc)) (hMon i) D G hG
      (hD (i + 1))
  choose! T hT using hstep
  obtain ⟨G0, hG0⟩ := hD 0
  let F : ℕ → (Fin n → N) → M := fun i => Nat.rec (cochainExtendByZero (hle 0) G0) (fun j G => T j G) i
  have hF : ∀ i, P i (F i) := by
    intro i
    induction i with
    | zero =>
      show (inhomogeneousCochains.d (Rep.trivial Λ (Nc 0) M) n).hom
        (fun g => cochainExtendByZero (hle 0) G0 fun k => Subgroup.inclusion (hle 0) (g k)) = _
      rw [show (fun g => cochainExtendByZero (hle 0) G0 fun k => Subgroup.inclusion (hle 0) (g k)) = G0 from
        funext fun g => cochainExtendByZero_inclusion _ G0 g]
      exact hG0
    | succ j ih => exact (hT j (F j) ih).1
  have hFs : ∀ i γ, (∀ k, (γ k).1 ∈ Nc i) → F (i + 1) γ = F i γ := fun i γ hγ => (hT i (F i) (hF i)).2 γ hγ
  have hFle : ∀ i j, i ≤ j → ∀ γ, (∀ k, (γ k).1 ∈ Nc i) → F j γ = F i γ := by
    intro i j hij γ hγ
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => rw [hFs j γ (fun k => hm hij (hγ k)), ih]
  have hex : ∀ {m : ℕ} (γ : Fin m → N), ∃ i, ∀ k, (γ k).1 ∈ Nc i := by
    intro m γ
    choose ik hik using fun k => hcov (γ k).1 (γ k).2
    exact ⟨Finset.univ.sup ik, fun k => hm (Finset.le_sup (Finset.mem_univ k)) (hik k)⟩
  let G : (Fin n → N) → M := fun γ => F (Nat.find (hex γ)) γ
  have hGi : ∀ i γ, (∀ k, (γ k).1 ∈ Nc i) → G γ = F i γ := fun i γ hγ =>
    (hFle _ i (Nat.find_min' (hex γ) hγ) γ (Nat.find_spec (hex γ))).symm
  refine ⟨G, funext fun γ => ?_⟩
  obtain ⟨i, hi⟩ := hex γ
  change (inhomogeneousCochains.d (Rep.trivial Λ N M) n).hom G
      (fun k => Subgroup.inclusion (hle i) (⟨(γ k).1, hi k⟩ : Nc i)) =
    D (fun k => Subgroup.inclusion (hle i) (⟨(γ k).1, hi k⟩ : Nc i))
  rw [← ArithmeticGroupCohomology.InitialProductCocycle.d_pull]
  have e4 : (fun h : Fin n → Nc i => G fun k => Subgroup.inclusion (hle i) (h k)) =
      fun h => F i fun k => Subgroup.inclusion (hle i) (h k) :=
    funext fun h => hGi i _ (fun k => (h k).2)
  rw [e4, hF i]

theorem isCob_sub (H : Type) [Group H] (b : ℕ) (f g : (Fin b → H) → M) (hf : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ H M) b f)
    (hg : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ H M) b g) : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ H M) b (f - g) := by
  cases b with
  | zero =>
    have hf' : f = 0 := hf
    have hg' : g = 0 := hg
    show f - g = 0
    rw [hf', hg', sub_zero]
  | succ n =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    exact ⟨u - v, by rw [map_sub, hu, hv]⟩

theorem monomialCochain_sub {R b : ℕ} (A : Subgroup Γ) (y : Γ → Fin R → Λ) (f f' : (Fin b → Fin R) → M) :
    LatticeMonomialCochains.cf A y (f - f') = LatticeMonomialCochains.cf A y f - LatticeMonomialCochains.cf A y f' := by
  funext g
  simp [LatticeMonomialCochains.cf, smul_sub, Finset.sum_sub_distrib]

theorem monomialCochain_congr {R b : ℕ} (A : Subgroup Γ) (y : Γ → Fin R → Λ) (f f' : (Fin b → Fin R) → M)
    (h : ∀ E, StrictMono E → f E = f' E) : LatticeMonomialCochains.cf A y f = LatticeMonomialCochains.cf A y f' := by
  funext g
  unfold LatticeMonomialCochains.cf
  exact Finset.sum_congr rfl fun E hE => by rw [h E (Finset.mem_filter.1 hE).2]

theorem unionMon : MonomialBasisStatements.UnionMon := by
  intro Γ Λ _ _ R N y Nc hy hm hle hcov hMon M _ _ b
  refine ⟨fun f hcob E hE => ?_, fun z hz => ?_⟩
  · exact (hMon 0 M b).1 f ((ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) (Subgroup.inclusion (hle 0)) b _).2 hcob) E hE
  · obtain ⟨f, hf⟩ := (hMon 0 M b).2 _ ((ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) (Subgroup.inclusion (hle 0)) b z).1 hz)
    refine ⟨f, ?_⟩
    have hf0 : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ (Nc 0) M) b
        ((fun h => z fun k => Subgroup.inclusion (hle 0) (h k)) - LatticeMonomialCochains.cf (Nc 0) y f) := hf
    have hDi : ∀ i, ArithmeticGroupCohomology.IsCob (Rep.trivial Λ (Nc i) M) b
        (fun g => (z - LatticeMonomialCochains.cf N y f) fun k => Subgroup.inclusion (hle i) (g k)) := by
      intro i
      obtain ⟨fi, hfi⟩ := (hMon i M b).2 _ ((ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) (Subgroup.inclusion (hle i)) b z).1 hz)
      have hfi' : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ (Nc i) M) b
          ((fun h => z fun k => Subgroup.inclusion (hle i) (h k)) - LatticeMonomialCochains.cf (Nc i) y fi) := hfi
      have h0i : Nc 0 ≤ Nc i := hm (Nat.zero_le i)
      have r1 : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ (Nc 0) M) b
          ((fun h => z fun k => Subgroup.inclusion (hle 0) (h k)) - LatticeMonomialCochains.cf (Nc 0) y fi) :=
        (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) (Subgroup.inclusion h0i) b _).2 hfi'
      have r2 := isCob_sub _ b _ _ r1 hf0
      have key : ArithmeticGroupCohomology.IsCob (Rep.trivial Λ (Nc 0) M) b (LatticeMonomialCochains.cf (Nc 0) y (f - fi)) := by
        convert r2 using 1
        rw [monomialCochain_sub]
        abel
      have hagree : ∀ E, StrictMono E → fi E = f E := fun E hE =>
        (sub_eq_zero.1 ((hMon 0 M b).1 (f - fi) key E hE)).symm
      have e5 : (fun g => (z - LatticeMonomialCochains.cf N y f) fun k => Subgroup.inclusion (hle i) (g k)) =
          (fun h => z fun k => Subgroup.inclusion (hle i) (h k)) - LatticeMonomialCochains.cf (Nc i) y fi := by
        rw [monomialCochain_congr (Nc i) y fi f hagree]
        rfl
      rw [e5]
      exact hfi'
    show ArithmeticGroupCohomology.IsCob (Rep.trivial Λ N M) b (z - LatticeMonomialCochains.cf N y f)
    cases b with
    | zero =>
      show z - LatticeMonomialCochains.cf N y f = 0
      funext γ
      have h0 : (fun g : Fin 0 → Nc 0 => (z - LatticeMonomialCochains.cf N y f) fun k => Subgroup.inclusion (hle 0) (g k)) = 0 := hDi 0
      have := congrFun h0 (fun k => k.elim0)
      rw [show γ = fun k => Subgroup.inclusion (hle 0) (k.elim0 : Nc 0) from funext fun k => k.elim0]
      exact this
    | succ n => exact glue y N Nc hy hm hle hcov hMon _ hDi

end WeightedShifting.MonomialBasisUnion
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.BasisOfSpanningFamily
variable {Γ Λ : Type} [Group Γ] [CommRing Λ] {R : ℕ}

theorem basis_of_span {n r : ℕ} (v : Fin n → Fin R → Λ) (B₀ : Module.Basis (Fin r) Λ (Fin R → Λ)) (hnr : n = r)
    (hsp : ∀ i, B₀ i ∈ Submodule.span Λ (Set.range v)) :
    ∃ B : Module.Basis (Fin n) Λ (Fin R → Λ), ∀ j, B j = v j := by
  subst hnr
  have hsurj : Function.Surjective (Fintype.linearCombination Λ v) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff, ← B₀.span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hsp i
  have hinj : Function.Injective (Fintype.linearCombination Λ v) := by
    have h2 : Function.Surjective (B₀.equivFun.toLinearMap ∘ₗ Fintype.linearCombination Λ v) :=
      B₀.equivFun.surjective.comp hsurj
    have h3 := OrzechProperty.injective_of_surjective_endomorphism _ h2
    exact fun a b hab => h3 (by simp only [LinearMap.comp_apply, hab])
  refine ⟨(Pi.basisFun Λ (Fin n)).map (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩), fun j => ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  show Fintype.linearCombination Λ v (Pi.single j 1) = v j
  rw [Fintype.linearCombination_apply_single, one_smul]

theorem lin_e (H : Subgroup Γ) (y : Γ → Fin R → Λ) (hy : ∀ a ∈ H, ∀ c ∈ H, y (a * c) = y a + y c) {n : ℕ}
    (e : Multiplicative (Fin n → ℤ) ≃* H) (a : Fin n → ℤ) :
    y (e (Multiplicative.ofAdd a)).1 = ∑ j, ((a j : ℤ) : Λ) • y (e (Multiplicative.ofAdd (Pi.single j 1))).1 := by
  have y1 : y 1 = 0 := by simpa using hy 1 H.one_mem 1 H.one_mem
  let Lh : (Fin n → ℤ) →+ (Fin R → Λ) :=
    { toFun := fun a => y (e (Multiplicative.ofAdd a)).1
      map_zero' := by simp [y1]
      map_add' := fun a c => by
        rw [ofAdd_add, map_mul, Subgroup.coe_mul, hy _ (e _).2 _ (e _).2] }
  have : Lh a = ∑ j, a j • Lh (Pi.single j 1) := by
    conv_lhs => rw [ArithmeticGroupCohomology.InitialProductCocycle.int_vec a]
    rw [map_sum]; simp only [map_zsmul]
  show Lh a = _
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  rfl

end WeightedShifting.BasisOfSpanningFamily
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.LatticePowerOvergroup
variable {Γ Λ : Type} [Group Γ] [CommRing Λ] {R : ℕ}

def pw {H N₀ : Subgroup Γ} {c : ℕ} (hc : ∀ a ∈ H, a ^ c ∈ N₀) (a : H) : N₀ := ⟨a.1 ^ c, hc _ a.2⟩

theorem powMap_mul {H N₀ : Subgroup Γ} {c : ℕ} (hc : ∀ a ∈ H, a ^ c ∈ N₀) (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (a b : H) : pw hc (a * b) = pw hc a * pw hc b :=
  Subtype.ext (by
    show (a.1 * b.1) ^ c = a.1 ^ c * b.1 ^ c
    exact Commute.mul_pow (hcomm a.1 a.2 b.1 b.2) c)

theorem eq_of_powMap_eq {H N₀ : Subgroup Γ} {c : ℕ} (hc0 : 0 < c) (hc : ∀ a ∈ H, a ^ c ∈ N₀)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (htf : ∀ a ∈ H, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1)
    (a b : H) (h : pw hc a = pw hc b) : a = b := by
  have h1 : a.1 ^ c = b.1 ^ c := congrArg Subtype.val h
  have h2 : (a.1 * b.1⁻¹) ^ c = 1 := by
    rw [Commute.mul_pow (hcomm a.1 a.2 _ (H.inv_mem b.2)) c, h1, inv_pow, mul_inv_cancel]
  have h3 := htf _ (H.mul_mem a.2 (H.inv_mem b.2)) c hc0 h2
  exact Subtype.ext (mul_inv_eq_one.1 h3)

theorem lattice_of_pow_mem_of_torsionFree (H N₀ : Subgroup Γ) (y : Γ → Fin R → Λ) (hy : ∀ a ∈ H, ∀ c ∈ H, y (a * c) = y a + y c)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (htf : ∀ a ∈ H, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1)
    (c : ℕ) (hc0 : 0 < c) (hc : ∀ a ∈ H, a ^ c ∈ N₀) (h0 : N₀ ≤ H) (hL : ArithmeticGroupCohomology.IsLatticeSubgroup Λ N₀ y) : ArithmeticGroupCohomology.IsLatticeSubgroup Λ H y := by
  obtain ⟨r, e₀, B₀, hB₀⟩ := hL
  let ψ : Additive H →+ (Fin r → ℤ) :=
    { toFun := fun a => Multiplicative.toAdd (e₀.symm (pw hc (Additive.toMul a)))
      map_zero' := by
        have : pw hc (1 : H) = 1 := Subtype.ext (by show (1 : Γ) ^ c = 1; exact one_pow c)
        simp [this]
      map_add' := fun a b => by
        simp only [toMul_add, powMap_mul hc hcomm, map_mul, toAdd_mul] }
  have hψ : Function.Injective ψ := fun a b hab => by
    have h1 : e₀.symm (pw hc (Additive.toMul a)) = e₀.symm (pw hc (Additive.toMul b)) :=
      Multiplicative.toAdd.injective hab
    exact Additive.toMul.injective (eq_of_powMap_eq hc0 hc hcomm htf _ _ (e₀.symm.injective h1))
  let L : Submodule ℤ (Fin r → ℤ) := AddSubgroup.toIntSubmodule ψ.range
  have hmem : ∀ x : Fin r → ℤ, (c : ℤ) • x ∈ L := by
    intro x
    refine (show (c : ℤ) • x ∈ ψ.range from ⟨Additive.ofMul ⟨(e₀ (Multiplicative.ofAdd x)).1, h0 (e₀ _).2⟩, ?_⟩)
    have : pw hc ⟨(e₀ (Multiplicative.ofAdd x)).1, h0 (e₀ _).2⟩ = e₀ (Multiplicative.ofAdd (c • x)) := by
      apply Subtype.ext
      rw [ofAdd_nsmul, map_pow]
      rfl
    show Multiplicative.toAdd (e₀.symm (pw hc _)) = _
    rw [toMul_ofMul, this, MulEquiv.symm_apply_apply, toAdd_ofAdd, natCast_zsmul]
  obtain ⟨n, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) L
  have hn : n = r := by
    have h1 : Module.finrank ℤ L = n := by rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
    have h2 : Module.finrank ℤ L ≤ r := by
      have := Submodule.finrank_le L
      rwa [Module.finrank_fin_fun] at this
    let f : (Fin r → ℤ) →ₗ[ℤ] L := LinearMap.codRestrict L ((c : ℤ) • LinearMap.id) fun x => hmem x
    have hf : Function.Injective f := fun a b hab => by
      have h := congrArg Subtype.val hab
      simp only [f, LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
      exact smul_right_injective (Fin r → ℤ) (by exact_mod_cast hc0.ne' : (c : ℤ) ≠ 0) h
    have h3 := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_fin_fun] at h3
    omega
  let E1 : L ≃+ ψ.range :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eA : (Fin n → ℤ) ≃+ Additive H :=
    bL.equivFun.symm.toAddEquiv.trans (E1.trans (AddMonoidHom.ofInjective hψ).symm)
  let e : Multiplicative (Fin n → ℤ) ≃* H := AddEquiv.toMultiplicativeLeft eA
  obtain ⟨B, hB⟩ := BasisOfSpanningFamily.basis_of_span (fun j => y (e (Multiplicative.ofAdd (Pi.single j 1))).1) B₀ hn
    (fun i => by
      rw [hB₀ i]
      let u : H := ⟨(e₀ (Multiplicative.ofAdd (Pi.single i 1))).1, h0 (e₀ _).2⟩
      have hu : y u.1 = y (e (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm u)))).1 := by
        rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
      show y u.1 ∈ _
      rw [hu, BasisOfSpanningFamily.lin_e H y hy e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  exact ⟨n, e, B, hB⟩

end WeightedShifting.LatticePowerOvergroup
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.LatticeChainExhaustion
variable {Γ : Type} [Group Γ]

def chain (N N₀ : Subgroup Γ) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (i : ℕ) : Subgroup Γ where
  carrier := {a | a ∈ N ∧ a ^ i.factorial ∈ N₀}
  mul_mem' := fun {a b} ha hb => ⟨N.mul_mem ha.1 hb.1, by
    rw [Commute.mul_pow (hcomm a ha.1 b hb.1)]; exact N₀.mul_mem ha.2 hb.2⟩
  one_mem' := ⟨N.one_mem, by rw [one_pow]; exact N₀.one_mem⟩
  inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by rw [inv_pow]; exact N₀.inv_mem ha.2⟩

theorem exhaust : MonomialBasisStatements.Exhaust := by
  intro Γ Λ _ _ p k R N y hp hk hN
  obtain ⟨hcy, htf, N₀, h0N, hL, hpow⟩ := hN
  have hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb => (hcy a ha b hb).1
  refine ⟨chain N N₀ hcomm, fun i j hij a ha => ⟨ha.1, ?_⟩, fun i a ha => ha.1, fun a ha => ?_, fun i => ?_⟩
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hij
    rw [hm, pow_mul]
    exact N₀.pow_mem ha.2 m
  · obtain ⟨e, he, hae⟩ := hpow a ha
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h
        exact absurd (Nat.coprime_zero_left p |>.1 he) hp.one_lt.ne'
      · exact h
    obtain ⟨m, hm⟩ := Nat.dvd_factorial he0 le_rfl
    refine ⟨e, ha, ?_⟩
    show a ^ e.factorial ∈ N₀
    rw [hm, pow_mul]
    exact N₀.pow_mem hae m
  · exact LatticePowerOvergroup.lattice_of_pow_mem_of_torsionFree (chain N N₀ hcomm i) N₀ y (fun a ha b hb => (hcy a ha.1 b hb.1).2)
      (fun a ha b hb => hcomm a ha.1 b hb.1) (fun a ha => htf a ha.1) i.factorial (Nat.factorial_pos i)
      (fun a ha => ha.2) (fun a ha => ⟨h0N ha, N₀.pow_mem ha _⟩) hL

end WeightedShifting.LatticeChainExhaustion
end
end
section
namespace WeightedShifting

theorem altCoh_holds : AltCoh := MonomialBasisStatements.assemble LatticeMonomialCochains.lattMon LatticeChainExhaustion.exhaust MonomialBasisUnion.unionMon

end WeightedShifting
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CoboundaryQuotientRestriction
variable {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T) {V : Type} [AddCommGroup V] [Module T V]

theorem phi_zero (h : Via φ V) (x : V) : φ 0 • x = 0 := by
  have e := (h.2 0 0 x).1
  rw [add_zero] at e
  have e2 := congrArg (· - φ 0 • x) e
  simpa using e2.symm

def psiEnd (h : Via φ V) : Λ →+* Module.End T V where
  toFun c := φ c • LinearMap.id
  map_one' := LinearMap.ext fun x => h.1 x
  map_mul' a b := LinearMap.ext fun x => (h.2 a b x).2
  map_zero' := LinearMap.ext fun x => phi_zero φ h x
  map_add' a b := LinearMap.ext fun x => (h.2 a b x).1

def moduleAlongScalarMap (h : Via φ V) : Module Λ V := Module.compHom V (psiEnd φ h)

theorem moduleAlongScalarMap_smul (h : Via φ V) (c : Λ) (x : V) :
    @HSMul.hSMul Λ V V (@instHSMul Λ V (moduleAlongScalarMap φ h).toSMul) c x = φ c • x := rfl

variable {Q : Type} [Group Q]

def repAlongScalarMap (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x) : Representation Λ Q M.V where
  toFun g := { toFun := M.ρ g, map_add' := map_add _,
               map_smul' := fun c x => by simp only [hs, RingHom.id_apply]; exact map_smul (M.ρ g) (φ c) x }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g g' := LinearMap.ext fun x => by simp

theorem dG_congr_action {G : Type} [Group G] [Module Λ V] (ρ : Representation Λ G V) (ρ' : Representation T G V)
    (he : ∀ g x, ρ g x = ρ' g x) (n : ℕ) (f : (Fin n → G) → V) :
    ArithmeticGroupCohomology.LerayHirschCup.dG ρ n f = ArithmeticGroupCohomology.LerayHirschCup.dG ρ' n f := by
  funext g
  unfold ArithmeticGroupCohomology.LerayHirschCup.dG
  rw [he]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := T), ArithmeticGroupCohomology.PolynomialOperatorMap₂.neg_pow_smul (k := Λ)]

variable {Γ : Type} [Group Γ] (M : Rep.{0} T Q) [Module Λ M.V] (hs : ∀ (c : Λ) (x : M.V), c • x = φ c • x)

theorem d_q (n : ℕ) (f : (Fin n → Q) → M.V) :
    (inhomogeneousCochains.d M n).hom f = (inhomogeneousCochains.d (Rep.of (repAlongScalarMap φ M hs)) n).hom f :=
  (dG_congr_action (repAlongScalarMap φ M hs) M.ρ (fun _ _ => rfl) n f).symm

theorem d_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d (Rep.res π M) n).hom f =
      (inhomogeneousCochains.d (Rep.res π (Rep.of (repAlongScalarMap φ M hs))) n).hom f :=
  (dG_congr_action ((repAlongScalarMap φ M hs).comp π) (M.ρ.comp π) (fun _ _ => rfl) n f).symm

theorem isCocycle_iff_repAlongScalarMap (n : ℕ) (f : (Fin n → Q) → M.V) : IsCoc M n f ↔ IsCoc (Rep.of (repAlongScalarMap φ M hs)) n f := by
  unfold IsCoc; rw [d_q φ M hs]

theorem isCocycle_res_iff_repAlongScalarMap (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCoc (Rep.res π M) n f ↔ IsCoc (Rep.res π (Rep.of (repAlongScalarMap φ M hs))) n f := by
  unfold IsCoc; rw [d_res φ M hs]

theorem cob_q (n : ℕ) (f : (Fin n → Q) → M.V) : IsCob M n f ↔ IsCob (Rep.of (repAlongScalarMap φ M hs)) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_q φ M hs]

theorem cob_res (π : Γ →* Q) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    IsCob (Rep.res π M) n f ↔ IsCob (Rep.res π (Rep.of (repAlongScalarMap φ M hs))) n f := by
  cases n with
  | zero => rfl
  | succ n => exact exists_congr fun g => by rw [d_res φ M hs]

end CoboundaryQuotientRestriction
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayCupCochain
open IncreasingSequenceExpansion
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : StrictMonoSeq R b)

def uCoch {q : ℕ} (z : (Fin q → Q) → M.V) : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V) :=
  fun δ => LinearMap.toSpanSingleton Λ M.V (z δ) ∘ₗ LinearMap.proj s

theorem uCoch_apply {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) (w : StrictMonoSeq R b → Λ) :
    uCoch M s z δ w = w s • z δ := rfl

theorem uCoch_zero {q : ℕ} : uCoch M s (0 : (Fin q → Q) → M.V) = 0 := by
  funext δ; apply LinearMap.ext; intro w
  show w s • (0 : M.V) = 0
  exact smul_zero _

theorem eval_d {q : ℕ} (v : (Fin q → Q) → ((wRep Λ Q R b).V →ₗ[Λ] M.V)) (δ : Fin (q + 1) → Q) (w : StrictMonoSeq R b → Λ) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v δ w = dG M.ρ q (fun x => v x w) δ := by
  simp [dG, Representation.linHom_apply]

theorem d_uCoch {q : ℕ} (z : (Fin q → Q) → M.V) :
    dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = uCoch M s (dG M.ρ q z) := by
  funext δ; apply LinearMap.ext; intro w
  rw [eval_d]
  show dG M.ρ q (fun x => w s • z x) δ = w s • dG M.ρ q z δ
  simp only [dG, smul_add, Finset.smul_sum, map_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem uCoch_bvec_self {q : ℕ} (z : (Fin q → Q) → M.V) (δ : Fin q → Q) : uCoch M s z δ (strictMonoBasisVector s) = z δ := by
  show (strictMonoBasisVector (Λ := Λ) s s) • z δ = z δ
  simp [strictMonoBasisVector]

def cupWithMonomial (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) (γ : Fin (b + q) → Γ) : M.V :=
  mono y s.1 (fun j => γ (Fin.castAdd q j)) • M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i)))

theorem cupF_eq_cupWithMonomial (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s z) = cupWithMonomial M s π y z := by
  funext γ
  simp only [cupHomCochain, cupWithMonomial]
  exact map_smul (M.ρ _) _ _

theorem leray_eq (π : Γ →* Q) (y : Γ → Fin R → Λ) {q : ℕ} (z : (Fin q → Q) → M.V) :
    (fun γ : Fin (b + q) → Γ => Representation.linHom (wRep Λ Q R b).ρ M.ρ (π (headProd γ b))
      (uCoch M s z fun i => π (γ (Fin.natAdd b i))) (omegaM y b fun j => γ (Fin.castAdd q j))) = cupWithMonomial M s π y z := by
  funext γ
  simp only [Representation.linHom_apply, cupWithMonomial]
  exact map_smul (M.ρ _) _ _

end LerayCupCochain
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupProductInjective
open IncreasingSequenceExpansion LerayCupCochain
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R b : ℕ} (M : Rep.{0} Λ Q) (s : StrictMonoSeq R b)
  (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h)

theorem cob_zero {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G) (n : ℕ) :
    IsCob A n (0 : (Fin n → G) → A.V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, map_zero _⟩

include hy in
theorem dG_omegaM_apply_eq_zero : ∀ g, dG (((wRep Λ Q R b).ρ).comp π) b (omegaM y b) g = 0 := fun g =>
  congrFun (isCocycle_omegaM π y hy b) g

include hy in
theorem isCocycle_cupWithMonomial {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCoc M q z) :
    IsCoc (Rep.res π M) (b + q) (cupWithMonomial M s π y z) := by
  unfold IsCoc
  funext γ
  show dG (M.ρ.comp π) (b + q) (cupWithMonomial M s π y z) γ = 0
  have h0 : dG M.ρ q z = 0 := hz
  rw [← cupF_eq_cupWithMonomial, ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (dG_omegaM_apply_eq_zero π y hy) _ γ, d_uCoch, h0, uCoch_zero]
  simp [cupHomCochain]

include hy in
theorem cup_cob {q : ℕ} (z : (Fin q → Q) → M.V) (hz : IsCob M q z) :
    IsCob (Rep.res π M) (b + q) (cupWithMonomial M s π y z) := by
  cases q with
  | zero =>
    have e : z = 0 := hz
    subst e
    have e2 : cupWithMonomial M s π y (0 : (Fin 0 → Q) → M.V) = 0 := by funext γ; simp [cupWithMonomial]
    rw [e2]
    exact cob_zero _ _
  | succ q =>
    obtain ⟨v, hv⟩ := hz
    have hv' : dG M.ρ q v = z := hv
    show ∃ g, (inhomogeneousCochains.d (Rep.res π M) (b + q)).hom g = _
    refine ⟨((-1 : Λ) ^ b) • cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v), ?_⟩
    rw [map_smul]
    funext γ
    show ((-1 : Λ) ^ b) • dG (M.ρ.comp π) (b + q) (cupHomCochain π (wRep Λ Q R b).ρ M.ρ (omegaM y b) (uCoch M s v)) γ = _
    rw [ArithmeticGroupCohomology.LerayHirschCup.cup_d π _ _ _ (dG_omegaM_apply_eq_zero π y hy) _ γ, d_uCoch, hv', cupF_eq_cupWithMonomial, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

include hy in
theorem cup_inj (hπ : Function.Surjective π) (hm : HasMonomialCohomologyBasis Λ π.ker y) {q : ℕ} (z : (Fin q → Q) → M.V)
    (hz : IsCoc M q z) (hc : IsCob (Rep.res π M) (b + q) (cupWithMonomial M s π y z)) : IsCob M q z := by
  have hzU : IsCoc (Rep.of (Representation.linHom (wRep Λ Q R b).ρ M.ρ)) q (uCoch M s z) := by
    show dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q (uCoch M s z) = 0
    have h0 : dG M.ρ q z = 0 := hz
    rw [d_uCoch, h0, uCoch_zero]
  have h := ArithmeticGroupCohomology.lerayH Λ Γ Q π (fun b => wRep Λ Q R b) (fun b => omegaM y b) hπ (fun b => proj_W b)
    (fun b => isCocycle_omegaM π y hy b) (fun M _ _ b => LerayHypothesisLinearForm.leray_hyp π y hm M b) M b q (uCoch M s z) hzU
    (by rw [leray_eq]; exact hc)
  cases q with
  | zero =>
    have h' : uCoch M s z = 0 := h
    show z = 0
    funext δ
    rw [← uCoch_bvec_self M s z δ, h']
    rfl
  | succ q =>
    obtain ⟨v, hv⟩ := h
    have hv' : dG (Representation.linHom (wRep Λ Q R b).ρ M.ρ) q v = uCoch M s z := hv
    refine ⟨fun x => v x (strictMonoBasisVector s), ?_⟩
    funext δ
    show dG M.ρ q (fun x => v x (strictMonoBasisVector s)) δ = z δ
    rw [← eval_d, hv', uCoch_bvec_self]

end CupProductInjective
end WeightedShifting
end
end
