import Gln.Motives.WeilConjectures.Classical.FittingNuclearEndomorphisms
import Gln.Motives.WeilConjectures.Cohomology.Multiplicity

open Function Submodule Module End LinearMap Multiplicative CategoryTheory HomologicalComplex
  CochainComplex
open scoped Classical

noncomputable section
namespace Weil
variable {K : Type} [Field K] {A B : CochainComplex (ModuleCat.{0} K) ℤ} {φ : A ⟶ A} {ψ : B ⟶ B}
  {i j n : ℤ} {l l' : Kˣ} {x : Multiplicative ℤ × Kˣ}

variable (φ) in
def mult : Mult (Multiplicative ℤ × Kˣ) :=
  if ∀ j (l : Kˣ), NuclearAt (homologyMap φ j).hom l then
    fun x ↦ multiplicity (homologyMap φ deg(x)).hom x.2 else ⊤

theorem semiconj_hom {X Y : ModuleCat K} {f : X ⟶ Y} {a b} (comm : a ≫ f = f ≫ b) :
    Semiconj f.hom a.hom b.hom := (congr($comm ·))

theorem range_iCycles : range (A.iCycles j).hom = ker (A.d j (j + 1)).hom :=
  (ShortComplex.exact_of_f_is_kernel (.mk _ _ (A.iCycles_d ..))
    (A.cyclesIsKernel j _ (by simp))).moduleCat_range_eq_ker

theorem triangle_mult {S : ShortComplex (CochainComplex (ModuleCat K) ℤ)} (hS : S.ShortExact)
    (φ : S ⟶ S) : Triangle 𝕋 (mult φ.τ₁) (mult φ.τ₂) (mult φ.τ₃) := by
  choose image_f ends_f whole_f add_f using fun {j} {l : Kˣ} ↦ two_of_three l.1
    (semiconj_hom <| by simpa only [homologyMap_comp] using congr(homologyMap $φ.comm₁₂ j))
    (hS.homology_exact₂ j).moduleCat_range_eq_ker
  choose image_g ends_g whole_g add_g using fun {j} {l : Kˣ} ↦ two_of_three l.1
    (semiconj_hom <| by simpa only [homologyMap_comp] using congr(homologyMap $φ.comm₂₃ j))
    (hS.homology_exact₃ j _ rfl).moduleCat_range_eq_ker
  choose image_δ ends_δ whole_δ add_δ using fun {j} {l : Kˣ} ↦ two_of_three l.1
    (semiconj_hom (HomologySequence.δ_naturality φ hS hS j _ rfl).symm)
    (hS.homology_exact₁ j _ rfl).moduleCat_range_eq_ker
  have succ := add_right_surjective (1 : ℤ)
  refine .ite (fun n₂ n₃ ↦ succ.forall.2 fun j l ↦ ?_) (fun n₁ n₃ ↦ succ.forall.2 fun j l ↦ ?_)
    (fun n₁ n₂ j l ↦ ?_) fun n₁ n₂ n₃ ↦ ?_
  ·
    have ker_δ {j} := image_g (n₂ j l) (n₃ j l)
    exact whole_f ((ends_δ (n₃ j l)).mp ker_δ) ((ends_g (n₂ _ l)).mpr ker_δ)
  ·
    have ker_f {j} := image_δ (n₃ j l) (n₁ _ l)
    exact whole_g ((ends_f (n₁ _ l)).mp ker_f) ((ends_δ (n₃ _ l)).mpr ker_f)
  ·
    have ker_g {j} := image_f (n₁ j l) (n₂ j l)
    exact whole_δ ((ends_g (n₂ j l)).mp ker_g) ((ends_f (n₁ _ l)).mpr ker_g)
  simp only [add_f, add_g, add_δ, image_f, image_g, image_δ, ends_f, n₁, n₂, n₃, Nat.cast_add]
  let r (j) (l : Kˣ) := multiplicity (homologyMap φ.τ₁ j).hom l (ker (homologyMap S.f j).hom)
  exact ⟨_, _, fun x ↦ r (deg(x) + 1) x.2, funext fun _ ↦ congr(r $(by simp) $(by simp) + _),
    rfl, rfl⟩

theorem mult_congr (f : A ≅ B) (comm : f.hom ≫ ψ = φ ≫ f.hom) : mult φ = mult ψ := by
  have same (j l) := nuclearAt_congr _ _ l
    (semiconj_hom <| by simpa only [homologyMap_comp] using congr(homologyMap $comm.symm j))
    (ConcreteCategory.bijective_of_isIso _).1
  simp only [mult, same, Submodule.map_top, ModuleCat.range_eq_top_of_epi]

theorem mult_shift (c : Kˣ) : mult ((c.1 • φ)⟦-n⟧') = (ofAdd n, c) • mult φ := by
  let e (j) : homology (A⟦-n⟧) j ≅ A.homology _ := (ShiftSequence.shiftIso _ _ j _ rfl).app A
  have natural (j) : homologyMap _ j ≫ (e j).hom = _ ≫ homologyMap .. :=
    (ShiftSequence.shiftIso ..).hom.naturality (c.1 • φ)
  have same (j l) := nuclearAt_congr _ _ l (semiconj_hom (natural j)) (e j).toLinearEquiv.injective
  have smul (j) : homologyMap (c.1 • φ) j = c.1 • homologyMap φ j :=
    ShortComplex.homologyMap_smul ((shortComplexFunctor ..).map φ) c.1
  simp only [mult, smul_ite, same, Submodule.map_top, ModuleCat.range_eq_top_of_epi, smul,
    ModuleCat.hom_smul, nuclearAt_smul]
  exact if_congr ((Equiv.addLeft (-n)).forall_congr fun _ ↦
    (Equiv.mulLeft c⁻¹).forall_congr fun _ ↦ .rfl) rfl rfl

theorem mult_eq_zero (acyclic : A.Acyclic) : mult φ = 0 := by
  have := fun j ↦ ModuleCat.subsingleton_of_isZero (acyclic j).isZero_homology
  simp [funext_iff, mult, nuclearAt_of_finiteDimensional, finrank_zero_of_subsingleton]

section
variable (known : mult φ ≠ ⊤)
include known

theorem nuclearAt_of_mult_ne : ∀ j (l : Kˣ), NuclearAt (homologyMap φ j).hom l :=
  by_contra fun h ↦ known (if_neg h)

theorem mult_eq_zero_iff (hx : deg(x) = j) (low : Subsingleton (A.X (j - 1))) :
    mult φ x = 0 ↔ ∀ y, A.d j (j + 1) y = 0 → φ.f j y = x.2.1 • y → y = 0 := by
  let π := A.isoHomologyπ _ j (by simp) ((ModuleCat.isZero_iff_subsingleton.2 low).eq_of_src ..)
  let f := π.inv ≫ A.iCycles j
  have comm : homologyMap φ j ≫ f = f ≫ φ.f j := by simp [f, π, Iso.eq_inv_comp]
  have image : range f.hom = ker (A.d j (j + 1)).hom :=
    (range_comp_of_range_eq_top _ π.symm.toLinearEquiv.range).trans range_iCycles
  have eigen : mult φ x = 0 ↔ eigenspace (homologyMap φ j).hom x.2 = ⊥ := by
    subst hx
    have nuclear := nuclearAt_of_mult_ne known
    have := (nuclear deg(x) x.2).finite
    simpa [mult, nuclear, HasUnifEigenvalue] using
      (hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos).not
  simp only [eigen, Submodule.eq_bot_iff, mem_eigenspace_iff, ← mem_ker, ← image,
    (semiconj_hom comm).eq, ← (ConcreteCategory.injective_of_mono_of_preservesPullback f).eq_iff]
  simp

variable {ψ : A ⟶ A} (left : φ ≫ ψ = 𝟙 A)
include left

theorem mult_eq_inv (known' : mult ψ ≠ ⊤) : mult φ x = mult ψ (x.1, x.2⁻¹) := by
  have nuclear := nuclearAt_of_mult_ne known
  have nuclear' := nuclearAt_of_mult_ne known'
  rw [mult, mult, if_pos nuclear, if_pos nuclear', multiplicity,
    (nuclear ..).maxGenEigenspace_eq (nuclear' ..) _ x.2.mul_inv]
  simpa [homologyMap_comp] using! congr((homologyMap $left _).hom)

theorem exists_card_eq [IsAlgClosed K] (finite : Module.Finite K (A.homology j)) :
    ∃ M : Multiset _, Module.rank K (A.homology j) = M.card ∧
      ∀ x, Mult.of M x = if deg(x) = j then mult φ x else 0 := by
  let u : End K _ := (homologyMap φ j).hom
  have unit : IsUnit u := .of_mul_eq_one_right _ <| by
    simpa [homologyMap_comp] using! congr((homologyMap $left j).hom)
  rw [← spectrum.zero_notMem_iff K, mem_spectrum_iff_isRoot_charpoly] at unit
  lift u.charpoly.roots to Multiset Kˣ using by aesop with M hM
  refine ⟨M.map (ofAdd j, ·), ?_, fun x ↦ ?_⟩
  ·
    rw [M.card_map, ← M.card_map, hM, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree,
      finrank_eq_rank]
  split_ifs with eq
  ·
    subst eq
    rw [mult, if_pos (nuclearAt_of_mult_ne known), multiplicity, top_inf_eq]
    rw [finrank_maxGenEigenspace_eq, ← Polynomial.count_roots, ← hM]
    simp [Multiset.count_map, Units.val_inj, Prod.ext_iff]
  ·
    simp [Prod.ext_iff, ← toAdd.injective.eq_iff, Ne.symm eq]

end

variable (nuclear : ∀ j (l : Kˣ), NuclearAt (φ.f j).hom l)
include nuclear

theorem mult_add_eq (l : Kˣ) :
    let ρ (i j) := finrank K ((maxGenEigenspace (φ.f i).hom l).map (A.d i j).hom)
    ∀ j, ∃ h : ℕ, mult φ (ofAdd j, l) = h ∧
      multiplicity (φ.f j).hom l = ρ (j - 1) j + h + ρ j (j + 1) := by
  choose image ends _ add_d using fun {i j} {l : Kˣ} ↦
    two_of_three l.1 (semiconj_hom (φ.comm i j)) rfl
  have images {i j} {l : Kˣ} : NuclearAt _ l.1 (range (A.d i j).hom) :=
    image (nuclear i l) (nuclear j l)
  have kernels {i j} {l : Kˣ} : NuclearAt _ l.1 (ker (A.d i j).hom) :=
    (ends (nuclear i l)).mpr images
  choose read read_mult using fun j l ↦ nuclearAt_congr _ _ l (semiconj_hom (cyclesMap_i φ j))
    (ConcreteCategory.injective_of_mono_of_preservesPullback _)
  have boundaries (j) : (ker (A.homologyπ j).hom).map (A.iCycles j).hom =
      range (A.d (j - 1) j).hom := by
    rw [← toCycles_i, ModuleCat.hom_comp, range_comp]
    exact congrArg _ (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (A.toCycles_comp_homologyπ ..))
      (A.homologyIsCokernel _ j (by simp))).moduleCat_range_eq_ker.symm
  choose _ ends_π _ add_π using fun {j} {l : Kˣ} ↦ two_of_three l.1
    (semiconj_hom (homologyπ_naturality φ j).symm) (ModuleCat.range_eq_top_of_epi _)
  have null {j} {l : Kˣ} : NuclearAt (cyclesMap φ j).hom l.1 (ker (A.homologyπ j).hom) := by
    simpa only [read, boundaries] using images
  have classes (j) (l : Kˣ) : NuclearAt (homologyMap φ j).hom l := (ends_π <| by
    simpa only [read, Submodule.map_top, range_iCycles] using kernels).mp null
  intro ρ j
  have rank (i j) : ρ i j = multiplicity (φ.f j).hom l (range (A.d i j).hom) :=
    congr(finrank K $(kernels.map_eq (semiconj_hom (φ.comm ..))))
  refine ⟨_, congrFun (if_pos classes) _, ?_⟩
  rw [add_d (j := j + 1) kernels images, rank, rank]
  simpa [read_mult, range_iCycles, boundaries] using add_π null (classes j l)

theorem mult_ne_top : mult φ ≠ ⊤ := fun top ↦ by simpa [top] using mult_add_eq nuclear 1 0

theorem mult_eq_of_pairing (nuclear' : ∀ j (l : Kˣ), NuclearAt (ψ.f j).hom l)
    (β : ∀ {i j}, A.X i →ₗ[K] Dual K (B.X j))
    (perfect : ∀ {i j}, i + j = n → (@β i j).Nondegenerate)
    (adjoint : ∀ {i j} x y, l' * β (φ.f i x) y = l * β x (ψ.f j y) ∧
      β (A.d i (i + 1) x) y = β x (B.d j (j + 1) y)) (e : i + j = n) :
    mult φ (ofAdd i, l) = mult ψ (ofAdd j, l') := by
  choose adjoint adjoint_d using @adjoint
  have rank (i j) := (nuclear i l).finrank_map_eq (nuclear' j l')
  simp only [Nondegenerate, ← flip_separatingLeft, separatingLeft_iff_ker_eq_bot,
    ker_eq_bot] at perfect
  have dim : multiplicity (φ.f i).hom l = multiplicity (ψ.f j).hom l' := by
    rw [multiplicity, multiplicity, top_inf_eq, top_inf_eq]
    simpa only [finrank, rank_map_eq, perfect e] using rank i j β adjoint
  have expand := mult_add_eq nuclear l
  have expand' := mult_add_eq nuclear' l'
  extract_lets ρ at expand
  extract_lets ρ' at expand'
  have rank_d (i j) (e : i + 1 + j = n) : ρ i (i + 1) = ρ' j (j + 1) := by
    have same := rank i j (β ∘ₗ (A.d i (i + 1)).hom)
      (by simp [(semiconj_hom (φ.comm ..)).eq, adjoint])
    rwa [show (β ∘ₗ _).flip = β.flip ∘ₗ _ from ext₂ fun y x ↦ adjoint_d x y, map_comp, map_comp,
      finrank, finrank, rank_map_eq (perfect e).1, rank_map_eq (perfect (by omega)).2] at same
  obtain ⟨h, mult_eq, dim_eq⟩ := expand i
  obtain ⟨h', mult_eq', dim_eq'⟩ := expand' j
  rw [mult_eq, mult_eq', show h = h' by grind [rank_d (i - 1) j, rank_d i (j - 1)]]

theorem hasSum_tr [TopologicalSpace K] [IsTopologicalRing K] {M} (r : ℕ)
    (finite : mult φ = .of M) {s : Finset ℤ} (hs : ∀ j ∉ s, Subsingleton (A.X j)) :
    HasSum (fun l : Kˣ ↦ ∑ j ∈ s, (-1) ^ j * multiplicity (φ.f j).hom l • l.1 ^ r) (tr M r) := by
  let := Classical.decEq (Multiplicative ℤ × Kˣ)
  have pairs : HasSum (fun x ↦ (-1 : K) ^ deg(x) * M.count x • x.2 ^ r) (tr M r) := by
    simpa [tr, Finset.sum_multiset_map_count, mul_left_comm] using
      hasSum_sum_of_ne_finset_zero (by simp +contextual)
  refine ((Equiv.prodComm ..).hasSum_iff.2 pairs).prod_fiberwise fun l ↦ ?_
  have expand := finite ▸ mult_add_eq nuclear l
  extract_lets ρ at expand
  replace expand (j) :
      multiplicity (φ.f j).hom l = ρ (j - 1) j + M.count (ofAdd j, l) + ρ j (j + 1) := by
    simpa using expand j
  have sum {τ : ℤ → ℕ} (le : ∀ j, τ j ≤ multiplicity (φ.f j).hom l) :
      HasSum (fun j ↦ (-1 : K) ^ j * τ j • l.1 ^ r) _ :=
    hasSum_sum_of_ne_finset_zero fun j (hj : j ∉ s) ↦ by
      have := hs j hj
      simp [((le j).trans_eq finrank_zero_of_subsingleton).eq_zero]
  have images := sum fun j ↦ le_add_self.trans_eq (expand j).symm
  simpa [expand, zpow_sub₀, mul_add, add_mul, div_neg] using!
    ((sum fun _ ↦ le_rfl).sub images).add ((Equiv.subRight 1).hasSum_iff.2 images)

end Weil
