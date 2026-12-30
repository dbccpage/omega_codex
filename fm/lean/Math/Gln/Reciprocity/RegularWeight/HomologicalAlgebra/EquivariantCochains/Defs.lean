import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
section alt
variable {Y N : Type} [AddCommGroup N]
def alternatingFaceSum (n : ℕ) (g : (Fin n → Y) → N) : (Fin (n + 1) → Y) → N :=
  fun x => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • g fun j => x (i.succAbove j)
theorem alternatingFaceSum_cons (n : ℕ) (g : (Fin (n + 1) → Y) → N) (a : Y) (y : Fin (n + 1) → Y) :
    alternatingFaceSum (n + 1) g (Fin.cons a y) = g y - alternatingFaceSum n (fun z => g (Fin.cons a z)) y := by
  unfold alternatingFaceSum
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun j => (Fin.cons a y : Fin (n + 2) → Y) (i.succ.succAbove j)) =
        Fin.cons a fun j => y (i.succAbove j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.succ_succAbove_succ]
    rw [h]; simp [pow_succ]
theorem alternatingFaceSum_sub (n : ℕ) (g k : (Fin n → Y) → N) : alternatingFaceSum n (g - k) = alternatingFaceSum n g - alternatingFaceSum n k := by
  funext x; simp [alternatingFaceSum, smul_sub, Finset.sum_sub_distrib]
theorem alternatingFaceSum_alternatingFaceSum (n : ℕ) (g : (Fin n → Y) → N) : alternatingFaceSum (n + 1) (alternatingFaceSum n g) = 0 := by
  induction n with
  | zero =>
    funext x
    rw [← Fin.cons_self_tail x, alternatingFaceSum_cons]
    have : ∀ z : Fin 0 → Y, z = Fin.elim0 := fun z => Subsingleton.elim _ _
    simp [alternatingFaceSum, this]
  | succ m ih =>
    funext x
    have h : (fun z => alternatingFaceSum (m + 1) g (Fin.cons (x 0) z)) = g - alternatingFaceSum m fun z => g (Fin.cons (x 0) z) :=
      funext fun z => alternatingFaceSum_cons m g _ z
    rw [← Fin.cons_self_tail x, alternatingFaceSum_cons, h, alternatingFaceSum_sub, ih]
    simp
end alt
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
variable (Γ Y) in
@[ext] structure InvariantDownwardFamily where
  mem : Set Y → Prop
  down : ∀ A B, A ⊆ B → mem B → mem A
  inv : ∀ (γ : Γ) A, mem A → mem ((γ • ·) '' A)
def InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y := ⟨fun _ => True, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
def InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y := ⟨fun _ => False, fun _ _ _ h => h, fun _ _ h => h⟩
def InvariantDownwardFamily.comap (𝒜 : InvariantDownwardFamily Γ Y) (φ : Γ' →* Γ) (ψ : Y' → Y) (h : ∀ γ y, ψ (γ • y) = φ γ • ψ y) : InvariantDownwardFamily Γ' Y' where
  mem A := 𝒜.mem (ψ '' A)
  down A B hAB hB := 𝒜.down _ _ (Set.image_mono hAB) hB
  inv γ A hA := by
    have := 𝒜.inv (φ γ) _ hA
    rw [Set.image_image] at this ⊢
    simpa only [h] using this
theorem InvariantDownwardFamily.face (𝒜 : InvariantDownwardFamily Γ Y) {m n : ℕ} (y : Fin n → Y) (s : Fin m → Fin n) (h : 𝒜.mem (Set.range y)) :
    𝒜.mem (Set.range fun j => y (s j)) := 𝒜.down _ _ (Set.range_comp_subset_range s y) h
theorem InvariantDownwardFamily.smul_iff (𝒜 : InvariantDownwardFamily Γ Y) {n : ℕ} (γ : Γ) (y : Fin n → Y) :
    𝒜.mem (Set.range (γ • y)) ↔ 𝒜.mem (Set.range y) := by
  have key : ∀ (γ : Γ) (y : Fin n → Y), 𝒜.mem (Set.range y) → 𝒜.mem (Set.range (γ • y)) := fun γ y h => by
    have := 𝒜.inv γ _ h
    rwa [← Set.range_comp] at this
  exact ⟨fun h => by simpa using key γ⁻¹ _ h, key γ y⟩
variable (𝒜 ℬ : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ)
def coch (n : ℕ) : Submodule T ((Fin (n + 1) → Y) → M.V) where
  carrier := {f | (∀ (γ : Γ) y, f (γ • y) = M.ρ γ (f y)) ∧
    ∀ y, ¬ 𝒜.mem (Set.range y) ∨ ℬ.mem (Set.range y) → f y = 0}
  add_mem' ha hb := ⟨fun γ y => by rw [Pi.add_apply, Pi.add_apply, ha.1, hb.1, map_add],
    fun y h => by rw [Pi.add_apply, ha.2 y h, hb.2 y h, add_zero]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  smul_mem' c f hf := ⟨fun γ y => by rw [Pi.smul_apply, Pi.smul_apply, hf.1, map_smul],
    fun y h => by rw [Pi.smul_apply, hf.2 y h, smul_zero]⟩
def dCo (n : ℕ) : coch 𝒜 ℬ M n →ₗ[T] coch 𝒜 ℬ M (n + 1) where
  toFun f := ⟨fun y => if 𝒜.mem (Set.range y) then alternatingFaceSum (n + 1) f.1 y else 0, fun γ y => by
      simp only [𝒜.smul_iff]
      split_ifs
      · simp only [alternatingFaceSum, map_sum, map_zsmul]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (f.2.1 γ fun j => y (i.succAbove j))
      · simp,
    fun y h => by
      by_cases hy : 𝒜.mem (Set.range y)
      · refine (if_pos hy).trans ?_
        exact Finset.sum_eq_zero fun i _ => by
          rw [f.2.2 _ (Or.inr (ℬ.face y _ (h.resolve_left (not_not.2 hy)))), smul_zero]
      · exact if_neg hy⟩
  map_add' f g := Subtype.ext (funext fun y => by
    by_cases hy : 𝒜.mem (Set.range y) <;> simp [hy, alternatingFaceSum, Finset.sum_add_distrib])
  map_smul' c f := Subtype.ext (funext fun y => by
    by_cases hy : 𝒜.mem (Set.range y) <;> simp [hy, alternatingFaceSum, Finset.smul_sum, smul_comm c])
theorem dCo_val (n : ℕ) (f : coch 𝒜 ℬ M n) (y) :
    (dCo 𝒜 ℬ M n f).1 y = if 𝒜.mem (Set.range y) then alternatingFaceSum (n + 1) f.1 y else 0 := rfl
theorem dCo_dCo (n : ℕ) (f : coch 𝒜 ℬ M n) : dCo 𝒜 ℬ M (n + 1) (dCo 𝒜 ℬ M n f) = 0 :=
  Subtype.ext (funext fun y => by
    rw [dCo_val]
    split_ifs with hy
    · refine Eq.trans ?_ (congrFun (alternatingFaceSum_alternatingFaceSum (n + 1) f.1) y)
      exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos (𝒜.face y _ hy))
    · rfl)
def EquivariantCochainComplex : CochainComplex (ModuleCat T) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of T (coch 𝒜 ℬ M n)) (fun n => ModuleCat.ofHom (dCo 𝒜 ℬ M n))
    fun n => ModuleCat.hom_ext (LinearMap.ext (dCo_dCo 𝒜 ℬ M n))
abbrev Hy (n : ℕ) : ModuleCat T := (EquivariantCochainComplex 𝒜 ℬ M).homology n
structure Mor (𝒜' ℬ' : InvariantDownwardFamily Γ' Y') (𝒜 ℬ : InvariantDownwardFamily Γ Y) where
  φ : Γ' →* Γ
  ψ : Y' → Y
  eqv : ∀ γ y, ψ (γ • y) = φ γ • ψ y
  hA : ∀ A, 𝒜'.mem A → 𝒜.mem (ψ '' A)
  hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem (ψ '' A)
variable {𝒜 ℬ M} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M' : Rep.{0} T Γ'}
def Mor.pull (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (n : ℕ) : coch 𝒜 ℬ M n →ₗ[T] coch 𝒜' ℬ' M' n where
  toFun f := ⟨fun y => if 𝒜'.mem (Set.range y) then u.hom (f.1 fun i => m.ψ (y i)) else 0, fun γ y => by
      simp only [𝒜'.smul_iff]
      split_ifs
      · have : (fun i => m.ψ ((γ • y) i)) = m.φ γ • fun i => m.ψ (y i) := funext fun i => m.eqv γ (y i)
        rw [this, f.2.1]
        exact Rep.hom_comm_apply u γ _
      · simp,
    fun y h => by
      by_cases hy : 𝒜'.mem (Set.range y)
      · have := m.hB _ hy (h.resolve_left (not_not.2 hy))
        rw [← Set.range_comp] at this
        refine (if_pos hy).trans ?_
        rw [f.2.2 (fun i => m.ψ (y i)) (Or.inr this), map_zero]
      · exact if_neg hy⟩
  map_add' f g := Subtype.ext (funext fun y => by by_cases hy : 𝒜'.mem (Set.range y) <;> simp [hy])
  map_smul' c f := Subtype.ext (funext fun y => by by_cases hy : 𝒜'.mem (Set.range y) <;> simp [hy])
theorem Mor.pull_val (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (n : ℕ) (f : coch 𝒜 ℬ M n) (y) :
    (m.pull u n f).1 y = if 𝒜'.mem (Set.range y) then u.hom (f.1 fun i => m.ψ (y i)) else 0 := rfl
theorem Mor.pull_d (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (n : ℕ) (f : coch 𝒜 ℬ M n) :
    dCo 𝒜' ℬ' M' n (m.pull u n f) = m.pull u (n + 1) (dCo 𝒜 ℬ M n f) := Subtype.ext (funext fun y => by
  rw [dCo_val, Mor.pull_val]
  split_ifs with hy
  · have := m.hA _ hy
    rw [← Set.range_comp] at this
    rw [dCo_val, if_pos (show 𝒜.mem (Set.range fun i => m.ψ (y i)) from this)]
    simp only [alternatingFaceSum, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos (𝒜'.face y _ hy))
  · rfl)
def Mor.cx (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') : EquivariantCochainComplex 𝒜 ℬ M ⟶ EquivariantCochainComplex 𝒜' ℬ' M' :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (m.pull u n)) fun n => by
    simp only [EquivariantCochainComplex, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (m.pull_d u n))
abbrev Mor.map (m : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (n : ℕ) : Hy 𝒜 ℬ M n →ₗ[T] Hy 𝒜' ℬ' M' n :=
  (HomologicalComplex.homologyMap (m.cx u) n).hom
def InvariantDownwardFamily.fr (𝒜 : InvariantDownwardFamily Γ Y) : InvariantDownwardFamily Γ (Γ × Y) := 𝒜.comap (MonoidHom.id Γ) Prod.snd fun _ _ => rfl
variable (𝒜 ℬ M) in
abbrev Hrel (n : ℕ) : ModuleCat T := Hy 𝒜.fr ℬ.fr M n
def Mor.fr (m : Mor 𝒜' ℬ' 𝒜 ℬ) : Mor 𝒜'.fr ℬ'.fr 𝒜.fr ℬ.fr where
  φ := m.φ
  ψ := Prod.map m.φ m.ψ
  eqv γ y := Prod.ext (map_mul m.φ γ y.1) (m.eqv γ y.2)
  hA A h := by have := m.hA _ h; rw [Set.image_image] at this; show 𝒜.mem _; rw [Set.image_image]; exact this
  hB A h h' := by have := m.hB _ h h'; rw [Set.image_image] at this; show ℬ.mem _; rw [Set.image_image]; exact this
def Mor.ofLe {𝒜 ℬ 𝒜' ℬ' : InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A) :
    Mor 𝒜' ℬ' 𝒜 ℬ := ⟨MonoidHom.id Γ, id, fun _ _ => rfl, fun A h => by simpa using hA A h,
  fun A h h' => by simpa using hB A h h'⟩
abbrev relMap {𝒜 ℬ 𝒜' ℬ' : InvariantDownwardFamily Γ Y} (hA : ∀ A, 𝒜'.mem A → 𝒜.mem A) (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem A)
    (M : Rep.{0} T Γ) (n : ℕ) : Hrel 𝒜 ℬ M n →ₗ[T] Hrel 𝒜' ℬ' M n := (Mor.ofLe hA hB).fr.map (𝟙 M) n
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
section cmp
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]
def quot {n : ℕ} (γ : Fin (n + 1) → Γ) : Fin n → Γ := fun i => (γ i.castSucc)⁻¹ * γ i.succ
theorem quot_face {n : ℕ} (γ : Fin (n + 2) → Γ) (j : Fin (n + 1)) :
    quot (fun i => γ (j.succ.succAbove i)) = Fin.contractNth j (· * ·) (quot γ) := by
  funext k
  have e : ∀ (a : Fin (n + 1)) (b : Fin (n + 2)), (if (a : ℕ) < j + 1 then (a : ℕ) else a + 1) = b →
      j.succ.succAbove a = b := fun a b h => by
    apply Fin.ext
    rw [← h]
    unfold Fin.succAbove
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> rfl
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [quot]
    rw [e k.castSucc k.castSucc.castSucc (by simp; omega), e k.succ k.castSucc.succ (by simp; omega)]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    simp only [quot]
    rw [e k.castSucc k.castSucc.castSucc (by simp; omega), e k.succ k.succ.succ (by simp; omega),
      show k.castSucc.succ = k.succ.castSucc from rfl, mul_assoc, mul_inv_cancel_left]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [quot]
    rw [e k.castSucc k.succ.castSucc (by simp; omega), e k.succ k.succ.succ (by simp; omega)]
variable (𝒜 : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ)
def homog (n : ℕ) : ((Fin n → Γ) → M.V) →ₗ[T] coch 𝒜.fr InvariantDownwardFamily.emp.fr M n where
  toFun f := ⟨fun y => if 𝒜.fr.mem (Set.range y) then M.ρ (y 0).1 (f (quot fun i => (y i).1)) else 0, fun γ y => by
      simp only [𝒜.fr.smul_iff]
      split_ifs
      · have : quot (fun i => ((γ • y) i).1) = quot fun i => (y i).1 := funext fun i => by simp [quot, mul_assoc]
        rw [this]
        show M.ρ (γ * (y 0).1) _ = _
        rw [map_mul]; rfl
      · simp,
    fun y h => if_neg (h.resolve_right id)⟩
  map_add' f g := Subtype.ext (funext fun y => by by_cases hy : 𝒜.fr.mem (Set.range y) <;> simp [hy])
  map_smul' c f := Subtype.ext (funext fun y => by by_cases hy : 𝒜.fr.mem (Set.range y) <;> simp [hy])
theorem homog_val (n : ℕ) (f : (Fin n → Γ) → M.V) (y) : (homog 𝒜 M n f).1 y =
    if 𝒜.fr.mem (Set.range y) then M.ρ (y 0).1 (f (quot fun i => (y i).1)) else 0 := rfl
theorem homog_d (n : ℕ) (f : (Fin n → Γ) → M.V) :
    dCo _ _ M n (homog 𝒜 M n f) = homog 𝒜 M (n + 1) ((inhomogeneousCochains.d M n).hom f) :=
  Subtype.ext (funext fun y => by
    rw [dCo_val, homog_val]
    split_ifs with hy
    · rw [alternatingFaceSum, Fin.sum_univ_succ, inhomogeneousCochains.d_hom_apply, map_add, map_sum]
      congr 1
      · rw [homog_val, if_pos (𝒜.fr.face y _ hy)]
        have h1 : (y 0).1 * quot (fun i => (y i).1) 0 = (y ((0 : Fin (n + 2)).succAbove 0)).1 := by simp [quot]
        rw [← h1, map_mul]
        simp only [Fin.val_zero, pow_zero, one_smul]
        rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [homog_val, if_pos (𝒜.fr.face y _ hy), quot_face (fun i => (y i).1) j, map_smul, Fin.succ_succAbove_zero,
          ← Int.cast_smul_eq_zsmul T]
        simp
    · rfl)
def groupCochainsToComplex : groupCohomology.inhomogeneousCochains M ⟶ EquivariantCochainComplex 𝒜.fr InvariantDownwardFamily.emp.fr M :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (homog 𝒜 M n)) fun n => by
    simp only [EquivariantCochainComplex, groupCohomology.inhomogeneousCochains, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (homog_d 𝒜 M n))
abbrev toBd (n : ℕ) : groupCohomology M n →ₗ[T] Hrel 𝒜 InvariantDownwardFamily.emp M n := (HomologicalComplex.homologyMap (groupCochainsToComplex 𝒜 M) n).hom
def InteriorCohomology (n : ℕ) : Submodule T (groupCohomology M n) := LinearMap.ker (toBd 𝒜 M n)
abbrev Hcs (n : ℕ) : ModuleCat T := Hrel InvariantDownwardFamily.all 𝒜 M n
abbrev Hbd (n : ℕ) : ModuleCat T := Hrel 𝒜 InvariantDownwardFamily.emp M n
end cmp
section lines
variable {Γ Γ' E V : Type} [Group Γ] [Group Γ'] [Field E] [AddCommGroup V] [Module E V]
theorem rep_inj (σ : Representation E Γ V) (γ : Γ) : Function.Injective (σ γ) :=
  Function.LeftInverse.injective (g := σ γ⁻¹) fun v => by rw [← Module.End.mul_apply, ← map_mul]; simp
def RepresentationLines (_σ : Representation E Γ V) : Type := ℙ E V
instance instMulActionLns (σ : Representation E Γ V) : MulAction Γ (RepresentationLines σ) where
  smul γ x := Projectivization.map (σ γ) (rep_inj σ γ) x
  one_smul x := show Projectivization.map _ _ _ = _ by simp [map_one, Module.End.one_eq_id]; rfl
  mul_smul g g' x := show Projectivization.map _ _ _ = Projectivization.map _ _ (Projectivization.map _ _ _) by
    simp_rw [map_mul, Module.End.mul_eq_comp]
    rw [Projectivization.map_comp]
    rfl
variable {σ : Representation E Γ V}
def RepresentationLines.sub (ℓ : RepresentationLines σ) : Submodule E V := Projectivization.submodule ℓ
def spn (A : Set (RepresentationLines σ)) : Submodule E V := ⨆ ℓ ∈ A, ℓ.sub
theorem RepresentationLines.sub_smul (γ : Γ) (ℓ : RepresentationLines σ) : (γ • ℓ).sub = ℓ.sub.map (σ γ) := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    show (Projectivization.map _ _ (Projectivization.mk E v hv)).submodule = (Projectivization.mk E v hv).submodule.map _
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.map_span,
      Set.image_singleton]
theorem spn_image_smul (γ : Γ) (A : Set (RepresentationLines σ)) : spn ((γ • ·) '' A) = (spn A).map (σ γ) := by
  simp only [spn, iSup_image, Submodule.map_iSup, RepresentationLines.sub_smul]
variable (σ) in
structure InvariantSubspaceFamily where
  mem : Submodule E V → Prop
  down : ∀ W W', W ≤ W' → mem W' → mem W
  inv : ∀ γ W, mem W → mem (W.map (σ γ))
def InvariantSubspaceFamily.spanDownwardFamily (𝒮 : InvariantSubspaceFamily σ) : InvariantDownwardFamily Γ (RepresentationLines σ) where
  mem A := 𝒮.mem (spn A)
  down _ _ h hB := 𝒮.down _ _ (biSup_mono h) hB
  inv γ A h := by rw [spn_image_smul]; exact 𝒮.inv γ _ h
variable (σ) in
def InvariantSubspaceFamily.prop : InvariantSubspaceFamily σ where
  mem W := W ≠ ⊤
  down _ _ h h' e := h' (top_le_iff.1 (e ▸ h))
  inv γ W h e := h (top_le_iff.1 fun v _ => by
    obtain ⟨w, hw, e'⟩ : σ γ v ∈ W.map (σ γ) := e ▸ Submodule.mem_top
    exact rep_inj σ γ e' ▸ hw)
variable (σ) in
def InvariantSubspaceFamily.iso (h : V → V → E) (hh : ∀ γ v w, h v w = 0 → h (σ γ v) (σ γ w) = 0) : InvariantSubspaceFamily σ where
  mem W := ∀ v ∈ W, ∀ w ∈ W, h v w = 0
  down _ _ h' hW v hv w hw := hW v (h' hv) w (h' hw)
  inv γ W hW := by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩; exact hh γ v w (hW v hv w hw)
def InvariantSubspaceFamily.lt (𝒮 : InvariantSubspaceFamily σ) (k : ℕ) : InvariantSubspaceFamily σ where
  mem W := 𝒮.mem W ∧ Module.rank E W < k
  down _ _ h h' := ⟨𝒮.down _ _ h h'.1, (Submodule.rank_mono h).trans_lt h'.2⟩
  inv γ W h := ⟨𝒮.inv γ W h.1, (rank_map_le (σ γ) W).trans_lt h.2⟩
def subspaceFamilyStabilizer (σ : Representation E Γ V) (F : Set (Submodule E V)) : Subgroup Γ where
  carrier := {γ | ∀ W ∈ F, ∀ v, σ γ v ∈ W ↔ v ∈ W}
  one_mem' W _ v := by simp
  mul_mem' {a b} ha hb W hW v := by rw [map_mul, Module.End.mul_apply, ha W hW, hb W hW]
  inv_mem' {a} ha W hW v := by rw [← ha W hW, ← Module.End.mul_apply, ← map_mul]; simp
end lines
section levK
open ArithmeticGroupCohomology (Level Fn transl)
variable {S T 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
theorem transl_map (u : N →ₗ[S] N) (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    transl N t (fun y => u (f y)) g = u (transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def CommutesWithSubgroup {L : Level S 𝒢} (a : L.Act T) (K : Subgroup 𝒢) : Prop :=
  ∀ t, ∀ k ∈ K, MonoidAlgebra.single k 1 * a.op t - a.op t * MonoidAlgebra.single k 1 ∈ L.ideal
variable {L : Level S 𝒢} {a : L.Act T} {K : Subgroup 𝒢}
def FnK (h : CommutesWithSubgroup a K) (κ : Representation S K N) : Submodule T (Fn a N) where
  carrier := {f | ∀ (k : K) g, f.val (g * k) = κ k⁻¹ (f.val g)}
  add_mem' {f f'} hf hf' k g := by
    show f.val _ + f'.val _ = κ k⁻¹ (f.val g + f'.val g)
    rw [hf, hf', map_add]
  zero_mem' k g := (map_zero _).symm
  smul_mem' t f hf k g := by
    have h1 := congrFun (Level.Act.congr N (h t k k.2) f.2) g
    have h2 : transl N (MonoidAlgebra.single (k : 𝒢) (1 : S)) f.val = fun y => κ k⁻¹ (f.val y) :=
      funext fun y => by rw [ArithmeticGroupCohomology.transl_single, one_smul, hf]
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ArithmeticGroupCohomology.transl_single, one_smul] at h1
    exact h1.trans ((congrArg (fun z => transl N (a.op t) z g) h2).trans (transl_map _ _ _ _))
abbrev levelCoefficientRep (h : CommutesWithSubgroup a K) (κ : Representation S K N) (ι : Γ →* 𝒢) : Rep T Γ :=
  Rep.of ((Fn.rho a N ι).subrepresentation (FnK h κ) fun γ f hf k g => by
    show f.val _ = κ k⁻¹ (f.val _)
    rw [← mul_assoc]; exact hf k _)
abbrev levelCohomology (h : CommutesWithSubgroup a K) (κ : Representation S K N) (ι : Γ →* 𝒢) (n : ℕ) : ModuleCat T := groupCohomology (levelCoefficientRep h κ ι) n
end levK
end IntegralDuality
end
end
section
open Topology Filter CategoryTheory
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small IsBox StarHull)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.Top
abbrev Fam (Λ S D N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] : Type := ∀ q, Submodule Λ (AlexanderSpanierCochain₂ S D N q)
section alg
variable {S S' D D' : Type} (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]
def dif (q : ℕ) : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N (q + 1) where
  toFun f σ x := ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f σ fun j => x (i.succAbove j)
  map_add' f g := by funext σ x; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext σ x; simp [Finset.smul_sum, smul_comm c]
variable {Λ}
def cyc (P : Fam Λ S D N) : Fam Λ S D N := fun q => P q ⊓ LinearMap.ker (dif Λ q)
def coboundaryFamily (P : Fam Λ S D N) : Fam Λ S D N
  | 0 => ⊥
  | q + 1 => (P q).map (dif Λ q)
def IsExactFamily (P : Fam Λ S D N) : Prop := ∀ q, cyc P q ≤ coboundaryFamily P q
def IsExactRelative (P Q : Fam Λ S D N) : Prop := ∀ q, ∀ f ∈ P q, dif Λ q f ∈ Q (q + 1) → f ∈ coboundaryFamily P q ⊔ Q q
abbrev FamilyCohomology (P : Fam Λ S D N) (q : ℕ) : Type := cyc P q ⧸ (coboundaryFamily P q).comap (cyc P q).subtype
abbrev hcl {P : Fam Λ S D N} {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ cyc P q) : FamilyCohomology P q := Submodule.Quotient.mk ⟨c, hc⟩
variable (Λ)
def pull (π : S' → S) (q : ℕ) : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S' D N q := LinearMap.funLeft Λ _ π
def pmap (u : S → D' → D) (q : ℕ) : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D' N q where
  toFun f σ x := f σ fun i => u σ (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def prism (u v : S → D' → D) (q : ℕ) : AlexanderSpanierCochain₂ S D N (q + 1) →ₗ[Λ] AlexanderSpanierCochain₂ S D' N q where
  toFun f σ x := ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) • f σ fun j : Fin (q + 2) =>
    if (j : ℕ) ≤ i then u σ (x (i.predAbove j)) else v σ (x (i.predAbove j))
  map_add' f g := by funext σ x; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext σ x; simp [Finset.smul_sum, smul_comm c]
variable {Λ}
def kernelOp {q : ℕ} (φ : S → S' → Module.End Λ N) (f : AlexanderSpanierCochain₂ S' D N q) : AlexanderSpanierCochain₂ S D N q := fun σ x => ∑ᶠ τ, φ σ τ (f τ x)
end alg
section top
variable {S D : Type} (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D]
def van (U : Set (S × D)) : Fam Λ S D N := fun q =>
  { carrier := {f | ∀ p ∈ U, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 x = 0}
    add_mem' := fun ha hb p hp => by
      filter_upwards [ha p hp, hb p hp] with x h h'; simp [h, h']
    zero_mem' := fun p _ => by simp
    smul_mem' := fun c f hf p hp => by
      filter_upwards [hf p hp] with x h; simp [h] }
def cpU (U : Set (S × D)) : Fam Λ S D N := fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ N Cᶜ q
def cellVanishingCochains (V : Set D) : Fam Λ Unit D N := van Λ N {p | p.2 ∈ V}
def cellCompactCochains (V : Set D) : Fam Λ Unit D N := fun q => ⨆ C ∈ {C | IsCompact C ∧ C ⊆ V}, cellVanishingCochains Λ N Cᶜ q
variable (S D) in
def compactSupportCochains₃ (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) := ⨆ C ∈ {C : Set (S × D) | Cpc C}, van Λ N Cᶜ q
variable (S D) in
def compactSupportCocycles (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) :=
  compactSupportCochains₃ S D Λ N q ⊓ (van Λ N (Set.univ : Set (S × D)) (q + 1)).comap (dif Λ q)
variable {Λ N}
structure IsBoxOrientation {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) (I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N) : Prop where
  vanish : ∀ c (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), c ∈ cellVanishingCochains Λ N (Set.univ : Set D) n → I₀ ⟨c, hc⟩ = 0
  eqZeroOfCoboundary : ∀ c (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), c ∈ coboundaryFamily (cellCompactCochains Λ N (Set.univ : Set D)) n → I₀ ⟨c, hc⟩ = 0
  other : ∀ V, IsBox e V → ∀ q, q ≠ n → cyc (cellCompactCochains Λ N V) q ≤ coboundaryFamily (cellCompactCochains Λ N V) q
  inj : ∀ V, IsBox e V → ∀ c (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), c ∈ cellCompactCochains Λ N V n → I₀ ⟨c, hc⟩ = 0 →
    c ∈ coboundaryFamily (cellCompactCochains Λ N V) n
  sur : ∀ V, IsBox e V → ∀ v, ∃ c, ∃ hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n, c ∈ cellCompactCochains Λ N V n ∧ I₀ ⟨c, hc⟩ = v
def fiberIntegral {n : ℕ} (I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N) (c : AlexanderSpanierCochain₂ S D N n) (σ : S) : N :=
  if h : (fun _ : Unit => c σ) ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n then I₀ ⟨_, h⟩ else 0
end top
section grp
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  (ρ : Representation Λ Γ N)
def invt : Fam Λ S D N := fun q =>
  { carrier := {f | ∀ (γ : Γ) σ x, f (γ • σ) (fun i => γ • x i) = ρ γ (f σ x)}
    add_mem' := fun {a b} ha hb γ σ x => by
      show a _ _ + b _ _ = ρ γ (a σ x + b σ x)
      rw [ha γ σ x, hb γ σ x, map_add]
    zero_mem' := fun _ _ _ => (map_zero _).symm
    smul_mem' := fun c f hf γ σ x => by
      show c • f _ _ = ρ γ (c • f σ x)
      rw [hf γ σ x, map_smul] }
def trans (q : ℕ) (γ : Γ) : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q where
  toFun f σ x := ρ γ (f (γ⁻¹ • σ) fun i => γ⁻¹ • x i)
  map_add' _ _ := by funext σ x; simp
  map_smul' _ _ := by funext σ x; simp
def Stab {q : ℕ} (P : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) : Prop := ∀ (γ : Γ), ∀ f ∈ P, trans ρ q γ f ∈ P
def transP {q : ℕ} (P : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (hP : Stab ρ P) (γ : Γ) : P →ₗ[Λ] P :=
  ((trans ρ q γ).comp P.subtype).codRestrict P fun f => hP γ f f.2
def qRep {q : ℕ} (P Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (hP : Stab ρ P) (hQ : Stab ρ Q) : Rep Λ Γ :=
  Rep.of (X := P ⧸ Q.comap P.subtype)
  { toFun := fun γ => Submodule.mapQ _ _ (transP ρ P hP γ) fun f hf => Submodule.mem_comap.2 (hQ γ f.1 hf)
    map_one' := by
      apply Submodule.linearMap_qext; ext f : 1
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Module.End.one_apply]
      congr 1; apply Subtype.ext; funext σ y; simp [transP, trans]
    map_mul' := fun a b => by
      apply Submodule.linearMap_qext; ext f : 1
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Module.End.mul_apply]
      congr 1; apply Subtype.ext; funext σ y; simp [transP, trans, mul_smul] }
structure IsKer (φ : S → S → Module.End Λ N) : Prop where
  inv : ∀ (γ : Γ) σ τ, φ (γ • σ) (γ • τ) * ρ γ = ρ γ * φ σ τ
  row : ∀ σ, {τ | φ σ τ ≠ 0}.Finite
  col : ∀ τ, {σ | φ σ τ ≠ 0}.Finite
variable [TopologicalSpace D]
def neg (U : Set (S × D)) : Fam Λ S D N := fun q => invt ρ q ⊓ van Λ N U q
def cpt (O : Set (S × D)) : Fam Λ S D N := fun q => ⨆ C ∈ {C | Cpc C ∧ C ⊆ O}, neg ρ (sat Γ C)ᶜ q
variable (S) in
def finRho : Representation Λ Γ (S →₀ N) where
  toFun γ := Finsupp.lmapDomain N Λ (γ • ·) ∘ₗ Finsupp.mapRange.linearMap (ρ γ)
  map_one' := by ext σ v τ; simp
  map_mul' a b := by ext σ v τ; simp [mul_smul]
end grp
end IntegralDuality.Top
namespace IntegralDuality
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
structure HoroballGeometricDatum (S : Type) [MulAction Γ S] (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) : Type 1 where
  D : Type
  [top : TopologicalSpace D]
  [act : MulAction Γ D]
  nice : Nice S D Γ n
  ne : Nonempty Y
  ht : Y → S → D → ℝ
  pos : ∀ ℓ σ x, 0 < ht ℓ σ x
  cont : ∀ ℓ σ, Continuous (ht ℓ σ)
  inv : ∀ (γ : Γ) ℓ σ x, ht (γ • ℓ) (γ • σ) (γ • x) = ht ℓ σ x
  locallyFiniteHeight : ∀ σ (C : Set D), IsCompact C → {ℓ | ∃ x ∈ C, ht ℓ σ x < 1}.Finite
  small : ∀ σ x, 𝒮.mem {ℓ | ht ℓ σ x < 1}
  meet : ∀ σ (ε : ℝ), 0 < ε → ∀ A : Finset Y, 𝒮.mem A → ∃ x, ∀ ℓ ∈ A, ht ℓ σ x < ε
  conv : ∀ σ (ε : ℝ), 0 < ε → ∀ A : Finset Y, A.Nonempty → 𝒮.mem A → ∀ C : Set D, IsCompact C →
    C ⊆ {x | ∀ ℓ ∈ A, ht ℓ σ x < ε} → StarHull {x | ∀ ℓ ∈ A, ht ℓ σ x < ε} C
  core : ∀ ε : ℝ, 0 < ε → ∃ C : Set (S × D), Cpc C ∧ ∀ σ x, (∀ ℓ, ε ≤ ht ℓ σ x) → (σ, x) ∈ sat Γ C
attribute [instance] HoroballGeometricDatum.top HoroballGeometricDatum.act
variable {S : Type} [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n)
def HoroballGeometricDatum.Bd {Λ : Type} [Zero Λ] (φ : S → S → Λ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ σ τ, φ σ τ ≠ 0 → ∀ ℓ x, X.ht ℓ τ x ≤ c * X.ht ℓ σ x
def HoroballGeometricDatum.thin (ε : ℝ) : Set (S × X.D) := {p | ∃ ℓ, X.ht ℓ p.1 p.2 < ε}
variable {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N)
def Top.relativeEquivariantCochains (S D' : Type) [MulAction Γ S] [MulAction Γ D'] (𝒮 : InvariantDownwardFamily Γ Y) : Top.Fam Λ S (D' × Y) N := fun q =>
  Top.invt ρ q ⊓
  { carrier := {f | ∀ σ y, 𝒮.mem (Set.range fun i => (y i).2) → f σ y = 0}
    add_mem' := fun {a b} ha hb σ y h => by
      show a σ y + b σ y = 0
      rw [ha σ y h, hb σ y h, add_zero]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c f hf σ y h => by
      show c • f σ y = 0
      rw [hf σ y h, smul_zero] }
def HoroballGeometricDatum.negL (ε : ℝ) : Top.Fam Λ S (X.D × Y) N := fun q => Top.invt ρ q ⊓
  { carrier := {f | ∀ σ (ℓ : Fin (q + 1) → Y) x, (∀ i, X.ht (ℓ i) σ x < ε) →
      ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), f σ (fun i => (z i, ℓ i)) = 0}
    add_mem' := fun ha hb σ ℓ x h => by
      filter_upwards [ha σ ℓ x h, hb σ ℓ x h] with z h1 h2; simp [h1, h2]
    zero_mem' := fun _ _ _ _ => by simp
    smul_mem' := fun c f hf σ ℓ x h => by
      filter_upwards [hf σ ℓ x h] with z h1; simp [h1] }
end IntegralDuality
end
end
section
open Topology Filter CategoryTheory
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small IsBox StarHull)
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.Top
def Alg : Prop := ∀ (S S' D D' Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N],
  (∀ q (f : AlexanderSpanierCochain₂ S D N q), dif Λ (q + 1) (dif Λ q f) = 0) ∧
  (∀ (π : S' → S) q (f : AlexanderSpanierCochain₂ S D N q), dif Λ q (pull Λ π q f) = pull Λ π (q + 1) (dif Λ q f)) ∧
  (∀ (u : S → D' → D) q (f : AlexanderSpanierCochain₂ S D N q), dif Λ q (pmap Λ u q f) = pmap Λ u (q + 1) (dif Λ q f)) ∧
  (∀ (u v : S → D' → D) q (f : AlexanderSpanierCochain₂ S D N (q + 1)),
    pmap Λ v (q + 1) f - pmap Λ u (q + 1) f = dif Λ q (prism Λ u v q f) + prism Λ u v (q + 1) (dif Λ (q + 1) f)) ∧
  (∀ (u v : S → D' → D) (f : AlexanderSpanierCochain₂ S D N 0), pmap Λ v 0 f - pmap Λ u 0 f = prism Λ u v 0 (dif Λ 0 f)) ∧
  (∀ (φ : S → S' → Module.End Λ N) q (f : AlexanderSpanierCochain₂ S' D N q), (∀ σ, {τ | φ σ τ ≠ 0}.Finite) →
    dif Λ q (kernelOp φ f) = kernelOp φ (dif Λ q f)) ∧
  ∀ P Q R : Fam Λ S D N, (∀ q, Q q ≤ P q) → (∀ q, R q ≤ Q q) → (∀ q, (P q).map (dif Λ q) ≤ P (q + 1)) →
    (∀ q, (Q q).map (dif Λ q) ≤ Q (q + 1)) → (∀ q, (R q).map (dif Λ q) ≤ R (q + 1)) →
    (IsExactRelative P Q → IsExactRelative Q R → IsExactRelative P R) ∧ (IsExactRelative P Q → IsExactRelative P R → IsExactRelative Q R)
def Acyc : Prop := ∀ (S D Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] (U : Set (S × D)), IsFibrewiseOpen U → (∀ σ, ∃ x, (σ, x) ∈ U) →
  (∀ σ (C : Set D), IsCompact C → C ⊆ {x | (σ, x) ∈ U} → StarHull {x | (σ, x) ∈ U} C) → IsExactFamily (van Λ N U)
def Eqv : Prop := ∀ (S D Λ N Γ : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] [ContinuousConstSMul Γ D] (ρ : Representation Λ Γ N) (s : S × D → Γ) (U : Set (S × D)),
  IsSec Γ s → IsInvariantOpen Γ U → IsExactFamily (van Λ N U) → IsExactFamily (neg ρ U)
def Box : Prop := ∀ (D Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] (n : ℕ)
  (e : D ≃ₜ (Fin n → ℝ)), ∃ I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N, IsBoxOrientation e I₀ ∧
  (∀ (u : Module.End Λ N) c c' (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hc' : c' ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), (∀ σ x, c' σ x = u (c σ x)) → I₀ ⟨c', hc'⟩ = u (I₀ ⟨c, hc⟩)) ∧
  ∀ h ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ 2), ∀ c c' (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hc' : c' ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), c' = pmap Λ (fun _ x => h x) n c → I₀ ⟨c', hc'⟩ = I₀ ⟨c, hc⟩
def Fib : Prop := ∀ (S D Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] (n : ℕ)
  (e : D ≃ₜ (Fin n → ℝ)) (I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N), IsBoxOrientation e I₀ →
  (∀ q, q ≠ n → cyc (compactSupportCochains₃ S D Λ N) q ≤ coboundaryFamily (compactSupportCochains₃ S D Λ N) q) ∧
  (∀ c ∈ cyc (compactSupportCochains₃ S D Λ N) n, (∀ σ, fiberIntegral I₀ c σ = 0) → c ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) n) ∧
  (∀ σ v, ∃ c ∈ cyc (compactSupportCochains₃ S D Λ N) n, fiberIntegral I₀ c σ = v ∧ ∀ σ', σ' ≠ σ → c σ' = 0) ∧
  ∀ c ∈ cyc (compactSupportCochains₃ S D Λ N) n, {σ | fiberIntegral I₀ c σ ≠ 0}.Finite
def HcTop : Prop := ∀ (S D Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] (n : ℕ),
  Nonempty (D ≃ₜ (Fin n → ℝ)) → ∀ U : Set (S × D), IsFibrewiseOpen U → ∀ q, n < q → cyc (cpU Λ N U) q ≤ coboundaryFamily (cpU Λ N U) q
def CompactCochainAveraging : Prop := ∀ (S D Λ N Γ : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] (ρ : Representation Λ Γ N) (n : ℕ), Nice S D Γ n →
  ∃ av : ∀ q, AlexanderSpanierCochain₂ S D N q → AlexanderSpanierCochain₂ S D N q, ∀ q,
    (∀ c ∈ compactSupportCochains₃ S D Λ N q, ∀ c' ∈ compactSupportCochains₃ S D Λ N q, av q (c + c') - av q c - av q c' ∈ neg ρ Set.univ q) ∧
    (∀ (x : Λ), ∀ c ∈ compactSupportCochains₃ S D Λ N q, av q (x • c) - x • av q c ∈ neg ρ Set.univ q) ∧
    (∀ c ∈ compactSupportCochains₃ S D Λ N q, av q c ∈ cpt ρ Set.univ q) ∧
    (∀ c ∈ compactSupportCochains₃ S D Λ N q, ∀ γ, av q (trans ρ q γ c) - av q c ∈ neg ρ Set.univ q) ∧
    (∀ c ∈ compactSupportCochains₃ S D Λ N q, av q c ∈ neg ρ Set.univ q ↔
      c ∈ (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = trans ρ q γ c' - c'}) ⊔ van Λ N Set.univ q) ∧
    (∀ f ∈ cpt ρ Set.univ q, ∃ c ∈ compactSupportCochains₃ S D Λ N q, av q c - f ∈ neg ρ Set.univ q) ∧
    (∀ c ∈ compactSupportCochains₃ S D Λ N q, av (q + 1) (dif Λ q c) - dif Λ q (av q c) ∈ neg ρ Set.univ (q + 1)) ∧
    (∀ φ : S → S → Module.End Λ N, IsKer ρ φ → ∀ c ∈ compactSupportCochains₃ S D Λ N q, av q (kernelOp φ c) - kernelOp φ (av q c) ∈ neg ρ Set.univ q)
def CompactCochainAcyclicity : Prop := ∀ (S D Λ N Γ : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] (ρ : Representation Λ Γ N) (n : ℕ), Nice S D Γ n → ∀ q,
  ∃ (hP : Stab ρ (compactSupportCochains₃ S D Λ N q)) (hQ : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) (hZ : Stab ρ (compactSupportCocycles S D Λ N q)),
    (∀ i, 0 < i → Subsingleton (groupHomology (qRep ρ _ _ hP hQ) i)) ∧
    (n ≤ q → ∀ i, 0 < i → Subsingleton (groupHomology (qRep ρ _ _ hZ hQ) i))
def IsFinsuppKernelMap {S Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [Group Γ] [MulAction Γ S] {ρ : Representation Λ Γ N}
    (φ : S → S → Module.End Λ N) (F : Rep.of (finRho S ρ) ⟶ Rep.of (finRho S ρ)) : Prop :=
  ∀ τ v σ, (F.hom (Finsupp.single τ v) : S →₀ N) σ = φ σ τ v
def IsFunctionKernelMap {S Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [Group Γ] [MulAction Γ S] {ρ : Representation Λ Γ N}
    (φ : S → S → Module.End Λ N) (G : funRep S (Rep.of ρ) ⟶ funRep S (Rep.of ρ)) : Prop :=
  ∀ (f : S → N) σ, (G.hom f : S → N) σ = ∑ᶠ τ, φ σ τ (f τ)
def PoincareDualityHomology : Prop := ∀ (S D Λ N Γ : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] (ρ : Representation Λ Γ N) (n : ℕ), Nice S D Γ n → ∀ r,
  (n < r → Subsingleton (groupHomology (Rep.of (finRho S ρ)) r) ∧ Subsingleton (FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) r)) ∧
  (r ≤ n → ∃ e : groupHomology (Rep.of (finRho S ρ)) r ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) (n - r),
    ∀ φ F, IsKer ρ φ → IsFinsuppKernelMap φ F → ∀ x c c' (hc : c ∈ cyc (cpt ρ Set.univ) (n - r)) (hc' : c' ∈ cyc (cpt ρ Set.univ) (n - r)),
      c' = kernelOp φ c → e x = hcl hc → e (groupHomology.map (MonoidHom.id Γ) F r x) = hcl hc')
def ForallGeometricData (P : ∀ (Γ Y S Λ N : Type) [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ), HoroballGeometricDatum S 𝒮 n → Representation Λ Γ N → Prop) : Prop :=
  ∀ (Γ Y S Λ N : Type) [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
    (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (X : HoroballGeometricDatum S 𝒮 n) (ρ : Representation Λ Γ N), P Γ Y S Λ N 𝒮 n X ρ
def NvA : Prop := ForallGeometricData fun _ _ S _ _ _ _ _ _ _ _ 𝒮 _ X ρ => ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  IsExactRelative (X.negL ρ ε) (relativeEquivariantCochains ρ S X.D 𝒮)
def NvB : Prop := ForallGeometricData fun _ Y _ Λ _ _ _ _ _ _ _ _ _ X ρ => ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ q,
  (∀ c ∈ neg ρ (X.thin ε) q, pmap Λ (fun _ (y : X.D × Y) => y.1) q c ∈ X.negL ρ ε q) ∧
  (∀ f ∈ cyc (X.negL ρ ε) q, ∃ c ∈ cyc (neg ρ (X.thin ε)) q,
    f - pmap Λ (fun _ (y : X.D × Y) => y.1) q c ∈ coboundaryFamily (X.negL ρ ε) q) ∧
  ∀ c ∈ cyc (neg ρ (X.thin ε)) q, pmap Λ (fun _ (y : X.D × Y) => y.1) q c ∈ coboundaryFamily (X.negL ρ ε) q →
    c ∈ coboundaryFamily (neg ρ (X.thin ε)) q
def NvC : Prop := ForallGeometricData fun _ _ S Λ _ _ _ _ _ _ _ 𝒮 _ X ρ => ∀ q,
  ∃ e : FamilyCohomology (relativeEquivariantCochains ρ S X.D 𝒮) q ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × X.D))) q, ∀ φ, IsKer ρ φ → X.Bd φ →
    ∀ f f' c c' (hf : f ∈ cyc (relativeEquivariantCochains ρ S X.D 𝒮) q) (hf' : f' ∈ cyc (relativeEquivariantCochains ρ S X.D 𝒮) q)
      (hc : c ∈ cyc (cpt ρ Set.univ) q) (hc' : c' ∈ cyc (cpt ρ Set.univ) q), f' = kernelOp φ f → c' = kernelOp φ c →
      e (hcl hf) = hcl hc → e (hcl hf') = hcl hc'
def KernelPreservesSupports : Prop := ForallGeometricData fun _ _ S _ _ _ _ _ _ _ _ 𝒮 _ X ρ => ∀ φ, IsKer ρ φ → ∀ q,
  (∀ f ∈ cyc (relativeEquivariantCochains ρ S X.D 𝒮) q, kernelOp φ f ∈ cyc (relativeEquivariantCochains ρ S X.D 𝒮) q) ∧
  ∀ c ∈ cyc (cpt ρ (Set.univ : Set (S × X.D))) q, kernelOp φ c ∈ cyc (cpt ρ (Set.univ : Set (S × X.D))) q
def RelativeCohomologyComparison : Prop := ForallGeometricData fun _ _ S Λ _ _ _ _ _ _ _ 𝒮 _ X ρ => ∀ q,
  ∃ e : FamilyCohomology (relativeEquivariantCochains ρ S X.D 𝒮) q ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of ρ)) q, ∀ φ G, IsKer ρ φ → IsFunctionKernelMap φ G →
    ∀ f f' (hf : f ∈ cyc (relativeEquivariantCochains ρ S X.D 𝒮) q) (hf' : f' ∈ cyc (relativeEquivariantCochains ρ S X.D 𝒮) q), f' = kernelOp φ f →
      e (hcl hf') = (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr.map G q (e (hcl hf))
def Dual : Prop := ForallGeometricData fun Γ _ S Λ _ _ _ _ _ _ _ 𝒮 n X ρ => ∀ r,
  (n < r → Subsingleton (groupHomology (Rep.of (finRho S ρ)) r) ∧ Subsingleton (Hcs 𝒮 (funRep S (Rep.of ρ)) r)) ∧
  (r ≤ n → ∃ e : groupHomology (Rep.of (finRho S ρ)) r ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of ρ)) (n - r),
    ∀ φ F G, IsKer ρ φ → X.Bd φ → IsFinsuppKernelMap φ F → IsFunctionKernelMap φ G → ∀ x, e (groupHomology.map (MonoidHom.id Γ) F r x) =
      (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr.map G (n - r) (e x))
end IntegralDuality.Top
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace CompactSupportChains
open IntegralDuality.Top

variable {D : Type} [TopologicalSpace D] {A B : Type} [AddCommGroup A] [AddCommGroup B]

def signedFaceSum (q : ℕ) (f : AlexanderSpanierCochain₂ Unit D A q) : AlexanderSpanierCochain₂ Unit D A (q + 1) :=
  fun σ x => ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • f σ fun j => x (i.succAbove j)

def HasCompactSupportIn (V : Set D) (q : ℕ) (f : AlexanderSpanierCochain₂ Unit D A q) : Prop :=
  ∃ C, IsCompact C ∧ C ⊆ V ∧ ∀ y ∈ Cᶜ, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f () x = 0

def IsCompactCoboundary (V : Set D) : ∀ q : ℕ, AlexanderSpanierCochain₂ Unit D A q → Prop
  | 0, f => f = 0
  | q + 1, f => ∃ b, HasCompactSupportIn V q b ∧ signedFaceSum q b = f

def IsCompactCocycle (V : Set D) (q : ℕ) (f : AlexanderSpanierCochain₂ Unit D A q) : Prop := HasCompactSupportIn V q f ∧ signedFaceSum q f = 0

def cochainCoefficientMap (φ : A →+ B) {q : ℕ} (f : AlexanderSpanierCochain₂ Unit D A q) : AlexanderSpanierCochain₂ Unit D B q := fun σ x => φ (f σ x)

theorem ring_dif_eq_signedFaceSum {Λ : Type} [CommRing Λ] (q : ℕ) (f : AlexanderSpanierCochain₂ Unit D Λ q) : ArithmeticGroupCohomology.Top.dif q f = signedFaceSum q f := by
  funext σ x
  simp only [ArithmeticGroupCohomology.Top.dif, LinearMap.coe_mk, AddHom.coe_mk, signedFaceSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul]; push_cast; ring

theorem module_dif_eq_signedFaceSum (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (q : ℕ) (f : AlexanderSpanierCochain₂ Unit D N q) :
    dif Λ q f = signedFaceSum q f := by
  funext σ x
  simp only [dif, LinearMap.coe_mk, AddHom.coe_mk, signedFaceSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul Λ]; push_cast; rfl

theorem ring_mem_compact_iff {Λ : Type} [CommRing Λ] {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} :
    f ∈ ArithmeticGroupCohomology.Top.compactSupportCochains Λ V q ↔ HasCompactSupportIn V q f := by
  rw [ArithmeticGroupCohomology.Top.SmallZeroCochains.mem_compactSupportCochains₂]; simp only [ArithmeticGroupCohomology.Top.SmallZeroCochains.mem_locallyZeroCochains]; rfl

theorem eventually_eq_zero_compl_anti {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D A q} {C C' : Set D} (h : C ⊆ C')
    (hf : ∀ y ∈ Cᶜ, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f () x = 0) :
    ∀ y ∈ C'ᶜ, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f () x = 0 :=
  fun y hy => hf y fun h' => hy (h h')

theorem module_mem_compact_iff (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {V : Set D} {q : ℕ}
    {f : AlexanderSpanierCochain₂ Unit D N q} : f ∈ cellCompactCochains Λ N V q ↔ HasCompactSupportIn V q f := by
  let W : Submodule Λ (AlexanderSpanierCochain₂ Unit D N q) :=
    { carrier := {f | HasCompactSupportIn V q f}
      add_mem' := by
        rintro f g ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩
        refine ⟨C ∪ C', h1.union h1', Set.union_subset h2 h2', fun y hy => ?_⟩
        filter_upwards [eventually_eq_zero_compl_anti Set.subset_union_left h3 y hy, eventually_eq_zero_compl_anti Set.subset_union_right h3' y hy]
          with x a b
        simp [a, b]
      zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, fun _ _ => by simp⟩
      smul_mem' := by
        rintro c f ⟨C, h1, h2, h3⟩
        exact ⟨C, h1, h2, fun y hy => by filter_upwards [h3 y hy] with x a; simp [a]⟩ }
  constructor
  · intro h
    have hle : cellCompactCochains Λ N V q ≤ W := iSup₂_le fun C hC f hf => ⟨C, hC.1, hC.2, fun y hy => hf ((), y) hy⟩
    exact hle h
  · rintro ⟨C, h1, h2, h3⟩
    exact (le_iSup₂ (f := fun C (_ : C ∈ {C | IsCompact C ∧ C ⊆ V}) => cellVanishingCochains Λ N Cᶜ q) C ⟨h1, h2⟩)
      (fun p hp => h3 p.2 hp)

theorem ring_mem_coboundary_iff {Λ : Type} [CommRing Λ] {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} :
    f ∈ ArithmeticGroupCohomology.Top.coboundaryFamily₂ (ArithmeticGroupCohomology.Top.compactSupportCochains Λ V) q ↔ IsCompactCoboundary V q f := by
  cases q with
  | zero => exact Submodule.mem_bot Λ
  | succ q =>
    simp only [ArithmeticGroupCohomology.Top.coboundaryFamily₂, Submodule.mem_map, IsCompactCoboundary, ring_mem_compact_iff, ring_dif_eq_signedFaceSum]

theorem module_mem_coboundary_iff (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {V : Set D} {q : ℕ}
    {f : AlexanderSpanierCochain₂ Unit D N q} : f ∈ coboundaryFamily (cellCompactCochains Λ N V) q ↔ IsCompactCoboundary V q f := by
  cases q with
  | zero => exact Submodule.mem_bot Λ
  | succ q =>
    simp only [coboundaryFamily, Submodule.mem_map, IsCompactCoboundary, module_mem_compact_iff, module_dif_eq_signedFaceSum]

theorem ring_mem_cocycle_iff {Λ : Type} [CommRing Λ] {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} :
    f ∈ ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains Λ V) q ↔ IsCompactCocycle V q f := by
  simp only [ArithmeticGroupCohomology.Top.cyc, Submodule.mem_inf, LinearMap.mem_ker, ring_mem_compact_iff, ring_dif_eq_signedFaceSum, IsCompactCocycle]

theorem module_mem_cocycle_iff (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {V : Set D} {q : ℕ}
    {f : AlexanderSpanierCochain₂ Unit D N q} : f ∈ cyc (cellCompactCochains Λ N V) q ↔ IsCompactCocycle V q f := by
  simp only [cyc, Submodule.mem_inf, LinearMap.mem_ker, module_mem_compact_iff, module_dif_eq_signedFaceSum, IsCompactCocycle]

theorem signedFaceSum_cm (φ : A →+ B) (q : ℕ) (f : AlexanderSpanierCochain₂ Unit D A q) : signedFaceSum q (cochainCoefficientMap φ f) = cochainCoefficientMap φ (signedFaceSum q f) := by
  funext σ x; simp [signedFaceSum, cochainCoefficientMap, map_sum, map_zsmul]

theorem kSup_cmap (φ : A →+ B) {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D A q} (h : HasCompactSupportIn V q f) : HasCompactSupportIn V q (cochainCoefficientMap φ f) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, h2, fun y hy => by filter_upwards [h3 y hy] with x a; simp [cochainCoefficientMap, a]⟩

theorem isCompactCoboundary_cochainCoefficientMap (φ : A →+ B) {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D A q} (h : IsCompactCoboundary V q f) : IsCompactCoboundary V q (cochainCoefficientMap φ f) := by
  cases q with
  | zero => show cochainCoefficientMap φ f = 0; rw [show f = 0 from h]; funext σ x; simp [cochainCoefficientMap]
  | succ q =>
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨cochainCoefficientMap φ b, kSup_cmap φ hb, signedFaceSum_cm φ q b⟩

theorem kCyc_cmap (φ : A →+ B) {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D A q} (h : IsCompactCocycle V q f) : IsCompactCocycle V q (cochainCoefficientMap φ f) := by
  refine ⟨kSup_cmap φ h.1, ?_⟩
  rw [signedFaceSum_cm, h.2]; funext σ x; simp [cochainCoefficientMap]

theorem hasCompactSupportIn_mono {V W : Set D} (hVW : V ⊆ W) {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D A q} (h : HasCompactSupportIn V q f) : HasCompactSupportIn W q f := by
  obtain ⟨C, h1, h2, h3⟩ := h; exact ⟨C, h1, h2.trans hVW, h3⟩

theorem isCompactCoboundary_mono {V W : Set D} (hVW : V ⊆ W) {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D A q} (h : IsCompactCoboundary V q f) : IsCompactCoboundary W q f := by
  cases q with
  | zero => exact h
  | succ q => obtain ⟨b, hb, rfl⟩ := h; exact ⟨b, hasCompactSupportIn_mono hVW hb, rfl⟩

theorem cm_cm {C : Type} [AddCommGroup C] (φ : A →+ B) (ψ : B →+ C) {q : ℕ} (f : AlexanderSpanierCochain₂ Unit D A q) :
    cochainCoefficientMap ψ (cochainCoefficientMap φ f) = cochainCoefficientMap (ψ.comp φ) f := rfl

end CompactSupportChains
end IntegralDuality
end
end
