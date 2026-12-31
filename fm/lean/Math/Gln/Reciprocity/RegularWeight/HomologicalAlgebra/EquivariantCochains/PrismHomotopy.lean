import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.PrismHomotopyIdentity
variable {D D' N : Type} [AddCommGroup N]
def fixFirstEntry {n : ℕ} (a : D) (g : (Fin (n + 1) → D) → N) : (Fin n → D) → N := fun y => g (Fin.cons a y)
def tuplePullback {n : ℕ} (u : D' → D) (g : (Fin n → D) → N) : (Fin n → D') → N := fun x => g fun i => u (x i)
def prism (u v : D' → D) (n : ℕ) (g : (Fin (n + 1) → D) → N) : (Fin n → D') → N :=
  fun x => ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • g fun j =>
    if (j : ℕ) ≤ i then u (x (i.predAbove j)) else v (x (i.predAbove j))

theorem alternatingSum_cons₂ (n : ℕ) (g : (Fin (n + 1) → D) → N) (a : D) (y : Fin (n + 1) → D) :
    alternatingFaceSum (n + 1) g (Fin.cons a y) = g y - alternatingFaceSum n (fixFirstEntry a g) y := alternatingFaceSum_cons n g a y

theorem fixFirstEntry_alternatingSum (n : ℕ) (g : (Fin (n + 1) → D) → N) (a : D) :
    fixFirstEntry a (alternatingFaceSum (n + 1) g) = g - alternatingFaceSum n (fixFirstEntry a g) := by
  funext y; exact alternatingFaceSum_cons n g a y

theorem alternatingSum_zero (n : ℕ) : alternatingFaceSum n (0 : (Fin n → D) → N) = 0 := by
  funext x; simp [alternatingFaceSum]

theorem alternatingSum_nil₂ (k : (Fin 0 → D) → N) (w : Fin 1 → D) (z : Fin 0 → D) : alternatingFaceSum 0 k w = k z := by
  have h : ∀ y : Fin 0 → D, k y = k z := fun y => by rw [Subsingleton.elim y z]
  simp only [alternatingFaceSum, Finset.univ_unique, Finset.sum_singleton]
  simp
  exact h _

theorem altS_pullF (n : ℕ) (u : D' → D) (g : (Fin n → D) → N) : alternatingFaceSum n (tuplePullback u g) = tuplePullback u (alternatingFaceSum n g) := rfl

theorem tuplePullback_cons₂ {n : ℕ} (u : D' → D) (g : (Fin (n + 1) → D) → N) (a : D') (y : Fin n → D') :
    tuplePullback u g (Fin.cons a y) = g (Fin.cons (u a) fun i => u (y i)) := by
  unfold tuplePullback
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem prism_cons₂ (u v : D' → D) (n : ℕ) (g : (Fin (n + 2) → D) → N) (a : D') (y : Fin n → D') :
    prism u v (n + 1) g (Fin.cons a y) =
      g (Fin.cons (u a) (Fin.cons (v a) fun i => v (y i))) - prism u v n (fixFirstEntry (u a) g) y := by
  unfold prism fixFirstEntry
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun j : Fin (n + 2) => if (j : ℕ) ≤ (i.succ : Fin (n + 1)) then
          u ((Fin.cons a y : Fin (n + 1) → D') (i.succ.predAbove j))
        else v ((Fin.cons a y : Fin (n + 1) → D') (i.succ.predAbove j))) =
        Fin.cons (u a) fun j : Fin (n + 1) => if (j : ℕ) ≤ i then u (y (i.predAbove j))
          else v (y (i.predAbove j)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have e : i.succ.predAbove 0 = 0 := by
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]; rfl
        simp [e]
      · simp [Fin.succ_predAbove_succ]
    rw [h]; simp [pow_succ]

theorem prism_zero₂ (u v : D' → D) (g : (Fin 1 → D) → N) : prism u v 0 g = 0 := by
  funext x; simp [prism]

theorem prism_sub₂ (u v : D' → D) (n : ℕ) (g k : (Fin (n + 1) → D) → N) :
    prism u v n (g - k) = prism u v n g - prism u v n k := by
  funext x; simp [prism, smul_sub, Finset.sum_sub_distrib]

theorem homotopy (u v : D' → D) (n : ℕ) (g : (Fin (n + 1) → D) → N) :
    tuplePullback v g - tuplePullback u g = alternatingFaceSum n (prism u v n g) + prism u v (n + 1) (alternatingFaceSum (n + 1) g) := by
  induction n with
  | zero =>
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    rw [Pi.sub_apply, Pi.add_apply, prism_zero₂, alternatingSum_zero, tuplePullback_cons₂, tuplePullback_cons₂, prism_cons₂, prism_zero₂,
      alternatingSum_cons₂ 0 g (u a), alternatingSum_nil₂ _ _ fun i => u (y i)]
    simp only [Pi.zero_apply]
    abel
  | succ m ih =>
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hA : fixFirstEntry a (prism u v (m + 1) g) = tuplePullback v (fixFirstEntry (v a) (fixFirstEntry (u a) g)) - prism u v m (fixFirstEntry (u a) g) := by
      funext z
      simp only [fixFirstEntry, Pi.sub_apply]
      rw [prism_cons₂]
      rfl
    have hI := congrFun (ih (fixFirstEntry (u a) g)) y
    simp only [Pi.sub_apply, Pi.add_apply] at hI
    generalize hk : fixFirstEntry (u a) g = k at hI hA
    have h1 : tuplePullback v k y = k fun i => v (y i) := rfl
    have h2 : tuplePullback u k y = g (Fin.cons (u a) fun i => u (y i)) := by rw [← hk]; rfl
    have h3 : tuplePullback v (alternatingFaceSum m (fixFirstEntry (v a) k)) y = alternatingFaceSum m (fixFirstEntry (v a) k) fun i => v (y i) := rfl
    rw [h1, h2] at hI
    rw [Pi.sub_apply, Pi.add_apply, tuplePullback_cons₂, tuplePullback_cons₂, alternatingSum_cons₂ m _ a y, hA, alternatingFaceSum_sub, altS_pullF, Pi.sub_apply, h3,
      prism_cons₂ u v (m + 1) (alternatingFaceSum (m + 2) g) a y, fixFirstEntry_alternatingSum, hk, prism_sub₂, Pi.sub_apply, alternatingSum_cons₂ (m + 1) g (u a), hk,
      alternatingSum_cons₂ m k (v a)]
    rw [← sub_eq_zero] at hI ⊢
    rw [← hI]
    abel
end IntegralDuality.PrismHomotopyIdentity
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.PrismCochainHomotopy
open IntegralDuality.PrismHomotopyIdentity
variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]

def mixedTuple {n : ℕ} (u v : Y' → Y) (i : Fin n) (x : Fin n → Y') : Fin (n + 1) → Y :=
  fun j => if (j : ℕ) ≤ i then u (x (i.predAbove j)) else v (x (i.predAbove j))

theorem prism_eq_alternating_sum {N : Type} [AddCommGroup N] (u v : Y' → Y) (n : ℕ) (g : (Fin (n + 1) → Y) → N) (x : Fin n → Y') :
    prism u v n g x = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • g (mixedTuple u v i x) := rfl

theorem mix_range {n : ℕ} (u v : Y' → Y) (i : Fin n) (x : Fin n → Y') :
    Set.range (mixedTuple u v i x) ⊆ u '' Set.range x ∪ v '' Set.range x := by
  rintro _ ⟨j, rfl⟩
  unfold mixedTuple
  split_ifs
  · exact Or.inl ⟨_, ⟨_, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, ⟨_, rfl⟩, rfl⟩

theorem mix_smul {n : ℕ} (φ : Γ' →* Γ) (u v : Y' → Y) (hu : ∀ γ y, u (γ • y) = φ γ • u y)
    (hv : ∀ γ y, v (γ • y) = φ γ • v y) (γ : Γ') (i : Fin n) (x : Fin n → Y') :
    mixedTuple u v i (γ • x) = φ γ • mixedTuple u v i x := by
  funext j
  by_cases h : (j : ℕ) ≤ i <;> simp [mixedTuple, h, hu, hv]

variable {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'} {M : Rep.{0} T Γ} {M' : Rep.{0} T Γ'}

def prismC (m m' : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (hφ : m'.φ = m.φ)
    (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem (m.ψ '' A ∪ m'.ψ '' A)) (n : ℕ) (f : coch 𝒜 ℬ M (n + 1)) :
    coch 𝒜' ℬ' M' n :=
  ⟨fun y => if 𝒜'.mem (Set.range y) then u.hom (prism m.ψ m'.ψ (n + 1) f.1 y) else 0, fun γ y => by
    simp only [𝒜'.smul_iff]
    split_ifs
    · have e : ∀ i, mixedTuple m.ψ m'.ψ i (γ • y) = m.φ γ • mixedTuple m.ψ m'.ψ i y := fun i =>
        mix_smul m.φ _ _ m.eqv (fun g z => by rw [m'.eqv, hφ]) γ i y
      simp only [prism_eq_alternating_sum, map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e, f.2.1]
      exact congrArg _ (Rep.hom_comm_apply u γ _)
    · simp,
   fun y h => by
    by_cases hy : 𝒜'.mem (Set.range y)
    · refine (if_pos hy).trans ?_
      rw [prism_eq_alternating_sum, Finset.sum_eq_zero, map_zero]
      intro i _
      rw [f.2.2 _ (Or.inr (ℬ.down _ _ (mix_range m.ψ m'.ψ i y) (hB _ hy (h.resolve_left (not_not.2 hy))))),
        smul_zero]
    · exact if_neg hy⟩

theorem prismC_val (m m' : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (hφ : m'.φ = m.φ)
    (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem (m.ψ '' A ∪ m'.ψ '' A)) (n : ℕ) (f : coch 𝒜 ℬ M (n + 1)) (y) :
    (prismC m m' u hφ hB n f).1 y = if 𝒜'.mem (Set.range y) then u.hom (prism m.ψ m'.ψ (n + 1) f.1 y) else 0 := rfl

theorem diff (m m' : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (u' : Rep.res m'.φ M ⟶ M')
    (hu : ∀ v : M.V, u'.hom v = u.hom v) (hA : ∀ A, 𝒜'.mem A → 𝒜.mem (m.ψ '' A ∪ m'.ψ '' A))
    (n : ℕ) (f : coch 𝒜 ℬ M n) (hf : dCo 𝒜 ℬ M n f = 0) (y : Fin (n + 1) → Y') :
    (m'.pull u' n f).1 y - (m.pull u n f).1 y =
      if 𝒜'.mem (Set.range y) then u.hom (alternatingFaceSum n (prism m.ψ m'.ψ n f.1) y) else 0 := by
  rw [Mor.pull_val, Mor.pull_val]
  split_ifs with hy
  · rw [hu, ← map_sub]
    congr 1
    have h := congrFun (homotopy m.ψ m'.ψ n f.1) y
    have h0 : prism m.ψ m'.ψ (n + 1) (alternatingFaceSum (n + 1) f.1) y = 0 := by
      rw [prism_eq_alternating_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have e := congrArg (fun g : coch 𝒜 ℬ M (n + 1) => g.1 (mixedTuple m.ψ m'.ψ i y)) hf
      simp only [dCo_val, if_pos (𝒜.down _ _ (mix_range _ _ i y) (hA _ hy))] at e
      rw [e]
      simp
    rw [Pi.sub_apply, Pi.add_apply, h0, add_zero] at h
    exact h
  · simp

theorem dCo_prismC (m m' : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (hφ : m'.φ = m.φ)
    (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem (m.ψ '' A ∪ m'.ψ '' A)) (k : ℕ) (f : coch 𝒜 ℬ M (k + 1)) (y) :
    (dCo 𝒜' ℬ' M' k (prismC m m' u hφ hB k f)).1 y =
      if 𝒜'.mem (Set.range y) then u.hom (alternatingFaceSum (k + 1) (prism m.ψ m'.ψ (k + 1) f.1) y) else 0 := by
  rw [dCo_val]
  split_ifs with hy
  · simp only [alternatingFaceSum, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos (𝒜'.face y _ hy))
  · rfl

theorem map_eq_map_of_prism_homotopy (hE : Elem) (m m' : Mor 𝒜' ℬ' 𝒜 ℬ) (u : Rep.res m.φ M ⟶ M') (u' : Rep.res m'.φ M ⟶ M')
    (hφ : m'.φ = m.φ) (hu : ∀ v : M.V, u'.hom v = u.hom v) (hA : ∀ A, 𝒜'.mem A → 𝒜.mem (m.ψ '' A ∪ m'.ψ '' A))
    (hB : ∀ A, 𝒜'.mem A → ℬ'.mem A → ℬ.mem (m.ψ '' A ∪ m'.ψ '' A)) (n : ℕ) (x : Hy 𝒜 ℬ M n) :
    m.map u n x = m'.map u' n x := by
  obtain ⟨f, hf⟩ := (hE.1 Γ Y T 𝒜 ℬ M n).2.1 x
  have h1 := hE.2 Γ Γ' Y Y' T 𝒜 ℬ 𝒜' ℬ' M M' m u n f x hf
  have h2 := hE.2 Γ Γ' Y Y' T 𝒜 ℬ 𝒜' ℬ' M M' m' u' n f x hf
  have hd : dCo 𝒜 ℬ M n f = 0 := ((hE.1 Γ Y T 𝒜 ℬ M n).1 f).2 ⟨x, hf⟩
  refine (((hE.1 Γ' Y' T 𝒜' ℬ' M' n).2.2.1 _ _ _ _ h1 h2).1).2 ?_
  rw [← neg_sub]
  refine Submodule.neg_mem _ ?_
  cases n with
  | zero =>
    show _ ∈ (⊥ : Submodule T _)
    rw [Submodule.mem_bot]
    refine Subtype.ext (funext fun y => ?_)
    rw [Submodule.coe_sub, Pi.sub_apply, diff m m' u u' hu hA 0 f hd y, prism_zero₂, alternatingSum_zero]
    simp
  | succ k =>
    refine ⟨prismC m m' u hφ hB k f, Subtype.ext (funext fun y => ?_)⟩
    rw [dCo_prismC, Submodule.coe_sub, Pi.sub_apply, diff m m' u u' hu hA (k + 1) f hd y]
end IntegralDuality.PrismCochainHomotopy
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.HomogeneousCochainSection
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (M : Rep.{0} T Γ) (y₀ : Y)

def sMap (p : Γ × Y) : Γ × Y := (p.1, p.1 • y₀)

theorem all_fr (A : Set (Γ × Y)) : (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem A := trivial

def partialProduct {n : ℕ} (g : Fin n → Γ) (i : Fin (n + 1)) : Γ := ((List.ofFn g).take i).prod

theorem partialProduct_zero {n : ℕ} (g : Fin n → Γ) : partialProduct g 0 = 1 := by simp [partialProduct]

theorem partialProduct_succ₂ {n : ℕ} (g : Fin n → Γ) (i : Fin n) : partialProduct g i.succ = partialProduct g i.castSucc * g i := by
  simp only [partialProduct, Fin.val_succ, Fin.val_castSucc]
  rw [List.prod_take_succ _ _ (by simp)]
  simp

def sMor : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr where
  φ := MonoidHom.id Γ
  ψ := sMap y₀
  eqv γ p := Prod.ext rfl (mul_smul _ _ _)
  hA _ _ := trivial
  hB _ _ h := h.elim

def iMor : Mor (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr where
  φ := MonoidHom.id Γ
  ψ := id
  eqv _ _ := rfl
  hA _ _ := trivial
  hB _ _ h := h.elim

def rCoch (n : ℕ) : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M n →ₗ[T] ((Fin n → Γ) → M.V) where
  toFun f g := f.1 fun i => (partialProduct g i, partialProduct g i • y₀)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rC_apply (n : ℕ) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M n) (g : Fin n → Γ) :
    rCoch M y₀ n f g = f.1 fun i => (partialProduct g i, partialProduct g i • y₀) := rfl

theorem quot_partialProduct {n : ℕ} (g : Fin n → Γ) : quot (partialProduct g) = g := by
  funext i
  simp [quot, partialProduct_succ₂]

theorem first_mul_partialProduct_quot {n : ℕ} (γ : Fin (n + 1) → Γ) (i : Fin (n + 1)) : γ 0 * partialProduct (quot γ) i = γ i := by
  induction i using Fin.induction with
  | zero => simp [partialProduct_zero]
  | succ i ih => rw [partialProduct_succ₂, ← mul_assoc, ih]; simp [quot]

theorem r_homog (n : ℕ) (f : (Fin n → Γ) → M.V) : rCoch M y₀ n (homog (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M n f) = f := by
  funext g
  rw [rC_apply, homog_val, if_pos (all_fr _)]
  simp only [partialProduct_zero, map_one, quot_partialProduct]
  rfl

theorem homog_r (n : ℕ) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M n) :
    homog (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M n (rCoch M y₀ n f) = (sMor y₀).pull (𝟙 M) n f := by
  refine Subtype.ext (funext fun y => ?_)
  refine (homog_val _ _ _ _ _).trans (Eq.trans ?_ (Mor.pull_val _ _ _ _ _).symm)
  rw [if_pos (all_fr _), if_pos (all_fr _), rC_apply]
  have e : (fun i => (partialProduct (quot fun i => (y i).1) i, partialProduct (quot fun i => (y i).1) i • y₀)) =
      (y 0).1⁻¹ • fun i => sMap y₀ (y i) := by
    funext i
    have h := first_mul_partialProduct_quot (fun i => (y i).1) i
    simp only [Pi.smul_apply, sMap, Prod.smul_mk, smul_eq_mul, ← h, ← mul_assoc, inv_mul_cancel, one_mul, mul_smul, inv_smul_smul]
  rw [e, f.2.1, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end IntegralDuality.HomogeneousCochainSection
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.HomogeneousCochainComparison
open IntegralDuality.HomogeneousCochainSection
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (M : Rep.{0} T Γ)

theorem homog_inj (y₀ : Y) (n : ℕ) {a b : (Fin n → Γ) → M.V}
    (h : homog (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M n a = homog (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M n b) : a = b := by
  rw [← r_homog M y₀ n a, h, r_homog]

theorem r_dCo (y₀ : Y) (n : ℕ) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M n) :
    rCoch M y₀ (n + 1) (dCo _ _ M n f) = (inhomogeneousCochains.d M n).hom (rCoch M y₀ n f) := by
  apply homog_inj M y₀
  rw [homog_r, ← homog_d, homog_r]
  exact ((sMor y₀).pull_d (𝟙 M) n f).symm

def rCplx (y₀ : Y) : EquivariantCochainComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M ⟶ groupCohomology.inhomogeneousCochains M :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (rCoch M y₀ n)) fun n => by
    simp only [EquivariantCochainComplex, groupCohomology.inhomogeneousCochains, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => (r_dCo M y₀ n f).symm)

theorem toCx_comp_rCplx (y₀ : Y) : groupCochainsToComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M ≫ rCplx M y₀ = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun f => r_homog M y₀ n f)

theorem rCplx_comp_toCx (y₀ : Y) : rCplx M y₀ ≫ groupCochainsToComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M = (sMor y₀).cx (𝟙 M) :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun f => homog_r M y₀ n f)

theorem auxMorphism_complex : (iMor (Γ := Γ) (Y := Y)).cx (𝟙 M) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun f =>
    Subtype.ext (funext fun y => (Mor.pull_val _ _ _ _ _).trans (if_pos (all_fr _))))

theorem cmp_main (hE : Elem) [Nonempty Y] (n : ℕ) : Function.Bijective (toBd (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M n) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  constructor
  · intro a b h
    have hl : ∀ a, (HomologicalComplex.homologyMap (rCplx M y₀) n).hom (toBd (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M n a) = a := by
      intro a
      show (HomologicalComplex.homologyMap (rCplx M y₀) n).hom
        ((HomologicalComplex.homologyMap (groupCochainsToComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M) n).hom a) = a
      have e := congrArg (fun F => ModuleCat.Hom.hom F a)
        (HomologicalComplex.homologyMap_comp (groupCochainsToComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M) (rCplx M y₀) n)
      rw [toCx_comp_rCplx, HomologicalComplex.homologyMap_id] at e
      exact e.symm
    rw [← hl a, h, hl]
  · intro x
    refine ⟨(HomologicalComplex.homologyMap (rCplx M y₀) n).hom x, ?_⟩
    show (HomologicalComplex.homologyMap (groupCochainsToComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M) n).hom
      ((HomologicalComplex.homologyMap (rCplx M y₀) n).hom x) = x
    have e := congrArg (fun F => ModuleCat.Hom.hom F x)
      (HomologicalComplex.homologyMap_comp (rCplx M y₀) (groupCochainsToComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) M) n)
    rw [rCplx_comp_toCx] at e
    refine e.symm.trans ?_
    have h := PrismCochainHomotopy.map_eq_map_of_prism_homotopy hE (sMor y₀) iMor (𝟙 M) (𝟙 M) rfl (fun _ => rfl) (fun _ _ => trivial)
      (fun _ _ h => h.elim) n x
    refine h.trans ?_
    show (HomologicalComplex.homologyMap (iMor.cx (𝟙 M)) n).hom x = x
    have e' := congrArg (fun F => ModuleCat.Hom.hom F x) (HomologicalComplex.homologyMap_id (EquivariantCochainComplex (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M) n)
    rw [← auxMorphism_complex M] at e'
    exact e'
end IntegralDuality.HomogeneousCochainComparison
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ProductCohomologyAssembly
variable {Γ Y T J : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {M : Rep.{0} T Γ} {M' : J → Rep.{0} T Γ}
  (p : ∀ j, M ⟶ M' j)

theorem p_inj (hp : Function.Bijective fun x j => (p j).hom x) {a b : M.V} (h : ∀ j, (p j).hom a = (p j).hom b) : a = b := hp.1 (funext h)

theorem assemble (hp : Function.Bijective fun x j => (p j).hom x) {𝒜 ℬ : InvariantDownwardFamily Γ Y} (n : ℕ) (g : ∀ j, coch 𝒜 ℬ (M' j) n) :
    ∃ f : coch 𝒜 ℬ M n, ∀ y j, (p j).hom (f.1 y) = (g j).1 y := by
  choose e he using fun y => hp.2 (fun j => (g j).1 y)
  have he' : ∀ y j, (p j).hom (e y) = (g j).1 y := fun y j => congrFun (he y) j
  refine ⟨⟨e, fun γ y => p_inj p hp fun j => ?_, fun y h => p_inj p hp fun j => ?_⟩, he'⟩
  · rw [he', (g j).2.1, ← he' y j]
    exact (Rep.hom_comm_apply (p j) γ _).symm
  · rw [he', (g j).2.2 y h, map_zero]

theorem hom_altS_apply (j : J) (n : ℕ) (f : (Fin n → Y) → M.V) (y : Fin (n + 1) → Y) :
    (p j).hom (alternatingFaceSum n f y) = alternatingFaceSum n (fun z => (p j).hom (f z)) y := by
  simp [alternatingFaceSum, map_sum, map_zsmul]

theorem p_dCo {𝒜 ℬ : InvariantDownwardFamily Γ Y} (j : J) (n : ℕ) (f : coch 𝒜 ℬ M n) (g : coch 𝒜 ℬ (M' j) n)
    (h : ∀ y, (p j).hom (f.1 y) = g.1 y) (y : Fin (n + 2) → Y) :
    (p j).hom ((dCo 𝒜 ℬ M n f).1 y) = (dCo 𝒜 ℬ (M' j) n g).1 y := by
  rw [dCo_val, dCo_val]
  split_ifs
  · rw [hom_altS_apply]
    simp only [h]
  · simp

abbrev cMor (𝒜 ℬ : InvariantDownwardFamily Γ Y) : Mor 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr :=
  (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr

theorem pull_eq {𝒜 ℬ : InvariantDownwardFamily Γ Y} (j : J) (n : ℕ) (f : coch 𝒜.fr ℬ.fr M n) (y : Fin (n + 1) → Γ × Y) :
    ((cMor 𝒜 ℬ).pull (p j) n f).1 y = (p j).hom (f.1 y) := by
  refine (Mor.pull_val _ _ _ _ _).trans ?_
  split_ifs with hy
  · rfl
  · rw [f.2.2 y (Or.inl hy), map_zero]

theorem coefMap_pi_bijective (hp : Function.Bijective fun x j => (p j).hom x) (hE : Elem) (𝒜 ℬ : InvariantDownwardFamily Γ Y) (n : ℕ) :
    Function.Bijective fun (x : Hrel 𝒜 ℬ M n) j => coefMap 𝒜 ℬ (p j) n x := by
  have E := hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr M n
  have E' := fun j => hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr (M' j) n
  have hc : ∀ j f x, IsCls f x → IsCls ((cMor 𝒜 ℬ).pull (p j) n f) (coefMap 𝒜 ℬ (p j) n x) := fun j f x hf =>
    hE.2 Γ Γ (Γ × Y) (Γ × Y) T 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr M (M' j) (cMor 𝒜 ℬ) (p j) n f x hf
  constructor
  · intro x x' h
    obtain ⟨f, hf⟩ := E.2.1 x
    obtain ⟨f', hf'⟩ := E.2.1 x'
    refine ((E.2.2.1 f f' x x' hf hf').1).2 ?_
    have hj : ∀ j, (cMor 𝒜 ℬ).pull (p j) n f - (cMor 𝒜 ℬ).pull (p j) n f' ∈ boundary₂ _ _ (M' j) n := fun j =>
      ((E' j).2.2.1 _ _ _ _ (hc j f x hf) (hc j f' x' hf')).1.1 (congrFun h j)
    cases n with
    | zero =>
      show f - f' ∈ (⊥ : Submodule T _)
      rw [Submodule.mem_bot]
      refine Subtype.ext (funext fun y => p_inj p hp fun j => ?_)
      have e := congrArg (fun g : coch 𝒜.fr ℬ.fr (M' j) 0 => g.1 y) ((Submodule.mem_bot T).1 (hj j))
      simp only [Submodule.coe_sub, Pi.sub_apply, pull_eq, ZeroMemClass.coe_zero, Pi.zero_apply] at e
      simp only [Submodule.coe_sub, Pi.sub_apply, map_sub, e, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero]
    | succ k =>
      have hj' : ∀ j, ∃ g, dCo _ _ (M' j) k g = (cMor 𝒜 ℬ).pull (p j) (k + 1) f - (cMor 𝒜 ℬ).pull (p j) (k + 1) f' :=
        fun j => hj j
      choose g hg using hj'
      obtain ⟨H, hH⟩ := assemble p hp k g
      refine ⟨H, Subtype.ext (funext fun y => p_inj p hp fun j => ?_)⟩
      rw [p_dCo p j k H (g j) (fun y => hH y j) y, hg j]
      simp only [Submodule.coe_sub, Pi.sub_apply, pull_eq, map_sub]
  · intro xs
    choose f hf using fun j => (E' j).2.1 (xs j)
    obtain ⟨F, hF⟩ := assemble p hp n f
    have hd : dCo _ _ M n F = 0 := Subtype.ext (funext fun y => p_inj p hp fun j => by
      rw [p_dCo p j n F (f j) (fun y => hF y j) y, ((E' j).1 (f j)).2 ⟨_, hf j⟩]
      simp)
    obtain ⟨x, hx⟩ := (E.1 F).1 hd
    refine ⟨x, funext fun j => ?_⟩
    have e : (cMor 𝒜 ℬ).pull (p j) n F = f j := Subtype.ext (funext fun y => (pull_eq p j n F y).trans (hF y j))
    have h1 := hc j F x hx
    rw [e] at h1
    exact ((E' j).2.2.1 _ _ _ _ h1 (hf j)).1.2 (by rw [sub_self]; exact Submodule.zero_mem _)
end IntegralDuality.ProductCohomologyAssembly
end
end
section
namespace IntegralDuality

theorem contiguousMapsAgree_of_elem (hE : Elem) : ContiguousMapsAgree := by
  intro Γ Γ' Y Y' T _ _ _ _ _ 𝒜 ℬ 𝒜' ℬ' M M' m u m' u' hφ hu hA hB n x
  exact PrismCochainHomotopy.map_eq_map_of_prism_homotopy hE m m' u u' hφ hu hA hB n x

theorem cmp_of (hE : Elem) : Cmp := by
  intro Γ Y T _ _ _ 𝒜 ℬ M hY n
  exact HomogeneousCochainComparison.cmp_main M hE n

theorem piH_of (hE : Elem) : PiH := by
  intro Γ Y T _ _ _ 𝒜 ℬ M J M' p hp n
  exact ProductCohomologyAssembly.coefMap_pi_bijective p hp hE 𝒜 ℬ n

end IntegralDuality

end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace StratumCochainExtension
section one
variable {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y']
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'}

structure Strip (m : Mor 𝒜' ℬ' 𝒜 ℬ) where
  fst : Γ
  snd : Y'

instance (m : Mor 𝒜' ℬ' 𝒜 ℬ) : MulAction Γ' (Strip m) where
  smul δ z := ⟨m.φ δ * z.fst, δ • z.snd⟩
  one_smul z := by show Strip.mk _ _ = z; simp
  mul_smul a b z := by
    show Strip.mk (m.φ (a * b) * z.fst) ((a * b) • z.snd) = Strip.mk (m.φ a * (m.φ b * z.fst)) (a • b • z.snd)
    rw [map_mul, mul_assoc, mul_smul]

theorem Strip.smul_def (m : Mor 𝒜' ℬ' 𝒜 ℬ) (δ : Γ') (z : Strip m) : δ • z = ⟨m.φ δ * z.fst, δ • z.snd⟩ := rfl

def stripFamilyLeft (m : Mor 𝒜' ℬ' 𝒜 ℬ) : InvariantDownwardFamily Γ' (Strip m) := 𝒜'.comap (MonoidHom.id Γ') Strip.snd fun _ _ => rfl
def stripFamilyRight (m : Mor 𝒜' ℬ' 𝒜 ℬ) : InvariantDownwardFamily Γ' (Strip m) := ℬ'.comap (MonoidHom.id Γ') Strip.snd fun _ _ => rfl

theorem stripFamilyLeft_mem_range_iff (m : Mor 𝒜' ℬ' 𝒜 ℬ) {p : ℕ} (v : Fin p → Strip m) :
    (stripFamilyLeft m).mem (Set.range v) ↔ 𝒜'.mem (Set.range fun i => (v i).snd) := by
  show 𝒜'.mem _ ↔ _; rw [← Set.range_comp]; rfl
theorem stripFamilyRight_mem_range_iff (m : Mor 𝒜' ℬ' 𝒜 ℬ) {p : ℕ} (v : Fin p → Strip m) :
    (stripFamilyRight m).mem (Set.range v) ↔ ℬ'.mem (Set.range fun i => (v i).snd) := by
  show ℬ'.mem _ ↔ _; rw [← Set.range_comp]; rfl
theorem fr_mem (𝒜 : InvariantDownwardFamily Γ Y) {p : ℕ} (y : Fin p → Γ × Y) :
    𝒜.fr.mem (Set.range y) ↔ 𝒜.mem (Set.range fun i => (y i).2) := by
  show 𝒜.mem _ ↔ _; rw [← Set.range_comp]; rfl

def mOne (m : Mor 𝒜' ℬ' 𝒜 ℬ) : Mor (stripFamilyLeft m) (stripFamilyRight m) 𝒜.fr ℬ.fr where
  φ := m.φ
  ψ z := (z.fst, m.ψ z.snd)
  eqv δ z := Prod.ext rfl (m.eqv δ z.snd)
  hA A h := by
    have := m.hA _ h
    show 𝒜.mem _
    rw [Set.image_image] at this ⊢
    exact this
  hB A h h' := by
    have := m.hB _ h h'
    show ℬ.mem _
    rw [Set.image_image] at this ⊢
    exact this

theorem image_range_eq_range_smul (m : Mor 𝒜' ℬ' 𝒜 ℬ) {p : ℕ} {a : Fin p → Y} {γ : Γ} {w : Fin p → Y'}
    (hw : ∀ i, m.ψ (w i) = γ • a i) : m.ψ '' Set.range w = Set.range (γ • a) := by
  rw [← Set.range_comp]; congr 1; funext i; exact hw i

theorem strat_left_mem_range_iff_of_lift {m : Mor 𝒜' ℬ' 𝒜 ℬ} (hS : m.Strat) {p : ℕ} {a : Fin p → Y} {γ : Γ} {w : Fin p → Y'}
    (hw : ∀ i, m.ψ (w i) = γ • a i) : 𝒜'.mem (Set.range w) ↔ 𝒜.mem (Set.range a) :=
  ⟨fun h => (𝒜.smul_iff γ a).1 (image_range_eq_range_smul m hw ▸ m.hA _ h),
    fun h => hS.iffA _ (by rw [image_range_eq_range_smul m hw]; exact (𝒜.smul_iff γ a).2 h)⟩

theorem strat_right_mem_range_iff_of_lift {m : Mor 𝒜' ℬ' 𝒜 ℬ} (hS : m.Strat) {p : ℕ} {a : Fin p → Y} {γ : Γ} {w : Fin p → Y'}
    (hw : ∀ i, m.ψ (w i) = γ • a i) (h : 𝒜'.mem (Set.range w)) : ℬ'.mem (Set.range w) ↔ ℬ.mem (Set.range a) :=
  ⟨fun h' => (ℬ.smul_iff γ a).1 (image_range_eq_range_smul m hw ▸ m.hB _ h h'),
    fun h' => hS.iffB _ (by rw [image_range_eq_range_smul m hw]; exact (ℬ.smul_iff γ a).2 h')⟩

theorem exists_smul_eq_of_two_lifts {m : Mor 𝒜' ℬ' 𝒜 ℬ} (hS : m.Strat) {k : ℕ} {a : Fin (k + 1) → Y} (ha : 𝒜.mem (Set.range a))
    (hb : ¬ ℬ.mem (Set.range a)) {γ γ' : Γ} {w w' : Fin (k + 1) → Y'} (hw : ∀ i, m.ψ (w i) = γ • a i)
    (hw' : ∀ i, m.ψ (w' i) = γ' • a i) : ∃ δ, m.φ δ = γ' * γ⁻¹ ∧ ∀ i, δ • w i = w' i := by
  have hA' := (strat_left_mem_range_iff_of_lift hS hw).2 ha
  have hB' : ¬ ℬ'.mem (Set.range w) := fun h => hb ((strat_right_mem_range_iff_of_lift hS hw hA').1 h)
  obtain ⟨δ, hδ⟩ := hS.sep (Set.range w) (γ' * γ⁻¹) (Set.range_nonempty _) hA' hB' (by
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w' i, by rw [hw', hw]; show _ = (γ' * γ⁻¹) • γ • a i; rw [smul_smul, inv_mul_cancel_right]⟩)
  refine ⟨δ, hδ, fun i => hS.injY ?_⟩
  rw [m.eqv, hδ, hw, hw', smul_smul, inv_mul_cancel_right]

end one

section fam
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}
  {J : Type} {Γ' Y' : J → Type} [∀ j, Group (Γ' j)] [∀ j, MulAction (Γ' j) (Y' j)]
  {𝒜' ℬ' : ∀ j, InvariantDownwardFamily (Γ' j) (Y' j)} (m : ∀ j, Mor (𝒜' j) (ℬ' j) 𝒜 ℬ)

abbrev AdmissibleStrata {p : ℕ} (a : Fin p → Y) : Set J := {j | ∃ γ : Γ, ∀ i, γ • a i ∈ Set.range (m j).ψ}
abbrev GdT {p : ℕ} (y : Fin p → Γ × Y) : Prop :=
  𝒜.mem (Set.range fun i => (y i).2) ∧ ¬ ℬ.mem (Set.range fun i => (y i).2) ∧ (AdmissibleStrata m fun i => (y i).2).Nonempty

theorem adm_tuple {p : ℕ} {a : Fin p → Y} {j : J} (h : j ∈ AdmissibleStrata m a) :
    ∃ (γ : Γ) (w : Fin p → Y' j), ∀ i, (m j).ψ (w i) = γ • a i := by
  obtain ⟨γ, hγ⟩ := h
  choose w hw using hγ
  exact ⟨γ, w, hw⟩

theorem some_congr {s t : Set J} (hs : s.Nonempty) (ht : t.Nonempty) (e : s = t) : hs.some = ht.some := by
  subst e; rfl

def strataCochainExtension {k : ℕ} (g : ∀ j, coch (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) k) (y : Fin (k + 1) → Γ × Y) : M.V :=
  if h : GdT m y then
    M.ρ (Classical.choose h.2.2.some_mem)⁻¹ ((g h.2.2.some).1 fun i =>
      ⟨Classical.choose h.2.2.some_mem * (y i).1, Classical.choose (Classical.choose_spec h.2.2.some_mem i)⟩)
  else 0

theorem ext_val (hS : ∀ j, (m j).Strat) {k : ℕ} (g : ∀ j, coch (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) k)
    (y : Fin (k + 1) → Γ × Y) (h : GdT m y) (j : J) (hj : h.2.2.some = j) (γ : Γ) (w : Fin (k + 1) → Y' j)
    (hw : ∀ i, (m j).ψ (w i) = γ • (y i).2) : strataCochainExtension m g y = M.ρ γ⁻¹ ((g j).1 fun i => ⟨γ * (y i).1, w i⟩) := by
  subst hj
  rw [strataCochainExtension, dif_pos h]
  obtain ⟨δ, hδ, hδw⟩ := exists_smul_eq_of_two_lifts (hS _) h.1 h.2.1
    (fun i => Classical.choose_spec (Classical.choose_spec h.2.2.some_mem i)) hw
  have e : (fun i => (⟨γ * (y i).1, w i⟩ : Strip (m h.2.2.some))) = δ • fun i =>
      ⟨Classical.choose h.2.2.some_mem * (y i).1, Classical.choose (Classical.choose_spec h.2.2.some_mem i)⟩ := by
    funext i
    rw [Pi.smul_apply, Strip.smul_def, hδ, ← hδw i, mul_assoc, inv_mul_cancel_left]
  rw [e, (g _).2.1 δ, Rep.coe_res_obj_ρ', hδ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]

theorem adm_smul {p : ℕ} (δ : Γ) (a : Fin p → Y) : AdmissibleStrata m (δ • a) = AdmissibleStrata m a := by
  ext j
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ * δ, fun i => by rw [mul_smul]; exact h i⟩
  · rintro ⟨γ, h⟩
    exact ⟨γ * δ⁻¹, fun i => by rw [Pi.smul_apply, smul_smul, inv_mul_cancel_right]; exact h i⟩

theorem gdT_smul_iff {p : ℕ} (δ : Γ) (y : Fin p → Γ × Y) : GdT m (δ • y) ↔ GdT m y := by
  show 𝒜.mem (Set.range (δ • fun i => (y i).2)) ∧ ¬ ℬ.mem (Set.range (δ • fun i => (y i).2)) ∧
    (AdmissibleStrata m (δ • fun i => (y i).2)).Nonempty ↔ _
  rw [𝒜.smul_iff, ℬ.smul_iff, adm_smul]

theorem ext_smul (hS : ∀ j, (m j).Strat) {k : ℕ} (g : ∀ j, coch (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) k)
    (δ : Γ) (y : Fin (k + 1) → Γ × Y) : strataCochainExtension m g (δ • y) = M.ρ δ (strataCochainExtension m g y) := by
  by_cases h : GdT m y
  · have h' := (gdT_smul_iff m δ y).2 h
    obtain ⟨γ, w, hw⟩ := adm_tuple m h.2.2.some_mem
    rw [ext_val m hS g y h _ rfl γ w hw, ext_val m hS g (δ • y) h' h.2.2.some
      (some_congr _ _ (adm_smul m δ _)) (γ * δ⁻¹) w
      (fun i => by rw [hw]; show _ = (γ * δ⁻¹) • δ • (y i).2; rw [smul_smul, inv_mul_cancel_right])]
    have : (fun i => (⟨γ * δ⁻¹ * ((δ • y) i).1, w i⟩ : Strip (m h.2.2.some))) = fun i => ⟨γ * (y i).1, w i⟩ :=
      funext fun i => by show Strip.mk (γ * δ⁻¹ * (δ * (y i).1)) _ = _; rw [mul_assoc, inv_mul_cancel_left]
    rw [this, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
  · rw [strataCochainExtension, strataCochainExtension, dif_neg h, dif_neg (mt (gdT_smul_iff m δ y).1 h), map_zero]

def extC (hS : ∀ j, (m j).Strat) {k : ℕ} (g : ∀ j, coch (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) k) :
    coch 𝒜.fr ℬ.fr M k :=
  ⟨strataCochainExtension m g, fun δ y => ext_smul m hS g δ y, fun y h => by
    rw [strataCochainExtension, dif_neg]
    rintro ⟨h1, h2, -⟩
    rcases h with h | h
    · exact h ((fr_mem 𝒜 y).2 h1)
    · exact h2 ((fr_mem ℬ y).1 h)⟩

theorem extC_val (hS : ∀ j, (m j).Strat) {k : ℕ} (g : ∀ j, coch (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) k) y :
    (extC m hS g).1 y = strataCochainExtension m g y := rfl

end fam
end StratumCochainExtension
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace StratumExtensionDifferential
open StratumCochainExtension
section ext
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}
  {J : Type} {Γ' Y' : J → Type} [∀ j, Group (Γ' j)] [∀ j, MulAction (Γ' j) (Y' j)]
  {𝒜' ℬ' : ∀ j, InvariantDownwardFamily (Γ' j) (Y' j)} (m : ∀ j, Mor (𝒜' j) (ℬ' j) 𝒜 ℬ)

theorem adm_face (hS : ∀ j, (m j).Strat) {p q : ℕ} (a : Fin p → Y) (s : Fin (q + 1) → Fin p)
    (ha : 𝒜.mem (Set.range a)) (hF : ¬ ℬ.mem (Set.range fun l => a (s l))) :
    AdmissibleStrata m (fun l => a (s l)) = AdmissibleStrata m a := by
  ext j
  refine ⟨fun h => ?_, fun ⟨γ, h⟩ => ⟨γ, fun l => h (s l)⟩⟩
  obtain ⟨γ, w, hw⟩ := adm_tuple m h
  have hA' := (strat_left_mem_range_iff_of_lift (hS j) hw).2 (𝒜.face a s ha)
  have hB' : ¬ (ℬ' j).mem (Set.range w) := fun h => hF ((strat_right_mem_range_iff_of_lift (hS j) hw hA').1 h)
  have := (hS j).coh (Set.range w) (Set.range (γ • a)) (Set.range_nonempty _) hB'
    (by rw [image_range_eq_range_smul (m j) hw]; rintro _ ⟨l, rfl⟩; exact ⟨s l, rfl⟩) ((𝒜.smul_iff γ a).2 ha)
  exact ⟨γ, fun i => this ⟨i, rfl⟩⟩

theorem coboundary_extendCochain (hS : ∀ j, (m j).Strat) {k : ℕ} (g : ∀ j, coch (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) k) :
    dCo 𝒜.fr ℬ.fr M k (extC m hS g) = extC m hS (fun j => dCo _ _ _ k (g j)) := Subtype.ext (funext fun z => by
  rw [dCo_val, extC_val]
  by_cases hz : GdT m z
  · obtain ⟨γ, w, hw⟩ := adm_tuple m hz.2.2.some_mem
    rw [ext_val m hS _ z hz _ rfl γ w hw, if_pos ((fr_mem 𝒜 z).2 hz.1), dCo_val,
      if_pos ((stripFamilyLeft_mem_range_iff _ _).2 ((strat_left_mem_range_iff_of_lift (hS _) hw).2 hz.1)), alternatingFaceSum, alternatingFaceSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    refine congrArg _ ?_
    rw [extC_val]
    have hF𝒜 := 𝒜.face _ (Fin.succAbove i) hz.1
    by_cases hF : ℬ.mem (Set.range fun l => (z (i.succAbove l)).2)
    · have hnot : ¬ GdT m (fun l => z (i.succAbove l)) := fun h => h.2.1 hF
      have hw' : ∀ l, (m hz.2.2.some).ψ (w (i.succAbove l)) = γ • (z (i.succAbove l)).2 := fun l => hw _
      rw [strataCochainExtension, dif_neg hnot, (g _).2.2 _ (Or.inr ((stripFamilyRight_mem_range_iff _ _).2 ((strat_right_mem_range_iff_of_lift (hS _) hw' ((strat_left_mem_range_iff_of_lift (hS _) hw').2 hF𝒜)).2 hF))),
        map_zero]
    · have he := adm_face m hS (fun l => (z l).2) (Fin.succAbove i) hz.1 hF
      have hG : GdT m (fun l => z (i.succAbove l)) := ⟨hF𝒜, hF, he ▸ hz.2.2⟩
      exact ext_val m hS g _ hG _ (some_congr _ _ he) γ _ (fun l => hw _)
  · rw [strataCochainExtension, dif_neg hz]
    split_ifs with h𝒜
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [extC_val, strataCochainExtension, dif_neg, smul_zero]
      intro hG
      apply hz
      refine ⟨(fr_mem 𝒜 z).1 h𝒜, fun hB => hG.2.1 (ℬ.face _ _ hB), ?_⟩
      rw [← adm_face m hS (fun l => (z l).2) (Fin.succAbove i) ((fr_mem 𝒜 z).1 h𝒜) hG.2.1]
      exact hG.2.2
    · rfl)

theorem ext_pull (hS : ∀ j, (m j).Strat)
    (hcov : ∀ A : Set Y, A.Finite → A.Nonempty → 𝒜.mem A → ¬ ℬ.mem A → ∃ (j : J) (γ : Γ), (γ • ·) '' A ⊆ Set.range (m j).ψ)
    {k : ℕ} (f : coch 𝒜.fr ℬ.fr M k) : extC m hS (fun j => (mOne (m j)).pull (𝟙 (Rep.res (m j).φ M)) k f) = f :=
  Subtype.ext (funext fun y => by
    rw [extC_val]
    by_cases h : GdT m y
    · obtain ⟨γ, w, hw⟩ := adm_tuple m h.2.2.some_mem
      rw [ext_val m hS _ y h _ rfl γ w hw]
      show M.ρ γ⁻¹ (if (stripFamilyLeft (m h.2.2.some)).mem (Set.range fun i => (⟨γ * (y i).1, w i⟩ : Strip (m h.2.2.some)))
        then f.1 (fun i => (mOne (m h.2.2.some)).ψ ⟨γ * (y i).1, w i⟩) else 0) = _
      rw [if_pos ((stripFamilyLeft_mem_range_iff _ _).2 ((strat_left_mem_range_iff_of_lift (hS _) hw).2 h.1))]
      have : (fun i => (mOne (m h.2.2.some)).ψ ⟨γ * (y i).1, w i⟩) = γ • y := funext fun i => Prod.ext rfl (hw i)
      rw [this, f.2.1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · rw [strataCochainExtension, dif_neg h]
      symm
      apply f.2.2
      by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨j, γ, hj⟩ := hcov _ (Set.finite_range _) (Set.range_nonempty _) ((fr_mem 𝒜 y).1 hc.1)
        (fun hb => hc.2 ((fr_mem ℬ y).2 hb))
      exact h ⟨(fr_mem 𝒜 y).1 hc.1, fun hb => hc.2 ((fr_mem ℬ y).2 hb), j, γ, fun i => hj ⟨_, ⟨i, rfl⟩, rfl⟩⟩)

end ext
section retr
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] (φ : Γ' →* Γ)

def cosRep (γ : Γ) : Γ := Classical.epsilon fun c => ∃ δ, c = φ δ * γ
theorem cls_spec (γ : Γ) : ∃ δ, cosRep φ γ = φ δ * γ := Classical.epsilon_spec (p := fun c => ∃ δ, c = φ δ * γ) ⟨γ, 1, by simp⟩
theorem cls_mul (δ : Γ') (γ : Γ) : cosRep φ (φ δ * γ) = cosRep φ γ := by
  unfold cosRep
  congr 1
  funext c
  apply propext
  constructor
  · rintro ⟨ε, h⟩; exact ⟨ε * δ, by rw [h, map_mul, mul_assoc]⟩
  · rintro ⟨ε, h⟩; exact ⟨ε * δ⁻¹, by rw [h, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]⟩
def rZero (γ : Γ) : Γ' := Classical.choose (cls_spec φ γ)
theorem rZero_spec (γ : Γ) : cosRep φ γ = φ (rZero φ γ) * γ := Classical.choose_spec (cls_spec φ γ)
def retr (γ : Γ) : Γ' := (rZero φ γ)⁻¹ * rZero φ 1
theorem retr_map_mul (hφ : Function.Injective φ) (δ : Γ') (γ : Γ) : retr φ (φ δ * γ) = δ * retr φ γ := by
  have h1 := rZero_spec φ (φ δ * γ)
  have h2 := rZero_spec φ γ
  rw [cls_mul] at h1
  have : rZero φ (φ δ * γ) * δ = rZero φ γ := hφ (by
    rw [map_mul]
    have := h1.symm.trans h2
    rw [← mul_assoc] at this
    exact mul_right_cancel this)
  unfold retr
  rw [← this]
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
theorem retr_map (hφ : Function.Injective φ) (δ : Γ') : retr φ (φ δ) = δ := by
  have := retr_map_mul φ hφ δ 1
  rw [mul_one] at this
  rw [this, retr, inv_mul_cancel, mul_one]
end retr

variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'}

def mapQ (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hφ : Function.Injective m.φ) : Mor (stripFamilyLeft m) (stripFamilyRight m) 𝒜'.fr ℬ'.fr where
  φ := MonoidHom.id Γ'
  ψ z := (retr m.φ z.fst, z.snd)
  eqv δ z := Prod.ext (retr_map_mul m.φ hφ δ z.fst) rfl
  hA A h := by show 𝒜'.mem _; rw [Set.image_image]; exact h
  hB A h h' := by show ℬ'.mem _; rw [Set.image_image]; exact h'

def mTwo (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hφ : Function.Injective m.φ) : Mor (stripFamilyLeft m) (stripFamilyRight m) 𝒜.fr ℬ.fr where
  φ := m.φ
  ψ z := (m.φ (retr m.φ z.fst), m.ψ z.snd)
  eqv δ z := Prod.ext (by show m.φ (retr m.φ (m.φ δ * z.fst)) = m.φ δ * m.φ (retr m.φ z.fst); rw [retr_map_mul m.φ hφ, map_mul])
    (m.eqv δ z.snd)
  hA A h := by
    have := m.hA _ h
    show 𝒜.mem _
    rw [Set.image_image] at this ⊢
    exact this
  hB A h h' := by
    have := m.hB _ h h'
    show ℬ.mem _
    rw [Set.image_image] at this ⊢
    exact this

theorem snd_img (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hφ : Function.Injective m.φ) (A : Set (Strip m)) :
    Prod.snd '' ((mOne m).ψ '' A ∪ (mTwo m hφ).ψ '' A) = m.ψ '' (Strip.snd '' A) := by
  ext a
  simp only [mOne, mTwo, Set.mem_image, Set.mem_union, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨b, c, ⟨x, hx, h⟩ | ⟨x, hx, h⟩, rfl⟩ <;> exact ⟨x.snd, ⟨x, hx, rfl⟩, h.2⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨_, _, Or.inl ⟨x, hx, rfl, rfl⟩, h⟩

theorem extC_zero {J : Type} {Γ' Y' : J → Type} [∀ j, Group (Γ' j)] [∀ j, MulAction (Γ' j) (Y' j)]
    {𝒜' ℬ' : ∀ j, InvariantDownwardFamily (Γ' j) (Y' j)} (m : ∀ j, Mor (𝒜' j) (ℬ' j) 𝒜 ℬ) (hS : ∀ j, (m j).Strat) {M : Rep.{0} T Γ}
    {k : ℕ} : extC m hS (M := M) (k := k) (fun _ => 0) = 0 :=
  Subtype.ext (funext fun y => by
    rw [extC_val, strataCochainExtension]
    split_ifs <;> simp)

end StratumExtensionDifferential
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace StratumShapiroBijection
open StratumCochainExtension StratumExtensionDifferential

theorem cls_zero (hE : Elem) {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y)
    (M : Rep.{0} T Γ) (n : ℕ) : IsCls (0 : coch 𝒜 ℬ M n) 0 := by
  obtain ⟨f, hf⟩ := (hE.1 Γ Y T 𝒜 ℬ M n).2.1 0
  have := ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f 0 0 hf hf).2.2 0
  simpa using this

variable {Γ Γ' Y Y' T : Type} [Group Γ] [Group Γ'] [MulAction Γ Y] [MulAction Γ' Y'] [CommRing T]
  {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜' ℬ' : InvariantDownwardFamily Γ' Y'}

theorem pull_ext (m : Mor 𝒜' ℬ' 𝒜 ℬ) (hS : m.Strat) {M : Rep.{0} T Γ} {n : ℕ}
    (f' : coch 𝒜'.fr ℬ'.fr (Rep.res m.φ M) n) :
    m.fr.pull (𝟙 (Rep.res m.φ M)) n (extC (fun _ : Unit => m) (fun _ => hS)
      (fun _ => (mapQ m hS.injG).pull (𝟙 (Rep.res m.φ M)) n f')) = f' := Subtype.ext (funext fun y' => by
  show (if 𝒜'.fr.mem (Set.range y') then strataCochainExtension (fun _ : Unit => m)
    (fun _ => (mapQ m hS.injG).pull (𝟙 (Rep.res m.φ M)) n f') (fun i => m.fr.ψ (y' i)) else 0) = f'.1 y'
  split_ifs with h𝒜
  · have h𝒜' : 𝒜'.mem (Set.range fun i => (y' i).2) := (fr_mem 𝒜' y').1 h𝒜
    by_cases hB : ℬ'.fr.mem (Set.range y')
    · rw [f'.2.2 y' (Or.inr hB)]
      exact (extC (fun _ : Unit => m) (fun _ => hS) (M := M)
        (fun _ => (mapQ m hS.injG).pull (𝟙 (Rep.res m.φ M)) n f')).2.2 _ (Or.inr (by have := m.fr.hB _ h𝒜 hB; rwa [← Set.range_comp] at this))
    · have hG : GdT (fun _ : Unit => m) (fun i => m.fr.ψ (y' i)) :=
        ⟨(fr_mem 𝒜 _).1 (by have := m.fr.hA _ h𝒜; rwa [← Set.range_comp] at this),
          fun hb => hB ((fr_mem ℬ' y').2 (hS.iffB _ (by rw [← Set.range_comp]; exact hb))),
          ⟨(), 1, fun i => ⟨(y' i).2, (one_smul Γ _).symm⟩⟩⟩
      refine (ext_val _ (fun _ => hS) _ _ hG () rfl 1 (fun i => (y' i).2) fun i => (one_smul Γ _).symm).trans ?_
      rw [inv_one, map_one, Module.End.one_apply]
      show (if (stripFamilyLeft m).mem (Set.range fun i => (⟨1 * (m.fr.ψ (y' i)).1, (y' i).2⟩ : Strip m)) then
        f'.1 (fun i => (mapQ m hS.injG).ψ ⟨1 * (m.fr.ψ (y' i)).1, (y' i).2⟩) else 0) = f'.1 y'
      rw [if_pos ((stripFamilyLeft_mem_range_iff _ _).2 h𝒜')]
      refine congrArg f'.1 (funext fun i => ?_)
      show (retr m.φ (1 * m.φ (y' i).1), (y' i).2) = y' i
      rw [one_mul, retr_map m.φ hS.injG]
  · exact (f'.2.2 y' (Or.inl h𝒜)).symm)

theorem stratumRestrictionSurjective_of_elem (hE : Elem) : StratumRestrictionSurjective := by
  intro Γ Y T _ _ _ 𝒜 ℬ M Γ' Y' _ _ 𝒜' ℬ' m hS n x'
  have E' := hE.1 Γ' (Γ' × Y') T 𝒜'.fr ℬ'.fr (Rep.res m.φ M) n
  have E := hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr M n
  obtain ⟨f', hf'⟩ := E'.2.1 x'
  have hc : dCo _ _ _ n f' = 0 := (E'.1 f').2 ⟨x', hf'⟩
  have hfS : dCo _ _ M n (extC (fun _ : Unit => m) (fun _ => hS)
      (fun _ => (mapQ m hS.injG).pull (𝟙 (Rep.res m.φ M)) n f')) = 0 := by
    rw [coboundary_extendCochain]
    refine (congrArg (extC _ _) (funext fun _ => ?_)).trans (extC_zero _ _)
    exact (Mor.pull_d _ _ _ _).trans (by rw [hc, map_zero])
  obtain ⟨x, hx⟩ := (E.1 _).1 hfS
  have hp := hE.2 Γ Γ' (Γ × Y) (Γ' × Y') T 𝒜.fr ℬ.fr 𝒜'.fr ℬ'.fr M (Rep.res m.φ M) m.fr (𝟙 (Rep.res m.φ M)) n _ x hx
  rw [pull_ext m hS f'] at hp
  exact ⟨x, (E'.2.2.1 f' f' _ _ hp hf').1.2 (by rw [sub_self]; exact zero_mem _)⟩

theorem strataRestrictionInjective_of_mapLaw (hE : Elem) (hH : ContiguousMapsAgree) (hM : MapLaw) : StrataRestrictionInjective := by
  intro Γ Y T _ _ _ 𝒜 ℬ M J Γ' Y' _ _ 𝒜' ℬ' m hS hcov n x hx
  have E := hE.1 Γ (Γ × Y) T 𝒜.fr ℬ.fr M n
  obtain ⟨f, hf⟩ := E.2.1 x
  have hb : ∀ j, (mOne (m j)).pull (𝟙 (Rep.res (m j).φ M)) n f ∈ boundary₂ _ _ _ n := fun j => by
    have E' := hE.1 (Γ' j) (Strip (m j)) T (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) n
    have h0 : (mOne (m j)).map (𝟙 (Rep.res (m j).φ M)) n x = 0 :=
      (hH Γ (Γ' j) (Γ × Y) (Strip (m j)) T 𝒜.fr ℬ.fr (stripFamilyLeft (m j)) (stripFamilyRight (m j)) M (Rep.res (m j).φ M) (mOne (m j))
        (𝟙 (Rep.res (m j).φ M)) (mTwo (m j) (hS j).injG) (𝟙 (Rep.res (m j).φ M)) rfl (fun _ => rfl)
        (fun A h => by show 𝒜.mem _; rw [snd_img]; exact (m j).hA _ h)
        (fun A h h' => by show ℬ.mem _; rw [snd_img]; exact (m j).hB _ h h') n x).trans
      ((hM.2.1 Γ (Γ' j) (Γ × Y) (Γ' j × Y' j) T 𝒜.fr ℬ.fr (𝒜' j).fr (ℬ' j).fr M (Rep.res (m j).φ M) (m j).fr
        (𝟙 (Rep.res (m j).φ M)) (Γ' j) (Strip (m j)) (stripFamilyLeft (m j)) (stripFamilyRight (m j)) (Rep.res (m j).φ M) (mapQ (m j) (hS j).injG)
        (𝟙 (Rep.res (m j).φ M)) (mTwo (m j) (hS j).injG) (𝟙 (Rep.res (m j).φ M)) (fun _ => rfl) (fun _ => rfl)
        n x).trans (by rw [hx j, map_zero]))
    have hp := hE.2 Γ (Γ' j) (Γ × Y) (Strip (m j)) T 𝒜.fr ℬ.fr (stripFamilyLeft (m j)) (stripFamilyRight (m j)) M (Rep.res (m j).φ M) (mOne (m j))
      (𝟙 (Rep.res (m j).φ M)) n f x hf
    rw [h0] at hp
    simpa using (E'.2.2.1 _ _ _ _ hp (cls_zero hE _ _ _ n)).1.1 rfl
  have hfe := ext_pull m hS hcov f
  have key : f - 0 ∈ boundary₂ 𝒜.fr ℬ.fr M n := by
    rw [sub_zero]
    cases n with
    | zero =>
      exact (Submodule.mem_bot _).2 (hfe.symm.trans ((congrArg (extC m hS)
        (funext fun j => (Submodule.mem_bot _).1 (hb j))).trans (extC_zero m hS)))
    | succ k =>
      have hb' : ∀ j, ∃ g, dCo _ _ _ k g = (mOne (m j)).pull (𝟙 (Rep.res (m j).φ M)) (k + 1) f :=
        fun j => LinearMap.mem_range.1 (hb j)
      choose g hg using hb'
      exact LinearMap.mem_range.2 ⟨extC m hS g, (coboundary_extendCochain m hS g).trans ((congrArg (extC m hS) (funext hg)).trans hfe)⟩
  exact (E.2.2.1 f 0 x 0 hf (cls_zero hE _ _ _ n)).1.2 key

end StratumShapiroBijection

theorem stratumRestrictionSurjective_of_elem_htp_mapLaw (hE : Elem) (hH : ContiguousMapsAgree) (hM : MapLaw) : StratumRestrictionSurjective := StratumShapiroBijection.stratumRestrictionSurjective_of_elem hE

theorem strataRestrictionInjective_of_elem_htp_mapLaw (hE : Elem) (hH : ContiguousMapsAgree) (hM : MapLaw) : StrataRestrictionInjective := StratumShapiroBijection.strataRestrictionInjective_of_mapLaw hE hH hM

end IntegralDuality

end
end
