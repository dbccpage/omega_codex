import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.MarginAlgebra
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.EulerCharacteristic
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function Filter Topology
variable {Z : Flow} {L : Lin} [World L]

structure Layer (δ : ℝ) (z : Z) (χ χ' : Z → ℝ) : Prop where
  left : IsBoundedProfile χ
  right : IsBoundedProfile χ'
  le : χ ≤ χ'
  thin (σ) : χ' σ ≤ χ σ + δ
  near {σ} : χ σ < χ' σ → dist σ z ≤ δ

structure PointEnsembleRules (L : Lin) [World L] (T : Tr Z) where
  (Const Alg : Class L)
  const_neutral : Const ≤ Neutral
  const_alg : Const ≤ Alg
  S : ℕ → Set Site
  disjoint {i j} : i ≠ j → Disjoint (S i) (S j)
  K : ℕ → ℝ → (Z → ℝ) → L.Sub Unit
  Γ : ℕ → ℝ → L.Sub Unit → L.Sub Unit
  alg_K (i w φ) : Alg (K i w φ)
  on_K (i w φ) : On (S i) (K i w φ)
  rk_K (i) {w φ} : 0 < w → IsBoundedProfile φ → w * rk (K i w φ) = max (w - mass φ) 0
  K_sup (i w) {φ ψ} : IsBoundedProfile φ → IsBoundedProfile ψ → K i w (φ ⊔ ψ) = K i w φ ⊓ K i w ψ
  bdl_K (i w) {A : Test Z} : 0 ≤ A → Bdl (K i w A)
  ht_K (i) {w} {A : Test Z} : 0 ≤ A → μ A < w → w * ht (K i w A) = T.hgt w A
  const_Γ (i w A) : Const (Γ i w A)
  on_Γ (i w) {R A} : Alg A → On R A → On (S i ∪ R) (Γ i w A)
  Γ_inf (i w) {A B} : Alg A → Alg B → Γ i w (A ⊓ B) = Γ i w A ⊓ Γ i w B
  Γ_const {i} (w) {X} : Const X → On (S i)ᶜ X → Γ i w X = X
  rk_Γ {i w A} : 0 < w → Alg A → On (S i)ᶜ A → w * rk (Γ i w A) = h0 ⊥ A w
  symm {i j} (w v) {A : Test Z} : i ≠ j → 0 ≤ A → Γ j v (K i w A) = Γ i w (K j v (star A : Test Z))
  leading {y j} (w v z) {ψ f : Test Z} {ε : ℝ} : y ≠ j → 0 ≤ ψ → 0 ≤ f → 0 < ε → ∃ Y, Bdl Y ∧ On (S j) Y ∧
    exc Y (K j v (f + sh z ψ : Test Z)) ≤ ε ∧ ∀ᶠ δ in 𝓝[>] 0, ∀ χ χ', Layer δ z χ χ' → Γ y w (K j v ψ) ⊓ K y w χ ⊓ K j v f ≤ K y w χ' ⊔ Y
  freeze (s : Finset ℕ) {w : ℕ → ℝ} {φ : ℕ → Z → ℝ} {X} : Const X → (∀ i ∈ s, 0 < w i ∧ IsBoundedProfile (φ i)) → ∃ Q : ℕ → L.Sub Unit,
    rk (X ⊓ s.inf fun i => K i (w i) (φ i)) = rk (X ⊓ s.inf Q) ∧ ∀ i ∈ s, Const (Q i) ∧ On (S i) (Q i) ∧
      ∀ A, Alg A → On (S i)ᶜ A → w i * rk (Γ i (w i) A ⊓ Q i) = h0 ⊥ A (w i - mass (φ i))

theorem eventually_add_mul_lt {a b : ℝ} (l : a < b) (c : ℝ) : ∀ᶠ h in 𝓝[>] 0, a + h * c < b :=
  nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))

theorem le_sup_inf {X Q A B : L.Sub Unit} (a : Indep A Q) (b : Indep B Q) (h : X ≤ Q ⊔ A) (k : X ≤ Q ⊔ B) : X ≤ Q ⊔ A ⊓ B := by
  have e : Q.pow Unit = Q := by ext x; simp
  have := inf_sup_pow a b
  simp only [e, sup_comm _ Q] at this
  exact this ▸ le_inf h k

theorem le_sup_finsetInf {α : Type} {s : Finset α} {X Q : L.Sub Unit} {A : α → L.Sub Unit} (a : ∀ i ∈ s, Indep (A i) Q)
    (h : ∀ i ∈ s, X ≤ Q ⊔ A i) : X ≤ Q ⊔ s.inf A :=
  (inf_induction (p := fun B => Indep B Q ∧ X ≤ Q ⊔ B) (by simp) (fun _ h _ k => ⟨h.1.inf_left k.1, le_sup_inf h.1 k.1 h.2 k.2⟩)
    fun i hi => ⟨a i hi, h i hi⟩).2

namespace PointEnsembleRules
variable {T : Tr Z} (P : PointEnsembleRules L T) {s : Finset ℕ} {w w' : ℕ → ℝ} {ψ ψ' : ℕ → ℕ → Test Z} {f : ℕ → Test Z} {i j c : ℕ} {v : ℝ}
  {A B : L.Sub Unit} {φ φ' : Z → ℝ}

theorem free_K (h : c ≠ i) (v φ) : On (P.S c)ᶜ (P.K i v φ) := On.compl (P.on_K ..) (P.disjoint h)

theorem free_Γ (h : c ≠ i) (v) (a : P.Alg A) (o : On (P.S c)ᶜ A) : On (P.S c)ᶜ (P.Γ i v A) :=
  On.compl (P.on_Γ i v a o) (Set.disjoint_union_right.2 ⟨P.disjoint h, disjoint_compl_right⟩)

theorem K_anti (i v) (h : IsBoundedProfile φ) (k : IsBoundedProfile φ') (l : φ ≤ φ') : P.K i v φ' ≤ P.K i v φ := by
  rw [← sup_eq_right.2 l, P.K_sup i v h k]; exact inf_le_left

theorem width_mul_excess_le_mass_sub (i) (p : 0 < v) (h : IsBoundedProfile φ) (k : IsBoundedProfile φ') (l : φ ≤ φ') : v * exc (P.K i v φ) (P.K i v φ') ≤ mass φ' - mass φ := by
  rw [excess_of_ge₂ (P.K_anti i v h k l), mul_sub, P.rk_K i p h, P.rk_K i p k]
  have := mass_mono h.1 k.1 l; grind

theorem K_zero (i) (p : 0 < v) : P.K i v 0 = ⊤ :=
  eq_of_le_of_rk_le le_top (by simpa [p.le, p.ne'] using (P.rk_K i p (isBoundedProfile_of_nonneg le_rfl)).ge |> (le_of_mul_le_mul_left (a := v) (b := 1) <| by simpa [p.le] using ·) <| p)

@[simp] theorem Γ_top (i v) : P.Γ i v ⊤ = ⊤ := P.Γ_const v (Class.top _) (Class.top _)
@[simp] theorem Γ_bot (i v) : P.Γ i v ⊥ = ⊥ := P.Γ_const v (Class.bot _) (Class.bot _)

theorem Γ_mono (i v) (a : P.Alg A) (b : P.Alg B) (l : A ≤ B) : P.Γ i v A ≤ P.Γ i v B := by
  rw [← inf_eq_left.2 l, P.Γ_inf i v a b]; exact inf_le_right

theorem Γ_finsetInf (i v) {α : Type} {s : Finset α} {A : α → L.Sub Unit} (a : ∀ j ∈ s, P.Alg (A j)) :
    P.Γ i v (s.inf A) = s.inf fun j => P.Γ i v (A j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => rw [forall_mem_cons] at a; rw [inf_cons, inf_cons, P.Γ_inf i v a.1 (P.Alg.finsetInf a.2), ih a.2]

theorem slopesLe_K (i v) {A : Test Z} (h : 0 ≤ A) : SlopesLe 0 ⊥ (P.K i v A) (-ν A) := by
  obtain e | p := (ν_nonneg h).eq_or_lt
  · simpa [← e] using slopesLe_bot _
  have k : P.K (i + 1) (ν A) (star A : Test Z) = ⊥ := by simpa [p.ne'] using P.rk_K (i + 1) p (isBoundedProfile_of_nonneg (Test.star_nonneg h))
  rw [slopesLe_iff (isSubbundlePair_bot (P.bdl_K i v h)), neg_neg, ← P.rk_Γ p (P.alg_K ..) (P.free_K i.succ_ne_self ..),
    P.symm _ _ i.ne_add_one h, k]
  simp [rk_bot]

def KernelInfimum (s : Finset ℕ) (w : ℕ → ℝ) (φ : ℕ → Z → ℝ) : L.Sub Unit := s.inf fun i => P.K i (w i) (φ i)

theorem bdl_Ks_of_nonneg (w) (h : ∀ i ∈ s, 0 ≤ f i) : Bdl (P.KernelInfimum s w (f ·)) := Bdl.finsetInf fun i hi => P.bdl_K _ _ (h i hi)

theorem on_compl_kernelInfimum (h : c ∉ s) (w φ) : On (P.S c)ᶜ (P.KernelInfimum s w φ) := Class.finsetInf _ fun _ _ => P.free_K (by grind) ..

theorem slopesLe_kernelInfimum (w) (h : ∀ i ∈ s, 0 ≤ f i) : SlopesLe 0 ⊥ (P.KernelInfimum s w (f ·)) (-∑ i ∈ s, ν (f i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using slopesLe_bot _
  | cons j s n ih =>
    rw [forall_mem_cons] at h; rw [KernelInfimum, inf_cons, sum_cons, neg_add]
    exact (adds_sub_sub (P.bdl_K _ _ h.1) (P.bdl_Ks_of_nonneg w h.2) (On.indep_compl (P.on_K ..) (P.on_compl_kernelInfimum n ..))).le (P.slopesLe_K _ _ h.1) (ih h.2)

def D (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : L.Sub Unit :=
  s.inf fun j => (s.erase j).inf fun i => P.Γ j (w j) (P.K i (w i) (ψ i j))

def V (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) : ℝ := (∏ i ∈ s, w i) * rk (P.D s w ψ)

def F (s : Finset ℕ) (w : ℕ → ℝ) (ψ : ℕ → ℕ → Test Z) (f : ℕ → Test Z) : L.Sub Unit := P.D s w ψ ⊓ P.KernelInfimum s w (f ·)

theorem le_D : A ≤ P.D s w ψ ↔ ∀ j ∈ s, ∀ i ∈ s, i ≠ j → A ≤ P.Γ j (w j) (P.K i (w i) (ψ i j)) := by
  simp only [D, Finset.le_inf_iff, mem_erase]; grind

theorem const_D (s w ψ) : P.Const (P.D s w ψ) := Class.finsetInf _ fun _ _ => Class.finsetInf _ fun _ _ => P.const_Γ ..
theorem isBundle_of_profile (s w ψ) : Bdl (P.D s w ψ) := (P.const_neutral (P.const_D ..)).1

theorem free_D (h : c ∉ s) (w ψ) : On (P.S c)ᶜ (P.D s w ψ) :=
  Class.finsetInf _ fun _ _ => Class.finsetInf _ fun _ _ => P.free_Γ (by grind) _ (P.alg_K ..) (P.free_K (by grind) ..)

theorem alg_F (s w ψ f) : P.Alg (P.F s w ψ f) := P.Alg.inf (P.const_alg (P.const_D ..)) (P.Alg.finsetInf fun _ _ => P.alg_K ..)
theorem free_F (h : c ∉ s) (w ψ f) : On (P.S c)ᶜ (P.F s w ψ f) := Class.inf _ (P.free_D h ..) (P.on_compl_kernelInfimum h ..)
theorem bdl_F_of_nonneg (w ψ) (h : ∀ i ∈ s, 0 ≤ f i) : Bdl (P.F s w ψ f) := Bdl.inf (P.isBundle_of_profile ..) (P.bdl_Ks_of_nonneg w h)

section
variable (hc : c ∉ s) (h : Sym ψ') (hw : ∀ i ∈ s, w' i = w i) (e : ∀ i ∈ s, ∀ j ∈ s, ψ' i j = ψ i j) (hf : ∀ i ∈ s, ψ' i c = f i)
include hc h hw e hf

theorem D_insert : P.D (insert c s) w' ψ' = P.Γ c (w' c) (P.F s w ψ f) := by
  rw [F, KernelInfimum, P.Γ_inf _ _ (P.const_alg (P.const_D ..)) (P.Alg.finsetInf fun _ _ => P.alg_K ..),
    P.Γ_const _ (P.const_D ..) (P.free_D hc ..), P.Γ_finsetInf _ _ fun _ _ => P.alg_K ..]
  have n : ∀ i ∈ s, i ≠ c := by grind
  have k : ∀ j ∈ s, P.Γ j (w j) (P.K c (w' c) (ψ' c j)) = P.Γ c (w' c) (P.K j (w j) (f j)) := fun j hj => by
    rw [P.symm _ _ (n j hj).symm (h.nonneg _ _), h.star, hf j hj]
  refine eq_of_forall_le_iff fun X => ?_
  simp +contextual only [le_D, forall_mem_insert, le_inf_iff, Finset.le_inf_iff, hw, e, hf, k]
  clear * - n; grind

theorem rk_sections (p : 0 < w' c) (a : P.Alg A) (o : On (P.S c)ᶜ A) :
    (∏ i ∈ insert c s, w' i) * rk (P.Γ c (w' c) A ⊓ P.D (insert c s) w' ψ') = (∏ i ∈ s, w i) * h0 ⊥ (A ⊓ P.F s w ψ f) (w' c) := by
  rw [P.D_insert hc h hw e hf, ← P.Γ_inf _ _ a (P.alg_F ..), ← P.rk_Γ p (P.Alg.inf a (P.alg_F ..)) (Class.inf _ o (P.free_F hc ..)),
    prod_insert hc, prod_congr rfl hw]
  ring

theorem V_insert (p : 0 < w' c) : P.V (insert c s) w' ψ' = (∏ i ∈ s, w i) * h0 ⊥ (P.F s w ψ f) (w' c) := by
  simpa [V] using P.rk_sections hc h hw e hf p (Class.top _) (Class.top _)

end

theorem rk_fibre (h : Sym ψ) {φ : ℕ → Z → ℝ} (hφ : ∀ i ∈ s, IsBoundedProfile (φ i) ∧ mass (φ i) < w i) :
    (∏ i ∈ s, w i) * rk (P.D s w ψ ⊓ P.KernelInfimum s w φ) = P.V s (fun i => w i - mass (φ i)) ψ := by
  obtain ⟨Q, e, hQ⟩ := P.freeze s (w := w) (P.const_D s w ψ) fun i hi => ⟨(mass_nonneg (hφ i hi).1.2).trans_lt (hφ i hi).2, (hφ i hi).1⟩
  suffices ∀ t ⊆ s, ∀ u : ℕ → ℝ, (∀ i ∈ s, u i = if i ∈ t then w i else w i - mass (φ i)) →
    (∏ i ∈ s, u i) * rk (t.inf Q ⊓ P.D s u ψ) = P.V s (fun i => w i - mass (φ i)) ψ by
    rw [KernelInfimum, e, inf_comm, this s subset_rfl w (by simp +contextual)]
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ u hu
    have : P.D s u ψ = P.D s (fun i => w i - mass (φ i)) ψ := eq_of_forall_le_iff (by simp +contextual [le_D, hu])
    simp [V, this, prod_congr rfl hu]
  | insert c t hc ih =>
    intro l u hu
    obtain ⟨m, l⟩ := insert_subset_iff.1 l
    obtain ⟨r, n, rfl⟩ : ∃ r, c ∉ r ∧ insert c r = s := ⟨s.erase c, by simp, insert_erase m⟩
    have k : P.Const (t.inf Q) := Class.finsetInf _ fun i hi => (hQ i (l hi)).1
    have o : On (P.S c)ᶜ (t.inf Q) := Class.finsetInf _ fun i hi => On.compl (hQ i (l hi)).2.1 (P.disjoint (ne_of_mem_of_not_mem hi hc).symm)
    have x := P.rk_sections (w := u) (w' := update u c (w c - mass (φ c))) n h (fun i hi => update_of_ne (ne_of_mem_of_not_mem hi n) ..)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) (by simpa using (hφ c m).2) (P.const_alg k) o
    rw [P.Γ_const _ k o, ih l _ (by clear * - hu hc; grind), update_self,
      ← (hQ c m).2.2 _ (P.Alg.inf (P.const_alg k) (P.alg_F ..)) (Class.inf _ o (P.free_F n ..)),
      P.Γ_inf _ _ (P.const_alg k) (P.alg_F ..), P.Γ_const _ k o] at x
    rw [x, P.D_insert n h (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl, prod_insert n, show u c = w c by simp [hu c m],
      inf_insert, inf_assoc, inf_comm]
    ring

end PointEnsembleRules
end GaussianFoundations.Zeros.ThetaDivisorTraces
