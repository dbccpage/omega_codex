import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.SerreTate
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open TensorProduct Submodule

namespace FontaineMazurTheory.Local.Hodge.Adapted

section

variable {L R S : Type} [Field L] [CommRing R] [CommRing S] [Nontrivial S] [Algebra L R] [Algebra L S] {r : ℕ}

theorem exists_basis (θ : R →ₐ[L] S) {t : R} (ker : ∀ x, θ x = 0 ↔ t ∣ x) (regular : IsLeftRegular t)
    (separated : ∀ x, (∀ n, t ^ n ∣ x) → x = 0) (W : ℕ → Submodule L (Fin r → R)) (shift : ∀ n x, t • x ∈ W n ↔ x ∈ W (n + 1))
    (spans : ∀ y, ∃ n : ℕ, t ^ n • y ∈ span R (W 0 : Set (Fin r → R)))
    (relation : ∀ m (h : Fin m → ℕ) (x : Fin m → Fin r → R), (∀ j, x j ∈ W (h j)) → ¬LinearIndependent S (fun j => θ ∘ x j) →
      ∃ (n : ℕ) (c : Fin m → L), c ≠ 0 ∧ (∀ j, c j ≠ 0 → h j = n) ∧ ∑ j, c j • θ ∘ x j = 0) :
    ∃ (h : Fin r → ℕ) (x : Fin r → Fin r → R), IsUnit (Matrix.of x) ∧ (∀ j, x j ∈ W (h j)) ∧
      ∀ n, Module.rank L (W n) = Fintype.card {j // n ≤ h j} := by
  have : Nontrivial R := θ.toRingHom.domain_nontrivial
  let P m := ∃ (h : Fin m → ℕ) (x : Fin m → Fin r → R), (∀ j, x j ∈ W (h j)) ∧ LinearIndependent S fun j => θ ∘ x j
  have bound m : P m → m ≤ r := fun ⟨_, _, _, li⟩ => by simpa using li.fintype_card_le_finrank
  obtain ⟨m, ⟨h, x, mem, li⟩, last⟩ : ∃ m, P m ∧ ¬P (m + 1) := by
    by_contra! H
    exact (bound _ (Nat.rec (motive := P) ⟨0, 0, nofun, linearIndependent_empty_type⟩ H (r + 1))).not_gt r.lt_succ_self
  let u (n : ℕ) (j : {j // n ≤ h j}) := t ^ (h j - n) • x j
  let U n := span L (Set.range (u n))
  have sub n : U n ≤ W n := span_le.2 <| Set.range_subset_iff.2 fun j => by
    have key d : ∀ y ∈ W (n + d), t ^ d • y ∈ W n := by
      induction d with
      | zero => simp
      | succ d ih => exact fun y k => by rw [pow_succ, mul_smul]; exact ih _ ((shift ..).2 k)
    exact key _ _ (by rw [Nat.add_sub_cancel' j.2]; exact mem j)
  have up n : U (n + 1) ≤ (U n).comap (t • LinearMap.id) := span_le.2 <| Set.range_subset_iff.2 fun ⟨j, le⟩ =>
    subset_span ⟨⟨j, by omega⟩, by simp [u, smul_smul, ← pow_succ', show h j - n = h j - (n + 1) + 1 by omega]⟩
  have step n y (hy : y ∈ W n) : ∃ z ∈ W (n + 1), y - t • z ∈ U n := by
    have all : ∀ j, (Fin.cons y x : Fin (m + 1) → _) j ∈ W ((Fin.cons n h : Fin (m + 1) → _) j) := Fin.cases hy mem
    obtain ⟨n', c, ne, same, eq⟩ := relation _ _ _ all fun k => last ⟨_, _, all, k⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at eq
    have c0 : c 0 ≠ 0 := fun e => ne <| funext <| Fin.cases e <|
      Fintype.linearIndependent_iff.1 (li.restrict_scalars' L) (c ·.succ) (by simpa [e] using eq)
    have inU : (c 0)⁻¹ • ∑ j, c j.succ • x j ∈ U n := smul_mem _ _ <| sum_mem fun j _ => by
      by_cases e : c j.succ = 0
      · simp [e]
      have e : h j = n := (same _ e).trans (same 0 c0).symm
      exact smul_mem _ _ (subset_span ⟨⟨j, e.ge⟩, by simp [u, e]⟩)
    choose z hz using fun i => (ker ((y + (c 0)⁻¹ • ∑ j, c j.succ • x j) i)).1 (by simpa [c0] using congrArg ((c 0)⁻¹ • · i) eq)
    have hz : t • z = _ := (funext hz).symm
    exact ⟨z, (shift ..).1 (hz ▸ add_mem hy (sub n inU)), by rw [hz, sub_add_cancel_left]; exact neg_mem inU⟩
  have steps d : ∀ n, ∀ y ∈ W n, ∃ z ∈ W (n + d), y - t ^ d • z ∈ U n := by
    induction d with
    | zero => exact fun n y k => ⟨y, k, by simp⟩
    | succ d ih =>
      intro n y k
      obtain ⟨y', k', a⟩ := step n y k
      obtain ⟨z, hz, b⟩ := ih _ y' k'
      exact ⟨z, by rwa [add_right_comm] at hz, by simpa [smul_sub, pow_succ', mul_smul] using add_mem a (mem_comap.1 (up n b))⟩
  have eq n : W n = U n := (sub n).antisymm' fun y k => by
    obtain ⟨d, le⟩ := Finite.exists_le h
    obtain ⟨z, hz, a⟩ := steps (d + 1) n y k
    have : IsEmpty {j // n + (d + 1) ≤ h j} := ⟨fun ⟨j, k⟩ => by have := le j; omega⟩
    obtain rfl : z = 0 := funext fun i => separated _ fun e => by
      obtain ⟨w, -, b⟩ := steps e _ z hz
      simp only [U, Set.range_eq_empty, span_empty, mem_bot, sub_eq_zero] at b
      exact ⟨w i, congrFun b i⟩
    simpa using a
  have saturated y (k : t • y ∈ span R (Set.range x)) : y ∈ span R (Set.range x) := by
    obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun R).1 k
    choose d hd using fun j => (ker _).1 <| Fintype.linearIndependent_iff.1 li (θ <| c ·)
      (funext fun i => by simpa [(ker t).2 dvd_rfl] using congrArg (θ <| · i) e) j
    exact (mem_span_range_iff_exists_fun R).2 ⟨d, funext fun i => regular (by simpa [hd, Finset.mul_sum, mul_assoc] using congrFun e i)⟩
  have top : span R (Set.range x) = ⊤ := eq_top_iff'.2 fun y => by
    obtain ⟨n, k⟩ := spans y
    rw [eq, span_span_of_tower] at k
    have le : span R (Set.range (u 0)) ≤ span R (Set.range x) :=
      span_le.2 (Set.range_subset_iff.2 fun j => smul_mem (span R (Set.range x)) (t ^ (h j - 0)) (subset_span (Set.mem_range_self j.1)))
    replace k := le k
    induction n with
    | zero => simpa using k
    | succ n ih => exact ih (saturated _ (by rwa [smul_smul, ← pow_succ']))
  obtain rfl : m = r := (bound m ⟨h, x, mem, li⟩).antisymm (by simpa using finrank_le_of_span_eq_top top)
  have unit : IsUnit (Matrix.of x) := Matrix.vecMul_surjective_iff_isUnit.1 <|
    LinearMap.range_eq_top.1 ((range_vecMulLinear (Matrix.of x)).trans top)
  refine ⟨h, x, unit, mem, fun n => ?_⟩
  have free : LinearIndependent R (u n) := Fintype.linearIndependent_iff.2 fun c e j =>
    (regular.pow (h j - n)).mul_left_eq_zero_iff.1 <| Fintype.linearIndependent_iff.1
      ((Matrix.linearIndependent_rows_of_isUnit unit).comp _ Subtype.val_injective) (fun j => t ^ (h j.1 - n) * c j)
      (.trans (Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]; rfl) e) j
  rw [eq]
  exact rank_eq_card_basis (.span (free.restrict_scalars' L))

end

variable {k L A A' : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] {r : ℕ}

variable (L) in
def extend (f : A →ₐ[k] A') : L ⊗[k] A →ₐ[L] L ⊗[k] A' := Algebra.TensorProduct.map (.id L L) f

@[simp] theorem extend_tmul (f : A →ₐ[k] A') (c : L) (a : A) : extend L f (c ⊗ₜ a) = c ⊗ₜ f a := rfl

@[simp] theorem extend_smul (f : A →ₐ[k] A') (c : k) (x : L ⊗[k] A) : extend L f (c • x) = c • extend L f x :=
  (extend L f).map_smul_of_tower c x

def coord (ψ : L →ₗ[k] k) : L ⊗[k] A →ₗ[k] A := lift (LinearMap.lsmul k A ∘ₗ ψ)

@[simp] theorem coord_tmul (ψ : L →ₗ[k] k) (c : L) (a : A) : coord ψ (c ⊗ₜ a) = ψ c • a := rfl

theorem coord_extend (ψ : L →ₗ[k] k) (f : A →ₐ[k] A') (x) : coord ψ (extend L f x) = f (coord ψ x) := by
  induction x <;> simp [*]

theorem coord_mul (ψ : L →ₗ[k] k) (a : A) (x) : coord ψ (1 ⊗ₜ a * x) = a * coord ψ x := by
  induction x <;> simp [mul_add, *]

theorem eventually_eq_sum {κ : Type} (b : Module.Basis κ k L) (x : L ⊗[k] A) :
    ∀ᶠ s : Finset κ in .atTop, ∑ i ∈ s, b i ⊗ₜ coord (b.coord i) x = x := by
  induction x with
  | zero => simp
  | add x y hx hy => filter_upwards [hx, hy] with s e e'; simp only [map_add, tmul_add, Finset.sum_add_distrib, e, e']
  | tmul c a =>
    filter_upwards [Filter.eventually_ge_atTop (b.repr c).support] with s le
    simp only [coord_tmul, ← smul_tmul, ← sum_tmul]
    exact congrArg (· ⊗ₜ a) (((b.repr c).sum_of_support_subset le (fun i a => a • b i) (by simp)).symm.trans (b.linearCombination_repr c))

theorem dvd_iff {a : A} {x : L ⊗[k] A} : 1 ⊗ₜ a ∣ x ↔ ∀ ψ, a ∣ coord ψ x := by
  refine ⟨fun ⟨y, e⟩ ψ => ⟨_, e ▸ coord_mul ..⟩, fun h => ?_⟩
  obtain ⟨s, e⟩ := (eventually_eq_sum (Module.Free.chooseBasis k L) x).exists
  rw [← e]
  exact Finset.dvd_sum fun i _ => (h _).elim fun y k => ⟨_ ⊗ₜ y, by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← k]⟩

theorem eq_zero_iff {x : L ⊗[k] A} : x = 0 ↔ ∀ ψ, coord ψ x = 0 := by simpa using dvd_iff (a := 0) (x := x)

def act (M : Matrix (Fin r) (Fin r) L) (f : A →ₐ[k] A) : (Fin r → L ⊗[k] A) →ₗ[L] Fin r → L ⊗[k] A :=
  .pi fun i => ∑ j, M i j • (extend L f).toLinearMap ∘ₗ .proj j

theorem act_apply (M : Matrix (Fin r) (Fin r) L) (f : A →ₐ[k] A) (x i) : act M f x i = ∑ j, M i j • extend L f (x j) := by simp [act]

theorem act_smul (M : Matrix (Fin r) (Fin r) L) (f : A →ₐ[k] A) (γ : L ⊗[k] A) (x) : act M f (γ • x) = extend L f γ • act M f x := by
  ext i; simp [act_apply, Finset.mul_sum]

theorem exists_relation {G C : Type} [Field C] [Algebra k C] (σ : G → C →ₐ[k] C) (ν : G → k)
    (tate : ∀ (c : C) (i j : ℕ), c ≠ 0 → (∀ g, ν g ^ i • σ g c = ν g ^ j • c) → i = j ∧ ∃ a, algebraMap k C a = c)
    (ρ : G → Matrix (Fin r) (Fin r) L) {m : ℕ} (h : Fin m → ℕ) (x : Fin m → Fin r → L ⊗[k] C)
    (eigen : ∀ j g, act (ρ g) (σ g) (x j) = ν g ^ h j • x j) (dep : ¬LinearIndependent (L ⊗[k] C) x) :
    ∃ (n : ℕ) (c : Fin m → L), c ≠ 0 ∧ (∀ j, c j ≠ 0 → h j = n) ∧ ∑ j, c j • x j = 0 := by
  obtain ⟨γ, zero, j₁, ne⟩ := Fintype.not_linearIndependent_iff.1 dep
  obtain ⟨κ, _, b, y, li, eq⟩ : ∃ (κ : Type) (_ : Fintype κ) (b : κ → L) (y : Fin m × κ → C),
      LinearIndependent k b ∧ ∀ j, ∑ i, b i ⊗ₜ y (j, i) = γ j := by
    let b := Module.Free.chooseBasis k L
    obtain ⟨s, e⟩ := (Filter.eventually_all.2 fun j => eventually_eq_sum b (γ j)).exists
    exact ⟨s, _, (b ·), fun z => coord (b.coord z.2) (γ z.1), b.linearIndependent.comp _ Subtype.val_injective,
      fun j => (s.sum_coe_sort _).trans (e j)⟩
  let W : Submodule C (Fin m × κ → C) :=
    { carrier := {y | ∑ z, (b z.2 ⊗ₜ[k] y z) • x z.1 = 0}
      zero_mem' := by simp
      add_mem' := fun (e : _ = _) (e' : _ = _) => by simp [tmul_add, add_smul, Finset.sum_add_distrib, e, e']
      smul_mem' := fun c y (e : _ = _) => by simpa [Finset.smul_sum, smul_smul] using congrArg (((1 : L) ⊗ₜ[k] c) • ·) e }
  have memW y : y ∈ W ↔ ∑ z, (b z.2 ⊗ₜ[k] y z) • x z.1 = 0 := .rfl
  obtain ⟨y, mem, -, z₀, one, same⟩ := DeRham.Kummer.exists_eigen_relation W (fun g => (σ g).toRingHom)
    (fun g z => algebraMap k C (ν g ^ h z.1))
    (fun g y e => by
      rw [memW] at e ⊢
      rw [← map_zero (act (ρ g) (σ g)), ← e, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [act_smul, eigen, ← Algebra.smul_def, tmul_smul, smul_assoc, smul_comm]; rfl)
    .univ y (by simpa only [memW, Fintype.sum_prod_type, ← Finset.sum_smul, eq] using zero)
    (fun e => ne (by simp [← eq, e])) (by simp)
  have each z : ∃ a, algebraMap k C a = y z ∧ (a ≠ 0 → h z.1 = h z₀.1) := by
    by_cases e : y z = 0
    · exact ⟨0, by simp [e]⟩
    obtain ⟨w, a, e⟩ := tate _ (h z.1) (h z₀.1) e fun g => by rw [Algebra.smul_def, Algebra.smul_def]; exact same g z
    exact ⟨a, e, fun _ => w⟩
  choose a ha weight using each
  refine ⟨h z₀.1, fun j => ∑ i, a (j, i) • b i, fun e => ?_, fun j ne => ?_, ?_⟩
  · have : a z₀ = 0 := Fintype.linearIndependent_iff.1 li _ (congrFun e z₀.1) z₀.2
    simp [← ha, this] at one
  · obtain ⟨i, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact weight (j, i) (left_ne_zero_of_smul ne)
  · rw [← (memW y).1 mem, Fintype.sum_prod_type]
    simp only [Finset.sum_smul]
    congr! 2 with j _ i
    rw [← ha, Algebra.algebraMap_eq_smul_one, ← smul_tmul, ← algebraMap_smul (L ⊗[k] C) (a (j, i) • b i)]; rfl

end FontaineMazurTheory.Local.Hodge.Adapted
