import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Polynomial
open scoped Classical Kronecker
variable {G K X n m : Type} [Group G] [Field K] [Fintype n] [Fintype m] {H H' : Subgroup G} {f f' x : G → K} {u : G → ℂ} {σ g : G}

@[simp] theorem char_coe (ρ : H → Matrix n n K) (g : H) : char ρ g = (ρ g).trace := by simp [char]
theorem char_of_mem (ρ : H → Matrix n n K) (h : σ ∈ H) : char ρ σ = (ρ ⟨σ, h⟩).trace := by simp [char, h]
theorem char_of_notMem (ρ : H → Matrix n n K) (h : σ ∉ H) : char ρ σ = 0 := by simp [char, h]

theorem char_eq {ρ : H → Matrix n n K} (o : ∀ σ ∉ H, f σ = 0) (i : ∀ g, (ρ g).trace = f g) : char ρ = f := by
  ext σ; by_cases h : σ ∈ H <;> simp [char, h, o, i]

theorem unit_apply : (unit H σ : K) = if σ ∈ H then 1 else 0 := rfl
@[simp] theorem unit_of_mem (h : σ ∈ H) : (unit H σ : K) = 1 := by simp [unit_apply, h]
@[simp] theorem unit_of_notMem (h : σ ∉ H) : (unit H σ : K) = 0 := by simp [unit_apply, h]
@[simp] theorem unit_top : (unit ⊤ : G → K) = 1 := by ext; simp
theorem unit_mul (o : ∀ σ ∉ H, f σ = 0) : unit H * f = f := by ext σ; by_cases h : σ ∈ H <;> simp [h, o]
theorem unit_mul_unit (l : H ≤ H') : (unit H * unit H' : G → K) = unit H := by rw [mul_comm]; exact unit_mul fun σ h => unit_of_notMem (mt (@l σ) h)
@[simp] theorem dual_dual (f : G → K) : dual (dual f) = f := by ext; simp [dual]
@[simp] theorem dual_unit : dual (unit H : G → K) = unit H := by ext; simp [dual, unit_apply]

theorem conjugate_of_mem (h : x ∈ classes K H) (m : g ∈ H) : conjugate g x = x := by ext σ; simp [conjugate, ← h.2 g m]

theorem mem_kernel {f : G → X} : g ∈ kernel f ↔ ∀ σ, f (σ * g) = f σ := .rfl
theorem eq_of_mem_kernel {f : G → X} (h : σ⁻¹ * g ∈ kernel f) : f g = f σ := by simpa using h σ

theorem eq_of_mk_eq {f : G → X} {N : Subgroup G} (l : N ≤ kernel f) (h : (σ : G ⧸ N) = g) : f σ = f g :=
  (eq_of_mem_kernel (l (QuotientGroup.eq.1 h))).symm

theorem mem_of_mem_reps (h : g ∈ reps H H') : g ∈ H' := by
  unfold reps at h; split_ifs at h with k
  · obtain ⟨x, rfl⟩ := k.mem_toFinset.1 h; exact x.out.2
  · simp at h

theorem mem_reps (i : H.relIndex H' ≠ 0) : g ∈ reps H H' ↔ ∃ x : H' ⧸ H.subgroupOf H', x.out.1 = g := by
  have : (H.subgroupOf H').FiniteIndex := ⟨i⟩
  simp [reps, finite_range]

theorem card_reps (i : H.relIndex H' ≠ 0) : (reps H H').card = H.relIndex H' := by
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_eq_of_bijective (fun x => ⟨x.out.1, (mem_reps i).2 ⟨x, rfl⟩⟩)
    ⟨fun x y h => by simpa using h, fun g => ((mem_reps i).1 g.2).imp fun _ h => Subtype.ext h⟩).symm

theorem existsUnique_reps (i : H.relIndex H' ≠ 0) (h : σ ∈ H') : ∃! g, g ∈ reps H H' ∧ g⁻¹ * σ ∈ H := by
  have k (x : H' ⧸ H.subgroupOf H') : x.out.1⁻¹ * σ ∈ H ↔ x = (⟨σ, h⟩ : H') := by
    conv_rhs => rw [← x.out_eq', QuotientGroup.eq]
    rfl
  refine ⟨_, ⟨(mem_reps i).2 ⟨_, rfl⟩, (k _).2 rfl⟩, fun g ⟨a, b⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := (mem_reps i).1 a
  rw [← (k x).1 b]

theorem relIndex_ne_zero (H H' : Subgroup G) [H.FiniteIndex] : H.relIndex H' ≠ 0 := (H.subgroupOf H').index_ne_zero_of_finite

theorem induce_apply : induce H H' f σ = ∑ g ∈ reps H H', f (g⁻¹ * σ * g) := Finset.sum_apply ..

theorem sum_reps {M : Type} [AddCommMonoid M] (i : H.relIndex H' ≠ 0) {φ : G → M} (l : H ≤ kernel φ) (h : σ ∈ H') :
    ∑ g ∈ reps H H', φ (σ * g) = ∑ g ∈ reps H H', φ g := by
  choose! r a b using fun σ => existsUnique_reps (σ := σ) i
  have k {σ} (h : σ ∈ H') {g} (m : g ∈ reps H H') : r (σ⁻¹ * r (σ * g)) = g := by
    have := a _ (mul_mem h (mem_of_mem_reps m))
    exact (b _ (mul_mem (inv_mem h) (mem_of_mem_reps this.1)) g ⟨m, by simpa [mul_assoc] using inv_mem this.2⟩).symm
  exact Finset.sum_nbij' (fun g => r (σ * g)) (fun g => r (σ⁻¹ * g)) (fun g m => (a _ (mul_mem h (mem_of_mem_reps m))).1)
    (fun g m => (a _ (mul_mem (inv_mem h) (mem_of_mem_reps m))).1) (fun g => k h) (fun g m => by simpa using k (inv_mem h) m)
    fun g m => eq_of_mem_kernel (l (a _ (mul_mem h (mem_of_mem_reps m))).2)

theorem induce_mul (h : x ∈ classes K H') : induce H H' (f * x) = induce H H' f * x := by
  rw [induce, induce, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g m => congrArg (conjugate g f * ·) (conjugate_of_mem h (mem_of_mem_reps m))

theorem induce_mem_classes [H.FiniteIndex] (h : x ∈ classes K H) (l : H ≤ H') : induce H H' x ∈ classes K H' := by
  refine ⟨fun σ o => induce_apply.trans (Finset.sum_eq_zero fun g m => h.1 _ fun k => o ?_), fun g m σ => ?_⟩
  · simpa [mul_assoc] using mul_mem (mul_mem (mem_of_mem_reps m) (l k)) (inv_mem (mem_of_mem_reps m))
  rw [induce_apply, induce_apply, ← sum_reps (relIndex_ne_zero H H') (fun k i a => ?_) m]
  · simp [mul_assoc]
  · simpa [conjugate, mul_assoc] using congrFun (conjugate_of_mem h i) (a⁻¹ * (g * σ) * a)

theorem induce_unit [H.FiniteIndex] [n : H.Normal] : induce H H' (unit H : G → K) = H.relIndex H' • unit H := by
  rw [← card_reps (relIndex_ne_zero H H')]
  exact Finset.sum_eq_card_nsmul fun g _ => by ext σ; simp [conjugate, unit_apply, n.mem_comm_iff (b := g)]

variable [DecidableEq n] [DecidableEq m]

theorem trace_reindex (e : n ≃ m) (A : Matrix n n K) : (A.submatrix e.symm e.symm).trace = A.trace := e.symm.sum_comp fun i => A i i

theorem isChar_char (ρ : H →* Matrix n n K) : IsChar H (char ρ) :=
  ⟨_, .comp (reindexAlgEquiv K K (Fintype.equivFin n)).toRingEquiv.toMonoidHom ρ, char_eq (fun _ => char_of_notMem _) fun _ => by simp [trace_reindex]⟩

theorem isChar_of (ρ : H → Matrix n n K) (one : ρ 1 = 1) (mul : ∀ a b, ρ (a * b) = ρ a * ρ b) (o : ∀ σ ∉ H, f σ = 0) (i : ∀ g, (ρ g).trace = f g) :
    IsChar H f := char_eq o i ▸ isChar_char ⟨⟨ρ, one⟩, mul⟩

theorem isChar_hom (χ : G →* K) : IsChar H (unit H * ⇑χ) :=
  isChar_of (n := Unit) (fun g => χ g • 1) (by simp) (fun _ _ => by rw [smul_mul_smul_comm]; simp) (by simp +contextual) (by simp)

theorem isChar_unit : IsChar H (unit H : G → K) := by convert isChar_hom (H := H) (1 : G →* K); ext; simp

namespace IsChar

theorem eq_zero (h : IsChar H f) (o : σ ∉ H) : f σ = 0 := by obtain ⟨_, ρ, rfl⟩ := h; exact char_of_notMem _ o
theorem unit_mul (h : IsChar H f) : unit H * f = f := Systems.unit_mul fun _ => h.eq_zero

theorem mem_classes (h : IsChar H f) : f ∈ classes K H := by
  refine ⟨fun _ => h.eq_zero, fun g m σ => ?_⟩
  obtain ⟨_, ρ, rfl⟩ := h
  by_cases k : σ ∈ H
  · lift σ to H using k; lift g to H using m
    simp only [← H.coe_mul, char_coe, map_mul, trace_mul_comm (ρ g)]
  · simp [char, H.mul_mem_cancel_left m, H.mul_mem_cancel_right m, k]

theorem zero : IsChar H (0 : G → K) := isChar_of (n := Empty) 1 rfl (by simp) (by simp) (by simp)

theorem add (h : IsChar H f) (k : IsChar H f') : IsChar H (f + f') := by
  obtain ⟨_, ρ, rfl⟩ := h; obtain ⟨_, π, rfl⟩ := k
  exact isChar_of (fun g => fromBlocks (ρ g) 0 0 (π g)) (by simp) (by simp [fromBlocks_multiply]) (by simp +contextual [char]) (by simp [trace])

theorem mul (h : IsChar H f) (k : IsChar H f') : IsChar H (f * f') := by
  obtain ⟨_, ρ, rfl⟩ := h; obtain ⟨_, π, rfl⟩ := k
  exact isChar_of (fun g => ρ g ⊗ₖ π g) (by simp) (by simp [mul_kronecker_mul]) (by simp +contextual [char]) (by simp [trace_kronecker])

theorem multiset_sum {s : Multiset (G → K)} (h : ∀ f ∈ s, IsChar H f) : IsChar H s.sum := s.sum_induction _ (fun _ _ => add) zero h

theorem sum {s : Finset X} {f : X → G → K} (h : ∀ i ∈ s, IsChar H (f i)) : IsChar H (∑ i ∈ s, f i) := s.sum_induction _ _ (fun _ _ => add) zero h

theorem nsmul (h : IsChar H f) (j : ℕ) : IsChar H (j • f) := by simpa only [Finset.sum_const, Finset.card_range] using sum (s := .range j) fun _ _ => h

theorem pow (h : IsChar H f) : ∀ {j : ℕ}, j ≠ 0 → IsChar H (f ^ j)
  | 1, _ => by simpa
  | j + 2, _ => by rw [pow_succ]; exact (h.pow j.succ_ne_zero).mul h

protected theorem dual (h : IsChar H f) : IsChar H (dual f) := by
  obtain ⟨_, ρ, rfl⟩ := h
  exact isChar_of (fun g => (ρ g⁻¹)ᵀ) (by simp) (by simp) (by simp +contextual [dual, char]) fun g => (char_coe ρ g⁻¹).symm

theorem restrict (h : IsChar H' f) (l : H ≤ H') : IsChar H (unit H * f) := by
  obtain ⟨_, ρ, rfl⟩ := h
  exact ⟨_, ρ.comp (Subgroup.inclusion l), char_eq (by simp +contextual) fun g => by simpa using (char_coe ρ (Subgroup.inclusion l g)).symm⟩

theorem twist (h : IsChar H f) (χ : G →* K) : IsChar H (⇑χ * f) := by
  have := (isChar_hom χ).mul h
  rwa [mul_right_comm, h.unit_mul, mul_comm] at this

theorem map {K' : Type} [Field K'] (h : IsChar H f) (ι : K →+* K') : IsChar H fun σ => ι (f σ) := by
  obtain ⟨_, ρ, rfl⟩ := h
  exact ⟨_, ι.mapMatrix.toMonoidHom.comp ρ, char_eq (by simp +contextual [char]) (by simp [trace])⟩

end IsChar

def conjHom (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : H' →* H := .mk' (fun σ => ⟨_, (e σ).1 σ.2⟩) (by simp [mul_assoc])

omit [DecidableEq n] in
theorem char_conjHom (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) (ρ : H → Matrix n n K) : char (ρ ∘ conjHom e) = conjugate g (char ρ) :=
  char_eq (fun σ h => char_of_notMem _ (mt (e σ).2 h)) fun σ => (char_coe ρ (conjHom e σ)).symm

protected theorem IsChar.conjugate (h : IsChar H f) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsChar H' (conjugate g f) := by
  obtain ⟨_, ρ, rfl⟩ := h; exact ⟨_, ρ.comp (conjHom e), char_conjHom e ρ⟩

protected theorem IsChar.induce [H.FiniteIndex] (h : IsChar H f) (l : H ≤ H') : IsChar H' (induce H H' f) := by
  have o := (induce_mem_classes h.mem_classes l).1
  obtain ⟨d, ρ, rfl⟩ := h
  let E σ := if h : σ ∈ H then ρ ⟨σ, h⟩ else 0
  have R {σ} := existsUnique_reps (σ := σ) (relIndex_ne_zero H H')
  refine isChar_of (fun σ => compRingEquiv (reps H H') (Fin d) K (of fun a b => E (a.1⁻¹ * σ * b))) ?_ (fun σ τ => ?_) o fun σ => ?_
  · rw [← map_one (compRingEquiv ..)]; congr 1; ext a b : 1
    obtain rfl | ne := eq_or_ne a b
    · simpa [E, -map_one] using! map_one ρ
    · have : a.1⁻¹ * b ∉ H := fun k => ne (Subtype.ext ((R (mem_of_mem_reps b.2)).unique ⟨a.2, k⟩ ⟨b.2, by simp⟩))
      simp [E, ne, this]
  · rw [← map_mul]; congr 1; ext a c : 1
    obtain ⟨b, ⟨m, k⟩, u⟩ := R (mul_mem (inv_mem σ.2) (mem_of_mem_reps a.2))
    replace k : a.1⁻¹ * σ * b ∈ H := by simpa using inv_mem k
    rw [mul_apply, Fintype.sum_eq_single ⟨b, m⟩ fun b' ne => ?_]
    · have e : a.1⁻¹ * (σ * τ).1 * c = a.1⁻¹ * σ * b * (b⁻¹ * τ * c) := by simp [mul_assoc]
      simp only [of_apply, e]
      by_cases i : b⁻¹ * τ * c ∈ H <;> simp [E, H.mul_mem_cancel_left k, k, i, ← map_mul]
    · have : a.1⁻¹ * σ * b' ∉ H := fun k => ne (Subtype.ext (u _ ⟨b'.2, by simpa using inv_mem k⟩))
      simp [E, this]
  · rw [induce_apply, ← Finset.sum_coe_sort, trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases i : a.1⁻¹ * σ * a ∈ H <;> simp [E, char, i, trace]

def twistRep (χ : G →* K) (ρ : H →* Matrix n n K) : H →* Matrix n n K where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' _ _ := by rw [smul_mul_smul_comm]; simp

theorem char_twistRep (χ : G →* K) (ρ : H →* Matrix n n K) : char (twistRep χ ρ) = ⇑χ * char ρ := char_eq (by simp +contextual [char]) (by simp [twistRep])

theorem irreducible_twistRep {d} {ρ : H →* Matrix (Fin d) (Fin d) K} (i : IsIrreducible ρ) (χ : G →* K) : IsIrreducible (twistRep χ ρ) :=
  ⟨i.1, fun V s => i.2 V fun σ x m => by simpa [twistRep, smul_mulVec, V.smul_mem_iff ((Group.isUnit σ.1).map χ).ne_zero] using s σ x m⟩

theorem isIrr_hom (χ : G →* ℂ) : IsIrr H (unit H * ⇑χ) :=
  ⟨1, twistRep χ 1, ⟨one_pos, fun V _ => (is_simple_module_of_finrank_eq_one (Module.finrank_fin_fun ℂ)).eq_bot_or_eq_top V⟩,
    char_eq (by simp +contextual) (by simp [twistRep])⟩

theorem isIrr_unit : IsIrr H (unit H) := by convert isIrr_hom (H := H) 1; ext; simp

namespace IsIrr

theorem isChar (h : IsIrr H u) : IsChar H u := let ⟨d, ρ, _, e⟩ := h; ⟨d, ρ, e⟩

protected theorem conjugate (h : IsIrr H u) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsIrr H' (conjugate g u) := by
  obtain ⟨_, ρ, i, rfl⟩ := h
  refine ⟨_, ρ.comp (conjHom e), ⟨i.1, fun V s => i.2 V fun σ => ?_⟩, char_conjHom e ρ⟩
  simpa [conjHom, mul_assoc] using s ⟨g * σ * g⁻¹, by simp [e, mul_assoc]⟩

theorem twist (h : IsIrr H u) (χ : G →* ℂ) : IsIrr H (⇑χ * u) := by
  obtain ⟨d, ρ, i, rfl⟩ := h
  exact ⟨d, _, irreducible_twistRep i χ, char_twistRep χ ρ⟩

protected theorem dual (h : IsIrr H u) : IsIrr H (dual u) := by
  obtain ⟨d, ρ, i, rfl⟩ := h
  refine ⟨d, ⟨⟨fun g => (ρ g⁻¹)ᵀ, by simp⟩, by simp⟩, ⟨i.1, fun V s => ?_⟩, char_eq (by simp +contextual [dual, char]) fun g => (char_coe ρ g⁻¹).symm⟩
  let e := dotProductEquiv ℂ (Fin d)
  have j := Submodule.comap_injective_of_surjective e.surjective
  obtain k | k := i.2 (V.dualAnnihilator.comap e.toLinearMap) fun g x m => by
    simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at m ⊢
    intro y k
    simpa [e, dotProduct_mulVec, vecMul_transpose] using m _ (s g⁻¹ y k)
  · exact .inr (Submodule.dualAnnihilator_eq_bot_iff.1 (j (by simpa using k)))
  · exact .inl (Submodule.dualAnnihilator_eq_top_iff.1 (j (by simpa using k)))

end IsIrr

theorem char_one (ρ : H →* Matrix n n K) : char ρ 1 = Fintype.card n := by simpa using char_coe ρ 1

@[simp] theorem dim_char (ρ : H →* Matrix n n ℂ) : dim (char ρ) = Fintype.card n := by simp [dim, char_one]
theorem IsChar.cast_dim (h : IsChar H u) : (dim u : ℂ) = u 1 := by obtain ⟨_, ρ, rfl⟩ := h; simp [char_one]
theorem IsIrr.dim_pos (h : IsIrr H u) : 0 < dim u := by obtain ⟨_, ρ, i, rfl⟩ := h; simpa using i.1
theorem IsIrr.one_ne_zero (h : IsIrr H u) : u 1 ≠ 0 := by simpa [← h.isChar.cast_dim] using h.dim_pos.ne'
theorem IsIrr.ne_zero (h : IsIrr H u) : u ≠ 0 := fun e => h.one_ne_zero (congrFun e 1)

theorem eigen_eq {s : Multiset ℂ} (h : ∀ j : ℕ, u (σ ^ j) = (s.map (· ^ j)).sum) : eigen u σ = s := by
  have k : ∃ s : Multiset ℂ, ∀ j : ℕ, u (σ ^ j) = (s.map (· ^ j)).sum := ⟨s, h⟩
  rw [eigen, dite_eq_left k]
  exact Motives.Arithmetic.eq_of_power_sums fun j => (k.choose_spec j).symm.trans (h j)

theorem char_pow (ρ : H →* Matrix n n ℂ) (g : H) (j : ℕ) : char ρ (g.1 ^ j) = ((ρ g).charpoly.roots.map (· ^ j)).sum := by
  rw [← H.coe_pow, char_coe, map_pow]; simpa [aroots] using Motives.Arithmetic.trace_pow ℂ (ρ g) j

theorem eigen_char (ρ : H →* Matrix n n ℂ) (g : H) : eigen (char ρ) g = (ρ g).charpoly.roots := eigen_eq (char_pow ρ g)

namespace IsChar
variable {v : G → ℂ} (h : IsChar H u) (i : σ ∈ H)
include h i

theorem apply_pow (j : ℕ) : u (σ ^ j) = ((eigen u σ).map (· ^ j)).sum := by
  obtain ⟨_, ρ, rfl⟩ := h; lift σ to H using i; rw [eigen_char, char_pow]

theorem sum_eigen : (eigen u σ).sum = u σ := by simpa using (h.apply_pow i 1).symm
theorem card_eigen : (eigen u σ).card = dim u := by simpa [← h.cast_dim] using (h.apply_pow i 0).symm
theorem eigen_pow (j : ℕ) : eigen u (σ ^ j) = (eigen u σ).map (· ^ j) := eigen_eq fun a => by simp [← pow_mul, h.apply_pow i]
theorem eigen_add (k : IsChar H v) : eigen (u + v) σ = eigen u σ + eigen v σ := eigen_eq fun j => by simp [h.apply_pow i, k.apply_pow i]

theorem eigen_mul (k : IsChar H v) : eigen (u * v) σ = (eigen u σ).bind fun a => (eigen v σ).map (a * ·) := eigen_eq fun j => by
  simp [h.apply_pow i, k.apply_pow i, Multiset.map_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem eigen_twist (χ : G →* ℂ) : eigen (⇑χ * u) σ = (eigen u σ).map (χ σ * ·) := eigen_eq fun j => by
  simp [h.apply_pow i, mul_pow, Multiset.sum_map_mul_left]

theorem mem_eigen_dual {z : ℂ} (m : z ∈ eigen u σ) : z ≠ 0 ∧ z⁻¹ ∈ eigen (dual u) σ := by
  rw [eigen_eq (u := dual u) (s := eigen u σ⁻¹) fun j => by rw [← h.apply_pow (inv_mem i), inv_pow, dual]]
  obtain ⟨_, ρ, rfl⟩ := h; lift σ to H using i
  simp only [← H.coe_inv, eigen_char, mem_roots (charpoly_monic _).ne_zero, ← mem_spectrum_iff_isRoot_charpoly] at m ⊢
  exact ⟨spectrum.ne_zero_of_mem_of_unit (a := ρ.toHomUnits σ) m, spectrum.inv₀_mem_inv (a := ρ.toHomUnits σ) m⟩

theorem norm_le {B : ℝ} (b : ∀ z ∈ eigen u σ, ‖z‖ ≤ B) : ‖u σ‖ ≤ dim u * B := by
  rw [← h.sum_eigen i, ← h.card_eigen i]
  exact (norm_multiset_sum_le _).trans (by simpa using Multiset.sum_le_card_nsmul ((eigen u σ).map norm) B (by simpa using b))

end GaussianFoundations.SlidingFunctions.Systems.IsChar
