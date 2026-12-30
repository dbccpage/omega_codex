import Gln.Reciprocity.FontaineMazur.DeRham.Loss.JetLattices

noncomputable section

open Polynomial

namespace FontaineMazurTheory.DeRham.Kummer.Jets

open Jet (orderSupportSubmodule mem_orderSupportSubmodule IsSystem)

variable {O α : Type} [CommRing O] {s : Set α} {m n : ℕ} {f : α → O[X]}

theorem mem_orderSupportSubmodule_iff : f ∈ orderSupportSubmodule O s n ↔ (∀ a, X ^ n ∣ f a) ∧ ∀ a ∉ s, f a = 0 := by
  simp only [mem_orderSupportSubmodule, X_pow_dvd_iff, Polynomial.ext_iff, coeff_zero]
  grind

theorem mem_slab_univ_iff : f ∈ orderSupportSubmodule O .univ n ↔ ∀ a, X ^ n ∣ f a := by simp [mem_orderSupportSubmodule_iff]

theorem orderSupportSubmodule_mono₂ {t : Set α} (h : s ⊆ t) (le : m ≤ n) : orderSupportSubmodule O s n ≤ orderSupportSubmodule O t m :=
  fun _ hf a j hj => hf a j (hj.imp (mt (@h a)) le.trans_lt')

theorem mem_pow_smul {M : Type} [AddCommGroup M] [Module O M] {ϖ : O} {N : Submodule O M} {f : M} :
    f ∈ Ideal.span {ϖ} ^ n • N ↔ ∃ g ∈ N, ϖ ^ n • g = f := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

theorem mem_copies {β : Type} {Y : Submodule O (α → O[X])} {f : β × α → O[X]} :
    f ∈ Jet.copies β Y ↔ ∀ b, (fun a => f (b, a)) ∈ Y := Submodule.mem_iInf _

variable {B R : Type} [CommRing B] [CommRing R] [Algebra O B] [Algebra O R]

def jets (ev : (α → O[X]) →ₗ[O] R) (i : B →ₐ[O] R) (y : R) (n : ℕ) : Submodule O (α → O[X]) where
  carrier := {f | ∃ g, y ^ n ∣ ev f - i g}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g + g', by simpa only [map_add, add_sub_add_comm] using h.add h'⟩
  smul_mem' := fun c _ ⟨g, h⟩ => ⟨c • g, by simpa only [map_smul, smul_sub] using dvd_smul_of_dvd c h⟩

structure IsChart (ev : (α → O[X]) →ₗ[O] R) (y : R) : Prop where
  dvd_iff : ∀ {n f}, y ^ n ∣ ev f ↔ f ∈ orderSupportSubmodule O .univ n
  exists_dvd : ∀ n g, ∃ f, y ^ n ∣ ev f - g

variable {ev : (α → O[X]) →ₗ[O] R} {i : B →ₐ[O] R} {y : R} {x : B}

theorem IsChart.orderSupportSubmodule_le_jets (h : IsChart ev y) : orderSupportSubmodule O .univ n ≤ jets ev i y n :=
  fun _ hf => ⟨0, by simpa using h.dvd_iff.2 hf⟩

theorem pow_dvd_of_pow_dvd_map (reg : IsLeftRegular y) {w : R} (eq : i x = y * w)
    (cancel : ∀ g, y ∣ w * g → y ∣ g) (sat : ∀ g, y ∣ i g → x ∣ g) {g : B} (h : y ^ n ∣ i g) : x ^ n ∣ g := by
  have key (k : ℕ) (g) (h : y ∣ w ^ k * g) : y ∣ g := by
    induction k with
    | zero => simpa using h
    | succ k ih => exact ih (cancel _ (by rwa [← mul_assoc, ← pow_succ']))
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, rfl⟩ := ih ((pow_dvd_pow _ n.le_succ).trans h)
    rw [map_mul, map_pow, eq, mul_pow, mul_assoc, pow_succ, (reg.pow n).dvd_cancel_left] at h
    exact pow_succ x n ▸ mul_dvd_mul_left _ (sat _ (key n _ h))

theorem IsChart.isSystem (h : IsChart ev y) (reg : IsLeftRegular y) {ϖ : O} {c Δ : ℕ} {v : α → O[X]} {V : R}
    (hv : ∀ a, IsCoprime (v a) X) (hV : IsCoprime V y) (mul : ∀ f, ev (fun a => X * v a * f a) = y * V * ev f)
    (eq : i x = ϖ ^ Δ • (y * V)) (sat : ∀ n g, y ^ n ∣ i g → x ^ n ∣ g)
    (bounded : ∀ n (g : R), ∃ f, y ^ n ∣ ϖ ^ (c * n) • g - i f) :
    IsSystem (Ideal.span {ϖ}) c Δ (jets ev i y) := by
  have key (n m) (le : m ≤ n) (a : O) (f g) (hg : y ^ m ∣ ev f - a • i g) :
      ∃ f' ∈ jets ev i y n, f - a • f' ∈ orderSupportSubmodule O .univ m := by
    obtain ⟨f', hf'⟩ := h.exists_dvd n (i g)
    exact ⟨f', ⟨g, hf'⟩, h.dvd_iff.1 <| by
      simpa [smul_sub] using hg.sub (dvd_smul_of_dvd a ((pow_dvd_pow _ le).trans hf'))⟩
  refine ⟨fun {m n} le => le_antisymm (sup_le (fun _ hf => hf.imp fun _ => (pow_dvd_pow _ le).trans) h.orderSupportSubmodule_le_jets)
    fun f ⟨g, hg⟩ => ?_, fun n f hf => ?_, fun n t => ?_⟩
  · obtain ⟨f', h₁, h₂⟩ := key n m le 1 f g (by rwa [one_smul])
    simpa using Submodule.add_mem_sup h₁ h₂
  · obtain ⟨f, -, rfl⟩ := mem_pow_smul.1 hf
    exact (bounded n (ev f)).imp fun _ h => by rwa [map_smul]
  let φ := LinearMap.mulLeft O fun a => (X * v a) ^ t
  have hφ (f) : ev (φ f) = (y * V) ^ t * ev f := by
    change ev (fun a => (X * v a) ^ t * f a) = _
    clear φ
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', mul_assoc, ← ih, ← mul]; simp only [pow_succ', mul_assoc]
  have iff (f g) : y ^ (n + t) ∣ ev (φ f) - i (x ^ t * g) ↔ y ^ n ∣ ev f - ϖ ^ (Δ * t) • i g := by
    rw [hφ, map_mul, map_pow, eq, _root_.smul_pow, ← pow_mul, smul_mul_assoc, ← mul_smul_comm, ← mul_sub, mul_pow,
      mul_assoc, add_comm, pow_add, (reg.pow t).dvd_cancel_left]
    exact ⟨hV.symm.pow.dvd_of_dvd_mul_left, (·.mul_left _)⟩
  refine ⟨φ, le_antisymm (fun f hf => ?_) (sup_le (fun f hf => ?_) fun f hf => ?_), fun a j =>
    le_antisymm (sup_le_sup_right (Submodule.map_le_iff_le_comap.2 fun f hf => ?_) _)
      (sup_le (fun f hf => ?_) le_sup_right)⟩
  · obtain ⟨g, hg⟩ := hf
    obtain ⟨g, rfl⟩ := sat t g ((dvd_sub_right (by rw [hφ, mul_pow, mul_assoc]; exact dvd_mul_right ..)).1
      ((pow_dvd_pow _ le_add_self).trans hg))
    obtain ⟨f', h₁, h₂⟩ := key n n le_rfl _ f g ((iff ..).1 hg)
    simpa using Submodule.add_mem_sup (mem_pow_smul (ϖ := ϖ) (n := Δ * t).2 ⟨f', h₁, rfl⟩) h₂
  · obtain ⟨f, ⟨g, hg⟩, rfl⟩ := mem_pow_smul.1 hf
    exact ⟨_, (iff _ g).2 (by rw [map_smul, ← smul_sub]; exact dvd_smul_of_dvd _ hg)⟩
  · exact ⟨_, (iff _ 0).2 (by simpa using h.dvd_iff.2 hf)⟩
  · rw [mem_orderSupportSubmodule_iff] at hf
    refine mem_orderSupportSubmodule_iff.2 ⟨fun b => ?_, fun b hb => mul_eq_zero_of_right _ (hf.2 b hb)⟩
    rw [add_comm, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right ..) _) (hf.1 b)
  classical
  rw [mem_orderSupportSubmodule_iff] at hf
  obtain ⟨g, hg⟩ := hf.1 a
  obtain ⟨p, q, one⟩ := (hv a).pow (m := t) (n := n)
  rw [← add_sub_cancel (φ (Pi.single a (X ^ j * (p * g)))) f]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem (mem_orderSupportSubmodule_iff.2
    ⟨fun b => ?_, fun b hb => Pi.single_eq_of_ne hb _⟩)) (h.orderSupportSubmodule_le_jets (mem_slab_univ_iff.2 fun b => ?_))
  · by_cases e : b = a <;> simp [e]
  · rcases eq_or_ne b a with rfl | ne
    · refine ⟨X ^ j * q * g, ?_⟩
      simp only [φ, Pi.sub_apply, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.single_eq_same, hg]
      linear_combination -(X ^ (j + t) * g) * one
    · simp [φ, ne, hf.2 b ne]

end FontaineMazurTheory.DeRham.Kummer.Jets
