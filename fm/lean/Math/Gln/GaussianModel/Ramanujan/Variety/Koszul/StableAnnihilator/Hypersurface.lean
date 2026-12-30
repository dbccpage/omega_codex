import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.ExtAnnihilator

noncomputable section

namespace RamanujanBound.Stable

open Finsupp Function

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {X : Type} {c e f u : A} {n : ℕ}

variable (A B X) in
def reduce : (X →₀ A) →ₗ[A] X →₀ B := mapRange.linearMap (Algebra.linearMap A B)

theorem reduce_apply (x : X →₀ A) (i : X) : reduce A B X x i = algebraMap A B (x i) := rfl

theorem reduce_surjective (hs : Surjective (algebraMap A B)) : Surjective (reduce A B X) :=
  mapRange_surjective _ (map_zero _) hs

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem sum_reduce (v : X → M) (x : X →₀ A) : linearCombination B v (reduce A B X x) = linearCombination A v x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y h h' => simp only [map_add, h, h']
  | single i a => simp [reduce]

variable (B) in
def Divides (f e : A) : Prop := algebraMap A B f = 0 ∧ ∃ φ : RingHom.ker (algebraMap A B) →ₗ[A] A, ∀ a, f * φ a = e * a

theorem Divides.smul (h : Divides B f e) (m : M) : f • m = 0 := by
  rw [← algebraMap_smul B, h.1, zero_smul]

theorem Divides.free (h : Divides B f e) (X : Type) : ∃ φ : LinearMap.ker (reduce A B X) →ₗ[A] X →₀ A, ∀ x, f • φ x = e • x.1 := by
  obtain ⟨φ, hφ⟩ := h.2
  let g (i : X) : LinearMap.ker (reduce A B X) →ₗ[A] RingHom.ker (algebraMap A B) :=
    (lapply i).restrict fun x hx => congr($(LinearMap.mem_ker.1 hx) i)
  refine ⟨⟨⟨fun x => onFinset x.1.support (fun i => φ (g i x)) fun i hi => mem_support_iff.2 fun z => hi ?_, ?_⟩, ?_⟩, fun x => ?_⟩
  · rw [show g i x = 0 from Subtype.ext z, map_zero]
  · intro x y; ext i; simp
  · intro a x; ext i; simp
  · ext i; exact hφ (g i x)

theorem Divides.kills_free (h : Divides B f e) (hs : Surjective (algebraMap A B)) (X : Type) : Kills e (n + 1) (.of A (X →₀ B)) := by
  obtain ⟨φ, hφ⟩ := h.free X
  refine (kills_ker (reduce_surjective hs)).2 (kills_of_stable (mem_stable φ ((f • LinearMap.id).codRestrict _ fun x => ?_)
    fun x => Subtype.ext (hφ x)))
  exact ((reduce A B X).map_smul f x).trans (h.smul _)

theorem exists_twist {F K N : Type} [AddCommGroup F] [Module A F] [AddCommGroup K] [Module A K] [AddCommGroup N] [Module A N]
    (D : A → A) (d : F →+ F) (hd : ∀ (a : A) x, d (a • x) = a • d x + D a • x) (i : K →ₗ[A] F) (r : F →ₗ[A] N) (hr : ∀ x, r (i x) = 0) :
    ∃ t : K →ₗ[A] N, ∀ x, t x = r (d (i x)) :=
  ⟨⟨⟨fun x => r (d (i x)), by simp⟩, fun a x => by simp [hd, hr]⟩, fun _ => rfl⟩

theorem exists_descent {K N : Type} [AddCommGroup K] [Module A K] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (hs : Surjective (algebraMap A B)) {q : K →ₗ[A] M} (hq : Surjective q) (t : K →ₗ[A] N) (ht : ∀ x, q x = 0 → t x = 0) :
    ∃ s : M →ₗ[B] N, ∀ x, s (q x) = t x :=
  ⟨((LinearMap.ker q).liftQ t ht ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap).extendScalarsOfSurjective hs, fun x => by simp; rfl⟩

theorem Divides.stable (h : Divides B f e) (hs : Surjective (algebraMap A B)) (D : Derivation ℤ A A) (hu : f * D f = f * u)
    {K : Type} [AddCommGroup K] [Module A K] {i : K →ₗ[A] X →₀ A} (hi : Injective i) (m : (X →₀ A) →ₗ[A] K) (hm : ∀ x, i (m x) = f • x)
    (q : K →ₗ[A] M) (hq : Surjective q) (hk : ∀ x, q x = 0 ↔ reduce A B X (i x) = 0)
    (hc : c ∈ stable A K) : algebraMap A B (e * c * u) ∈ stable B M := by
  obtain ⟨φ, hφ⟩ := h.free X
  obtain ⟨w, hw⟩ := hc
  obtain ⟨d, hd⟩ : ∃ d : (X →₀ A) →+ X →₀ A, ∀ (a : A) x, d (a • x) = a • d x + D a • x :=
    ⟨mapRange.addMonoidHom D.toLinearMap.toAddMonoidHom, fun a x => by ext i; simp [mul_comm]⟩
  obtain ⟨r, hv⟩ : ∃ r : K →ₗ[A] K →₀ B, ∀ x, linearCombination B q (r x) = c • q x := ⟨reduce A B K ∘ₗ w, fun x => by
    rw [← q.map_smul, ← hw, apply_linearCombination]; exact sum_reduce _ _⟩
  obtain ⟨t, td⟩ : ∃ t : K →ₗ[A] K →₀ B, ∀ x, t x = r (m (d (i x))) := exists_twist D d hd i (r ∘ₗ m) fun x => by
    rw [LinearMap.comp_apply, hi ((hm _).trans (i.map_smul f x).symm), r.map_smul, h.smul]
  obtain ⟨s, hs'⟩ := exists_descent hs hq (e • (u • r - t)) fun x hx => by
    obtain ⟨y, hy⟩ : ∃ y, m y = e • x := ⟨φ ⟨i x, (hk x).1 hx⟩, hi (by rw [hm, hφ, i.map_smul])⟩
    have : D f • m y = u • m y := hi (by rw [i.map_smul, i.map_smul, hm, smul_smul, smul_smul, mul_comm, hu, mul_comm])
    rw [LinearMap.smul_apply, ← LinearMap.map_smul, ← hy, LinearMap.sub_apply, LinearMap.smul_apply, td, hm, hd, m.map_add, m.map_smul,
      m.map_smul, this, r.map_add, r.map_smul, r.map_smul, h.smul, zero_add, sub_self]
  refine mem_stable s (linearCombination B q) (hq.forall.2 fun x => ?_)
  have : linearCombination B q (t x) = 0 := by rw [td, hv, (hk (m _)).2 (by rw [hm, LinearMap.map_smul, h.smul]), smul_zero]
  rw [hs', LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, LinearMap.map_sub, this, sub_zero,
    LinearMap.map_smul_of_tower, hv, algebraMap_smul, smul_smul, smul_smul, mul_right_comm]

theorem Divides.kills (h : Divides B f e) (hs : Surjective (algebraMap A B)) (D : Derivation ℤ A A) (hu : f * D f = f * u)
    (hc : Kills c (n + 1) (.of A M)) : Kills (algebraMap A B (e ^ (n + 1) * c * u)) (n + 1) (.of B M) := by
  induction n generalizing c M with
  | zero =>
    rw [kills_ker (linearCombination_id_surjective _ M)] at hc ⊢
    rw [zero_add, pow_one]
    refine kills_of_stable (h.stable hs D hu (LinearMap.ker (linearCombination A (id : M → M))).injective_subtype
      ((f • LinearMap.id).codRestrict _ fun x => (map_smul _ f x).trans (h.smul _)) (fun _ => rfl)
      ⟨⟨fun x => ⟨reduce A B M x.1, (sum_reduce _ _).trans x.2⟩, fun _ _ => Subtype.ext (map_add _ _ _)⟩,
        fun _ _ => Subtype.ext (map_smul _ _ _)⟩ (fun y => ?_) (fun x => Subtype.ext_iff) hc.stable)
    obtain ⟨x, hx⟩ := reduce_surjective hs y.1
    exact ⟨⟨x, (sum_reduce (B := B) _ _).symm.trans (hx ▸ y.2)⟩, Subtype.ext hx⟩
  | succ n ih =>
    have p := linearCombination_id_surjective B M
    rw [kills_ker p, pow_succ, mul_assoc _ e]
    have := Kills.left (LinearMap.shortExact_shortComplexKer (f := (linearCombination B id).restrictScalars A) p) (h.kills_free hs M) hc
    exact ih (M := LinearMap.ker (linearCombination B (id : M → M))) this

end RamanujanBound.Stable
