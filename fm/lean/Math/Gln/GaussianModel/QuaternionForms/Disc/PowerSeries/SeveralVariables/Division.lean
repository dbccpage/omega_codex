import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Expansion
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.Main

noncomputable section
namespace QuaternionForms.DiscSeries
open GaussianFoundations.Laurent Set Function Filter Topology Series
open PowerSeries (X C coeff)
open scoped PowerSeries MvPowerSeries.WithPiTopology

variable {F E R σ κ : Type} [VField F] [VField E] [Ring R] [UniformSpace R] [Fintype κ] {i : σ} {Φ : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries σ R}
  {z w G : MvPowerSeries σ R} {f g : (𝒪 F)⟦X⟧} {p : κ → 𝒪 F} {b : κ → (𝒪 F)⟦X⟧} {S : Set Site}

structure IsSubst (i : σ) (Φ : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries σ R) : Prop where
  one : Φ 1 = 1
  var : Φ X = .X i
  mem (a) : Φ (C a) ∈ without i
  continuous : Continuous fun a => Φ (C a)

structure Stable (i : σ) (Φ : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries σ R) (S : Set Site) (G : MvPowerSeries σ R) : Prop where
  mem : G ∈ without i
  closed : IsClosed (img G : Set (MvPowerSeries σ R))
  stab {a} : Lies S a → Φ (C a) ∈ RIdeal.stab (img G)

theorem lies_rem (B : IsBasisMod C (img f) p b) (l : Lies S (f, p, b)) (k : Lies S g) (m) : Lies S (B.rem g m) := (lies_pair l k).of fun σ e => by
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  rw [B.smul_rem (by simp) (by simp [e]), e.2]

theorem exists_quotient (B : IsBasisMod C (img f) p b) (l : Lies S (f, p, b)) (k : Lies S g) : ∃ q, Lies S q ∧ g - ∑ m, b m * C (B.rem g m) = f * q := by
  obtain ⟨q, e⟩ := mem_img.1 (B.sub_rem g)
  have : Lies S (f * q) := e ▸ lies_sub k (lies_sum fun m _ => lies_mul ((lies_prod.1 (lies_prod.1 l).2).2.apply m) ((constHom _ _).lies (lies_rem B l k m)))
  refine ⟨q, (lies_pair (lies_prod.1 l).1 this).of fun σ e => (division B).cancel ?_, e⟩
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  simpa [e.1] using e.2

namespace IsSubst

variable (h : IsSubst i Φ)

def base : 𝒪 F →+* MvPowerSeries σ R := RingHom.comp { Φ with map_one' := h.one } C

@[simp] theorem base_apply (a) : h.base a = Φ (C a) := rfl

@[simp] theorem collapse_map : collapse i (PowerSeries.map h.base g) = Φ g :=
  Series.hom_ext ((collapse i).comp (PowerSeries.map h.base)) Φ (fun a => show collapse i (PowerSeries.map h.base (C a)) = Φ (C a) by simp)
    (fun _ => show collapse i (PowerSeries.map h.base X) = Φ X by simp [h.var]) (fun _ => show (Φ X).constantCoeff = 0 by simp [h.var]) g

theorem expand_apply : expand i (Φ g) = PowerSeries.map h.base g := by rw [← h.collapse_map, expand_collapse (by simp [h.mem])]

include h in
theorem mem_stab (s : Stable i Φ S G) (l : Lies S g) : Φ g ∈ RIdeal.stab (img G) := fun z => by
  simp only [mem_img_iff_expand (z := z) s.mem, mem_img_iff_expand (z := _ * z) s.mem, map_mul, h.expand_apply, PowerSeries.coeff_mul]
  exact fun k n => sum_mem fun _ _ => s.stab (lies_iff₁.1 l _) _ (k _)

variable [VComplete F] [IsUniformAddGroup R] [IsTopologicalRing R] [CompleteSpace R] [T2Space R] [Bounded R] (B : IsBasisMod C (img f) p b)

include B in
theorem div : Division (PowerSeries.map h.base f) (fun m => h.base (p m)) fun m => PowerSeries.map h.base (b m) :=
  division_map (division B) h.base h.continuous

def rem (m : κ) : MvPowerSeries σ R →+ MvPowerSeries σ R := .mk' (fun z => (h.div B).rem (expand i z) m) (by simp)

theorem rem_apply (m) : h.rem B m z = (h.div B).rem (expand i z) m := rfl
theorem rem_subst (m) : h.rem B m (Φ g) = Φ (C (B.rem g m)) := by rw [rem_apply, h.expand_apply]; exact rem_map (division B) h.base h.continuous g m
theorem rem_mul (k : w ∈ without i) (m) : h.rem B m (z * w) = h.rem B m z * w := by simp [rem_apply, expand_without k]
theorem continuous_rem (m) : Continuous (h.rem B m) := ((small_map (division B) h.base h.continuous).continuous m).comp continuous_expand

theorem sub_rem (z) : z - ∑ m, Φ (b m) * h.rem B m z ∈ img (Φ f) :=
  mem_img.2 (by simpa [rem_apply] using map_dvd (collapse i) (mem_img.1 ((h.div B).sub_rem (expand i z))))

theorem mem_iff : z ∈ img (Φ f) ↔ ∀ m, h.rem B m z = 0 :=
  ⟨fun k => congrFun ((h.div B).rem_eq_zero.2 (mem_img.2 (h.expand_apply ▸ map_dvd _ (mem_img.1 k)))), fun k => by simpa [k] using h.sub_rem B z⟩

theorem rem_mem_of {I : AddSubgroup (MvPowerSeries σ R)} (c : IsClosed (I : Set (MvPowerSeries σ R))) {m}
    (k : ∀ n, Φ (C (B.rem (X ^ n) m)) * coeff n (expand i z) ∈ I) : h.rem B m z ∈ I := by
  refine c.mem_of_tendsto ((small_map (division B) h.base h.continuous).tendsto (expand i z) m) (.of_forall fun _ => sum_mem fun n _ => ?_)
  have := k n
  rwa [← h.rem_subst B, rem_apply, h.expand_apply, map_pow, PowerSeries.map_X] at this

theorem rem_mem (m z) : h.rem B m z ∈ without i :=
  h.rem_mem_of B (I := (without i).toAddSubgroup) isClosed_without fun _ => (without i).mul_mem (h.mem _) (expand_mem _)

theorem rem_sum {r : κ → MvPowerSeries σ R} (k : ∀ m, r m ∈ without i) (m) : h.rem B m (∑ m, Φ (b m) * r m) = Φ (C (p m)) * r m := by
  classical
  simp [h.rem_mul B (k _), rem_subst, B.rem_basis, apply_ite]

theorem rem_colon {ι : Type} [Fintype ι] {g' : (𝒪 F)⟦X⟧} {p' : ι → 𝒪 F} {b'} (D : IsBasisMod C (img g') p' b') (d : f ∣ g * g') (m z) :
    h.rem B m (Φ g * z) = ∑ l, Φ (C (B.rem (g * b' l) m)) * h.rem D l z := by
  have := (h.mem_iff B).1 (mem_img.2 ((map_mul Φ g g' ▸ map_dvd Φ d).trans (mul_dvd_mul_left _ (mem_img.1 (h.sub_rem D z))))) m
  simpa only [mul_sub, map_sub, sub_eq_zero, Finset.mul_sum, map_sum, ← mul_assoc, ← map_mul Φ, h.rem_mul B (h.rem_mem D _ _), rem_subst] using this

theorem idem_rem (m z) : Φ (C (p m)) * h.rem B m z = h.rem B m z := (h.div B).idem_rem _ m

theorem rem_mem_img (s : Stable i Φ S G) (l : Lies S (f, p, b)) (k : z ∈ img G) (m) : h.rem B m z ∈ img G :=
  h.rem_mem_of B (I := (img G).toAddSubgroup) s.closed fun n => s.stab (lies_rem B l (.of_fixed (by simp [smul_pow'])) m) _ ((mem_img_iff_expand s.mem).1 k n)

theorem mem_sup_iff (s : Stable i Φ S G) (l : Lies S (f, p, b)) : z ∈ img (Φ f) ⊔ img G ↔ ∀ m, h.rem B m z ∈ img G := by
  rw [Submodule.mem_sup]
  refine ⟨?_, fun k => ⟨_, h.sub_rem B z, _, sum_mem fun m _ => h.mem_stab s ((lies_prod.1 (lies_prod.1 l).2).2.apply m) _ (k m), sub_add_cancel ..⟩⟩
  rintro ⟨x, a, y, k, rfl⟩
  simpa [(h.mem_iff B).1 a] using h.rem_mem_img B s l k

include h B in
theorem regular (k : Φ f * z = 0) : z = 0 := by
  simpa using congrArg (collapse i) ((h.div B).regular (f := expand i z) (by rw [← h.expand_apply, ← map_mul, k, map_zero]))

include h B in
theorem regular_mod (s : Stable i Φ S G) (l : Lies S (f, p, b)) (k : Φ f * z ∈ img G) : z ∈ img G := by
  obtain ⟨q₁, l₁, e₁⟩ := exists_quotient B l (g := 1) lies_one
  choose q lq e using fun m => exists_quotient B l (g := X * b m) (lies_mul (.of_fixed (by simp)) ((lies_prod.1 (lies_prod.1 l).2).2.apply m))
  have t (m) : collapse i (tails (h.div B).toIsBasisMod (expand i (Φ f * z)) m) ∈ img G := by
    have (n : ℕ) : G ∣ (h.div B).rem (tail (n + 1) (expand i (Φ f * z))) m := by
      have o := expand_collapse (i := i) (g := tail (n + 1) (expand i (Φ f * z))) fun _ => by rw [tail, PowerSeries.coeff_mk]; exact expand_mem _
      rw [← o]
      exact mem_img.1 (h.rem_mem_img B s l ((mem_img_iff_expand s.mem).2 fun _ => by
        rw [o, tail, PowerSeries.coeff_mk]; exact (mem_img_iff_expand s.mem).1 k _) m)
    choose q e using this
    exact mem_img.2 ⟨collapse i (.mk q), by
      rw [← collapse_C (i := i) (z := G), ← map_mul]; congr 1; ext1; simp only [tails, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, e]⟩
  have r (g) : collapse i (PowerSeries.map h.base g - ∑ m, PowerSeries.map h.base (b m) * C ((h.div B).rem (PowerSeries.map h.base g) m)) =
      Φ (g - ∑ m, b m * C (B.rem g m)) := by simp [← h.rem_subst B, rem_apply, h.expand_apply]
  have r₁ := r 1
  have r₂ (m) := r (X * b m)
  have o := congrArg (collapse i) (sub_rem_eq (h.div B).toIsBasisMod (expand i (Φ f * z)))
  rw [map_one, e₁] at r₁
  simp only [map_mul, PowerSeries.map_X, e] at r₂
  rw [map_add, map_mul (collapse i), map_sum, r₁] at o
  simp only [← h.rem_apply B, (h.mem_iff B).1 (mul_mem_img _ z), map_zero, mul_zero, Finset.sum_const_zero, sub_zero, collapse_expand, map_mul (collapse i),
    r₂, map_mul Φ, mul_assoc, ← Finset.mul_sum, ← mul_add] at o
  rw [← sub_eq_zero, ← mul_sub] at o
  rw [sub_eq_zero.1 (h.regular B o)]
  exact add_mem (h.mem_stab s l₁ _ k) (sum_mem fun m _ => h.mem_stab s (lq m) _ (t m))

theorem map_rem {R' τ : Type} [Ring R'] [UniformSpace R'] [IsUniformAddGroup R'] [IsTopologicalRing R'] [CompleteSpace R'] [T2Space R'] [Bounded R']
    {j : τ} {Φ' : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries τ R'} (k : IsSubst j Φ') (Ψ : MvPowerSeries σ R →+* MvPowerSeries τ R')
    (o : ∀ z ∈ without i, Ψ z ∈ without j) (e : ∀ g, Lies S g → Ψ (Φ g) = Φ' g) (l : Lies S (f, p, b)) (m z) : k.rem B m (Ψ z) = Ψ (h.rem B m z) := by
  simp only [lies_prod] at l
  have := map_dvd Ψ (mem_img.1 (h.sub_rem B z))
  simp only [e _ l.1, map_sub, map_sum, map_mul, e _ (l.2.2.apply _)] at this
  have := (k.mem_iff B).1 (mem_img.2 this) m
  rwa [map_sub, k.rem_sum B fun _ => o _ (h.rem_mem B _ _), ← e (C (p m)) ((constHom _ _).lies (l.2.1.apply m)), ← map_mul, idem_rem, sub_eq_zero] at this

variable [VComplete E]

include B in
theorem isStronglyClosed_of_rem_mem {Φ : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries σ (𝒪 E)} (h : IsSubst i Φ) {I J : RIdeal (MvPowerSeries σ (𝒪 E))} (k : IsStronglyClosed J)
    (e : ∀ z, z ∈ I ↔ ∀ m, h.rem B m z ∈ J) : IsStronglyClosed I := fun z c u l a t => (e z).2 fun m => k _ c _ l (fun n => (e _).1 (a n) m) <| by
  simpa [comp_def, h.rem_mul B (C_mem_without _)] using ((h.continuous_rem B m).tendsto 0).comp t

include B in
theorem firm_img_of_isSubst {Φ : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries σ (𝒪 E)} (h : IsSubst i Φ) : IsStronglyClosed (img (Φ f)) := h.isStronglyClosed_of_rem_mem B firm_bot_mvPowerSeries fun _ => h.mem_iff B

end IsSubst
end QuaternionForms.DiscSeries
