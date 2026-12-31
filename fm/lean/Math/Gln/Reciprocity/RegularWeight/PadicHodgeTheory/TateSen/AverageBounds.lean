import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace AverageBounds
open CyclotomicGenerator GaloisAveraging

theorem perm_sum {U : Subgroup (Γ p)} {S : Finset (Γ p)}
    (hS0 : ∀ s ∈ S, s ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)))
    (hS1 : ∀ h ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)), ∃! s, s ∈ S ∧ s⁻¹ * h ∈ U) {M : Type} [AddCommMonoid M]
    (f : Γ p → M) (hf : ∀ a b, a⁻¹ * b ∈ U → a ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)) →
      b ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)) → f b = f a) {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p))) :
    ∑ s ∈ S, f (h * s) = ∑ s ∈ S, f s := by
  have key : ∀ h ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)), ∀ s ∈ S, ∃ t, t ∈ S ∧ t⁻¹ * (h * s) ∈ U :=
    fun h hh s hs => (hS1 _ (Subgroup.mul_mem _ hh (hS0 s hs))).exists
  choose! φ hφ using key
  have hin : ∀ h ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)), ∀ s ∈ S, φ h⁻¹ (φ h s) = s := fun h hh s hs => by
    have ht := hφ h hh s hs
    have hi := Subgroup.inv_mem _ hh
    refine (hS1 _ (Subgroup.mul_mem _ hi (hS0 _ ht.1))).unique (hφ _ hi _ ht.1) ⟨hs, ?_⟩
    have e : s⁻¹ * (h⁻¹ * φ h s) = ((φ h s)⁻¹ * (h * s))⁻¹ := by group
    rw [e]
    exact U.inv_mem ht.2
  have hi := Subgroup.inv_mem _ hh
  refine Finset.sum_nbij' (φ h) (φ h⁻¹) (fun s hs => (hφ h hh s hs).1) (fun s hs => (hφ _ hi s hs).1)
    (hin h hh) (fun s hs => by simpa using hin _ hi s hs) fun s hs => ?_
  exact hf _ _ (hφ h hh s hs).2 (hS0 _ (hφ h hh s hs).1) (Subgroup.mul_mem _ hh (hS0 s hs))

theorem bound {U : Subgroup (Γ p)} (hUn : U.Normal) {S : Finset (Γ p)} {α : Qp p}
    (hS0 : ∀ s ∈ S, s ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)))
    (hS1 : ∀ h ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)), ∃! s, s ∈ S ∧ s⁻¹ * h ∈ U) (hα1 : ‖α‖ ≤ p)
    (hα2 : ∑ s ∈ S, s α = 1) {m : ℕ} {γ : Γ p} (hγ : IsTowerGenerator U m γ) (hα : ∀ g ∈ Hmm U m, g α = α) (r : ℕ)
    {y : Qp p} (hy : ∀ g ∈ Hmm U (m + r), g y = y) : ‖av γ r y‖ ≤ p ^ 2 * ‖y‖ := by
  have hp := one_lt_p (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  by_cases hw : av γ r y = 0
  · rw [hw, norm_zero]; positivity
  have hnn : ∀ s : Γ p, ∀ k ∈ U, s⁻¹ * k * s ∈ U := fun s k hk => by
    simpa using hUn.conj_mem k hk s⁻¹
  have hwf : ∀ g ∈ Hmm U m, g (av γ r y) = av γ r y := fun g hg => galois_average_eq_of_mem_level hγ hy hg (hnn g)
  set w := av γ r y with hwd
  have hz : γ (α / w) = α / w := by
    rw [map_div₀, hα _ hγ.mem_Hmm, hwf _ hγ.mem_Hmm]
  set x := α / w * y with hxd
  have hx : ∀ g ∈ Hmm U (m + r), g x = x := fun g hg => by
    have hg' := Hmm_anti U (Nat.le_add_right m r) hg
    rw [hxd, map_mul, map_div₀, hα _ hg', hwf _ hg', hy _ hg]
  have hxa : av γ r x = α := by rw [hxd, average_mul_of_fixed hz, ← hwd, div_mul_cancel₀ _ hw]
  have hvf : ∀ h ∈ CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p)), h (∑ s ∈ S, s x) = ∑ s ∈ S, s x := fun h hh => by
    rw [map_sum]
    simp only [← AlgEquiv.mul_apply]
    refine perm_sum hS0 hS1 (fun s => s x) (fun a b hab ha hb => ?_) hh
    have he : a⁻¹ * b ∈ Hmm U (m + r) :=
      ⟨hab, (cyclotomicKernelSubgroup_le_level ⊤ _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hb)).2⟩
    have e : b = a * (a⁻¹ * b) := by group
    change b x = a x
    rw [e, AlgEquiv.mul_apply, hx _ he]
  obtain ⟨m', hm'⟩ := tower (H := ⊤) isOpen_univ _ hvf
  have hv' : ∀ g ∈ CyclotomicLevelSubgroup₂ p (m + (r + m')), g (∑ s ∈ S, s x) = ∑ s ∈ S, s x := fun g hg =>
    hm' g ⟨trivial, cyclotomicLevelSubgroup_anti (by omega) hg⟩
  have h1 : av γ (r + m') (∑ s ∈ S, s x) = 1 := by
    rw [map_sum, ← hα2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← galois_average_comm hγ.mem (hnn s) (fix_low hx), average_eq_average_of_le (hx _ (hγ.pow_mem r)) (Nat.le_add_right _ _), hxa]
  have h2 := norm_average_le_of_cyclotomic hγ hv'
  rw [h1, norm_one] at h2
  have h3 : ‖∑ s ∈ S, s x‖ ≤ ‖x‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun s _ => (norm_gal s x).le
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h4 : ‖x‖ ≤ p / ‖w‖ * ‖y‖ := by
    rw [hxd, norm_mul, norm_div]
    gcongr
  have h5 : (1 : ℝ) ≤ p * (p / ‖w‖ * ‖y‖) :=
    h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) hp0.le)
  have e : (p : ℝ) * (p / ‖w‖ * ‖y‖) = p ^ 2 * ‖y‖ / ‖w‖ := by field_simp
  rw [e, le_div_iff₀ hw0, one_mul] at h5
  exact h5

def Bd (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) : Prop :=
  ∀ (r : ℕ) (y : Qp p), (∀ g ∈ Hmm H (m + r), g y = y) → ‖av γ r y‖ ≤ p ^ 2 * ‖y‖
def Ch (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) : Prop := IsTowerGenerator H m γ ∧ ∀ k, Bd H (m + k) (γ ^ p ^ k)

theorem Ch.bd {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : Ch H m γ) : Bd H m γ := by
  simpa using h.2 0

theorem Generator₂.next {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) : IsTowerGenerator H (m + 1) (γ ^ p) := by
  simpa using h.pow 1

theorem Ch.next {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : Ch H m γ) : Ch H (m + 1) (γ ^ p) := by
  refine ⟨Generator₂.next h.1, fun k => ?_⟩
  have := h.2 (k + 1)
  rwa [show m + (k + 1) = m + 1 + k by omega, pow_succ', pow_mul] at this

theorem pow_diff (γ : Γ p) (y : Qp p) (k : ℕ) : ‖(γ ^ k) y - y‖ ≤ ‖γ y - y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (γ ^ (k + 1)) y - y = (γ ^ k) (γ y - y) + ((γ ^ k) y - y) by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [norm_gal]

theorem norm_natCast_p_algClosure : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by
  rw [norm_natCast_padicAlgClosure, Padic.norm_p]

theorem norm_sub_average_le {H : Subgroup (Γ p)} (r : ℕ) : ∀ (m : ℕ) (γ : Γ p), Ch H m γ → ∀ y : Qp p,
    (∀ g ∈ Hmm H (m + r), g y = y) → ‖y - av γ r y‖ ≤ p ^ 3 * ‖γ y - y‖ := by
  have hp := one_lt_p (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  induction r with
  | zero =>
    intro m γ h y hy
    rw [average_eq_self_of_fixed (hy _ h.1.mem_Hmm), sub_self, norm_zero]
    positivity
  | succ r ih =>
    intro m γ h y hy
    have hy1 : ∀ g ∈ Hmm H (m + 1 + r), g y = y := by
      rwa [show m + 1 + r = m + (r + 1) by omega]
    have hcj : ∀ g ∈ H, ∀ k ∈ H, g⁻¹ * k * g ∈ H := fun g hg k hk =>
      H.mul_mem (H.mul_mem (H.inv_mem hg) hk) hg
    have hu : ∀ g ∈ Hmm H (m + 1), g (av (γ ^ p) r y) = av (γ ^ p) r y := fun g hg =>
      galois_average_eq_of_mem_level (Generator₂.next h.1) hy1 hg (hcj g hg.1)
    set u := av (γ ^ p) r y with hud
    have h1 := ih (m + 1) (γ ^ p) (Ch.next h) y hy1
    have h2 : ‖(γ ^ p) y - y‖ ≤ ‖γ y - y‖ := pow_diff γ y p
    rw [average_succ, ← hud]
    have hf : γ u - u = av (γ ^ p) r (γ y - y) := by
      rw [map_sub, hud, galois_average_comm (Generator₂.next h.1).mem (hcj γ h.1.mem) (fix_low hy1)]
    have hb : ‖γ u - u‖ ≤ p ^ 2 * ‖γ y - y‖ := by
      rw [hf]
      refine Ch.bd (Ch.next h) r _ fun g hg => ?_
      rw [map_sub, hy1 g hg, fix_conj (K := Hmm H (m + 1 + r))
        (fun k hk => Hmm_conj (hcj γ h.1.mem) _ k hk) hy1 g hg]
    have hs := pow_mul_average_eq_sum γ 1 u
    rw [pow_one, pow_one] at hs
    have e1 : (p : Qp p) * (u - av γ 1 u) = ∑ a ∈ Finset.range p, (u - (γ ^ a) u) := by
      rw [Finset.sum_sub_distrib, ← hs]
      simp
      ring
    have h3 : ‖(p : Qp p) * (u - av γ 1 u)‖ ≤ ‖γ u - u‖ := by
      rw [e1]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a _ => ?_
      rw [norm_sub_rev]
      exact pow_diff γ u a
    rw [norm_mul, norm_natCast_p_algClosure, inv_mul_le_iff₀ hp0] at h3
    have e2 : y - av γ 1 u = (y - u) + (u - av γ 1 u) := by ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h1.trans (by gcongr)
    · refine h3.trans ?_
      calc (p : ℝ) * ‖γ u - u‖ ≤ p * (p ^ 2 * ‖γ y - y‖) := by gcongr
        _ = p ^ 3 * ‖γ y - y‖ := by ring

end AverageBounds
end
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace NormalizedTraceAlgClosure
open CyclotomicGenerator GaloisAveraging AverageBounds

def IsFixedByCyclotomicKernel (H : Subgroup (Γ p)) (y : Qp p) : Prop := ∀ g ∈ CyclotomicKernelSubgroup₃ H, g y = y

open Classical in
def rq (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) (y : Qp p) : Qp p :=
  if h : ∃ r, ∀ g ∈ Hmm H (m + r), g y = y then av γ h.choose y else 0

section
variable {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p}

theorem rq_eq (hγ : IsTowerGenerator H m γ) {r : ℕ} {y : Qp p} (hy : ∀ g ∈ Hmm H (m + r), g y = y) :
    rq H m γ y = av γ r y := by
  have h : ∃ r, ∀ g ∈ Hmm H (m + r), g y = y := ⟨r, hy⟩
  rw [rq, dif_pos h]
  have a := average_eq_average_of_le (hy _ (hγ.pow_mem r)) (le_max_left r h.choose)
  have b := average_eq_average_of_le (h.choose_spec _ (hγ.pow_mem _)) (le_max_right r h.choose)
  rw [← a, b]

theorem lvl (hH : IsOpen (H : Set (Γ p))) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) (m : ℕ) :
    ∃ r, ∀ g ∈ Hmm H (m + r), g y = y := by
  obtain ⟨m', h⟩ := tower hH y hy
  exact ⟨m', fun g hg => h g (Hmm_anti H (Nat.le_add_left _ _) hg)⟩

theorem lvl2 (hH : IsOpen (H : Set (Γ p))) {y z : Qp p} (hy : IsFixedByCyclotomicKernel H y) (hz : IsFixedByCyclotomicKernel H z) (m : ℕ) :
    ∃ r, (∀ g ∈ Hmm H (m + r), g y = y) ∧ ∀ g ∈ Hmm H (m + r), g z = z := by
  obtain ⟨a, ha⟩ := lvl hH hy m
  obtain ⟨b, hb⟩ := lvl hH hz m
  exact ⟨max a b, fun g hg => ha g (Hmm_anti H (by omega) hg),
    fun g hg => hb g (Hmm_anti H (by omega) hg)⟩

theorem rq_map_zero (hγ : IsTowerGenerator H m γ) : rq H m γ 0 = 0 := by
  rw [rq_eq hγ (r := 0) (by simp), map_zero]

theorem rq_map_add (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {y z : Qp p} (hy : IsFixedByCyclotomicKernel H y)
    (hz : IsFixedByCyclotomicKernel H z) : rq H m γ (y + z) = rq H m γ y + rq H m γ z := by
  obtain ⟨r, h1, h2⟩ := lvl2 hH hy hz m
  rw [rq_eq hγ h1, rq_eq hγ h2, rq_eq hγ (r := r) fun g hg => by rw [map_add, h1 g hg, h2 g hg], map_add]

theorem rq_map_sub (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {y z : Qp p} (hy : IsFixedByCyclotomicKernel H y)
    (hz : IsFixedByCyclotomicKernel H z) : rq H m γ (y - z) = rq H m γ y - rq H m γ z := by
  obtain ⟨r, h1, h2⟩ := lvl2 hH hy hz m
  rw [rq_eq hγ h1, rq_eq hγ h2, rq_eq hγ (r := r) fun g hg => by rw [map_sub, h1 g hg, h2 g hg], map_sub]

theorem conj_H {g : Γ p} (hg : g ∈ H) : ∀ k ∈ H, g⁻¹ * k * g ∈ H := fun k hk =>
  H.mul_mem (H.mul_mem (H.inv_mem hg) hk) hg

theorem rq_fixed_of_mem_Hmm (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) {g : Γ p}
    (hg : g ∈ Hmm H m) : g (rq H m γ y) = rq H m γ y := by
  obtain ⟨r, h⟩ := lvl hH hy m
  rw [rq_eq hγ h]
  exact galois_average_eq_of_mem_level hγ h hg (conj_H hg.1)

theorem rq_eq_self_of_fixed (hγ : IsTowerGenerator H m γ) {y : Qp p} (hy : ∀ g ∈ Hmm H m, g y = y) : rq H m γ y = y := by
  rw [rq_eq hγ (r := 0) hy]
  exact average_eq_self_of_fixed (hy _ hγ.mem_Hmm) 0

theorem isFixedByCyclotomicKernel_of_fixed_level {y : Qp p} (hy : ∀ g ∈ Hmm H m, g y = y) : IsFixedByCyclotomicKernel H y := fix_low hy

theorem Fq_rq_of_Fq (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) :
    IsFixedByCyclotomicKernel H (rq H m γ y) := fun g hg => rq_fixed_of_mem_Hmm hH hγ hy (cyclotomicKernelSubgroup_le_level H m hg)

theorem rq_idempotent (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) :
    rq H m γ (rq H m γ y) = rq H m γ y :=
  rq_eq_self_of_fixed hγ fun _ hg => rq_fixed_of_mem_Hmm hH hγ hy hg

theorem rq_mul_of_fixed (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {a y : Qp p}
    (ha : ∀ g ∈ Hmm H m, g a = a) (hy : IsFixedByCyclotomicKernel H y) : rq H m γ (a * y) = a * rq H m γ y := by
  obtain ⟨r, h⟩ := lvl hH hy m
  rw [rq_eq hγ h, rq_eq hγ (r := r) fun g hg => by
    rw [map_mul, ha g (Hmm_anti H (Nat.le_add_right _ _) hg), h g hg]]
  exact average_mul_of_fixed (ha _ hγ.mem_Hmm) r y

theorem norm_rq_le (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) :
    ‖rq H m γ y‖ ≤ p ^ 2 * ‖y‖ := by
  obtain ⟨r, h⟩ := lvl hH hy m
  rw [rq_eq hc.1 h]
  exact Ch.bd hc r y h

theorem norm_sub_rq_le (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) :
    ‖y - rq H m γ y‖ ≤ p ^ 3 * ‖γ y - y‖ := by
  obtain ⟨r, h⟩ := lvl hH hy m
  rw [rq_eq hc.1 h]
  exact norm_sub_average_le r m γ hc y h

theorem isFixedByCyclotomicKernel_apply {g : Γ p} (hg : g ∈ H) {y : Qp p} (hy : IsFixedByCyclotomicKernel H y) : IsFixedByCyclotomicKernel H (g y) := fun k hk => by
  refine fix_conj (K := CyclotomicKernelSubgroup₃ H) (fun k hk => ?_) hy k hk
  refine Subgroup.mem_iInf.2 fun j => Hmm_conj (conj_H hg) j k (cyclotomicKernelSubgroup_le_level H j hk)

theorem rq_equivariant (hH : IsOpen (H : Set (Γ p))) (hγ : IsTowerGenerator H m γ) {g : Γ p} (hg : g ∈ H) {y : Qp p}
    (hy : IsFixedByCyclotomicKernel H y) : rq H m γ (g y) = g (rq H m γ y) := by
  obtain ⟨r, h⟩ := lvl hH hy m
  rw [rq_eq hγ h, rq_eq hγ (r := r) (fix_conj (fun k hk => Hmm_conj (conj_H hg) _ k hk) h),
    galois_average_comm hγ.mem (conj_H hg) (fix_low h)]

theorem pow_mul_rq_eq_sum (hγ : IsTowerGenerator H m γ) {r : ℕ} {y : Qp p} (hy : ∀ g ∈ Hmm H (m + r), g y = y) :
    (p : Qp p) ^ r * rq H m γ y = ∑ i ∈ Finset.range (p ^ r), (γ ^ i) y := by
  rw [rq_eq hγ hy, pow_mul_average_eq_sum]

theorem exists_rq_eq_zero_and_apply_sub_eq (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {r : ℕ} {x : Qp p}
    (hx : ∀ g ∈ Hmm H (m + r), g x = x) (h0 : rq H m γ x = 0) :
    ∃ y, (∀ g ∈ Hmm H (m + r), g y = y) ∧ rq H m γ y = 0 ∧ γ y - y = x := by
  have hγ := hc.1
  have := fin_fixed (Hmm H (m + r)) (Hmm_open hH _)
  let L := IntermediateField.fixedField (Hmm H (m + r))
  let W : Submodule ℚ_[p] (Qp p) := L.toSubmodule ⊓ LinearMap.ker (av γ r)
  have hW : ∀ y, y ∈ W ↔ (∀ g ∈ Hmm H (m + r), g y = y) ∧ av γ r y = 0 := fun y => by
    refine Iff.and ?_ LinearMap.mem_ker
    exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩
  have : FiniteDimensional ℚ_[p] L.toSubmodule := inferInstanceAs (FiniteDimensional ℚ_[p] L)
  have : FiniteDimensional ℚ_[p] W := Submodule.finiteDimensional_of_le (inf_le_left : W ≤ L.toSubmodule)
  let f : Qp p →ₗ[ℚ_[p]] Qp p := γ.toLinearMap - LinearMap.id
  have hfx : ∀ y, f y = γ y - y := fun y => rfl
  have hf : ∀ y ∈ W, f y ∈ W := fun y hy => by
    obtain ⟨h1, h2⟩ := (hW y).1 hy
    refine (hW _).2 ⟨fun g hg => ?_, ?_⟩
    · rw [hfx, map_sub, h1 g hg, fix_conj (fun k hk => Hmm_conj (conj_H hγ.mem) _ k hk) h1 g hg]
    · rw [hfx, map_sub, average_apply_generator (h1 _ (hγ.pow_mem r)), sub_self]
  let F : W →ₗ[ℚ_[p]] W := f.restrict hf
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun y hy => by
    obtain ⟨h1, h2⟩ := (hW y).1 y.2
    have e : γ (y : Qp p) - y = 0 := congrArg Subtype.val hy
    have := norm_sub_average_le r m γ hc y h1
    rw [h2, e, norm_zero, mul_zero, sub_zero] at this
    exact Subtype.ext (norm_le_zero_iff.1 this)
  have hxW : x ∈ W := (hW x).2 ⟨hx, by rw [← rq_eq hγ hx, h0]⟩
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨x, hxW⟩
  obtain ⟨h1, h2⟩ := (hW y).1 y.2
  exact ⟨y, h1, by rw [rq_eq hγ h1, h2], congrArg Subtype.val hy⟩

end
end NormalizedTraceAlgClosure
end
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace TateSenNormalizedTraceCompletion
open CyclotomicGenerator GaloisAveraging AverageBounds NormalizedTraceAlgClosure

theorem cs (a b : Qp p) : ((a - b : Qp p) : ℂ_[p]) = (a : ℂ_[p]) - b :=
  UniformSpace.Completion.coe_sub a b
theorem ca (a b : Qp p) : ((a + b : Qp p) : ℂ_[p]) = (a : ℂ_[p]) + b :=
  UniformSpace.Completion.coe_add a b
theorem cm (a b : Qp p) : ((a * b : Qp p) : ℂ_[p]) = (a : ℂ_[p]) * b :=
  UniformSpace.Completion.coe_mul a b
theorem cz : ((0 : Qp p) : ℂ_[p]) = 0 := UniformSpace.Completion.coe_zero

theorem σ_cont (g : Γ p) : Continuous (σC g) :=
  (AddMonoidHomClass.isometry_of_norm (σC g) (norm_σC g)).continuous

theorem exists_fixed_algebraic_seq_tendsto (K : Subgroup (Γ p)) {x : ℂ_[p]} (hx : ∀ g ∈ K, σC g x = x) :
    ∃ b : ℕ → Qp p, (∀ n, ∀ g ∈ K, g (b n) = b n) ∧ Tendsto (fun n => (b n : ℂ_[p])) atTop (𝓝 x) := by
  have hp := one_lt_p (p := p)
  have hpp : (0 : ℝ) < (p : ℝ) ^ p := by positivity
  have h : ∀ n : ℕ, ∃ b : Qp p, (∀ g ∈ K, g b = b) ∧ ‖x - b‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨b, h1, h2⟩ := axC K x (1 / ((n : ℝ) + 1) / (p : ℝ) ^ p) (by positivity) fun g hg => by
      rw [hx g hg, sub_self, norm_zero]; positivity
    rw [mul_div_cancel₀ _ hpp.ne'] at h2
    exact ⟨b, h1, h2⟩
  choose b h1 h2 using h
  refine ⟨b, h1, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]
  exact h2 n

theorem lim_of_lip {f g : ℕ → ℂ_[p]} {C : ℝ} {a : ℂ_[p]} (hC : 0 ≤ C)
    (h : ∀ n k, ‖f n - f k‖ ≤ C * ‖g n - g k‖) (hg : Tendsto g atTop (𝓝 a)) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hg.cauchySeq (ε / (C + 1)) (by positivity)
  refine ⟨N, fun n hn k hk => ?_⟩
  have h1 := hN n hn k hk
  rw [dist_eq_norm] at h1 ⊢
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith [h n k, norm_nonneg (g n - g k)]

theorem fixed_of_tendsto_fixed {K : Subgroup (Γ p)} {c : ℕ → Qp p} {y : ℂ_[p]} (hc : ∀ n, ∀ g ∈ K, g (c n) = c n)
    (ht : Tendsto (fun n => (c n : ℂ_[p])) atTop (𝓝 y)) : ∀ g ∈ K, σC g y = y := fun g hg => by
  have h2 := ((σ_cont g).tendsto y).comp ht
  refine tendsto_nhds_unique h2 (ht.congr fun n => ?_)
  rw [Function.comp, σC_coe, hc n g hg]

open Classical in
def NormalisedTraceOnCompletion (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) (x : ℂ_[p]) : ℂ_[p] :=
  if h : ∃ L : ℂ_[p], ∀ b, IsFixedByCyclotomicKernel H b → ‖L - (rq H m γ b : Qp p)‖ ≤ p ^ 2 * ‖x - b‖ then h.choose else 0

section
variable {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p}

theorem Rc_key (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) :
    ∀ b, IsFixedByCyclotomicKernel H b → ‖NormalisedTraceOnCompletion H m γ x - (rq H m γ b : Qp p)‖ ≤ p ^ 2 * ‖x - b‖ := by
  have hγ := hc.1
  have : ∃ L : ℂ_[p], ∀ b, IsFixedByCyclotomicKernel H b → ‖L - (rq H m γ b : Qp p)‖ ≤ p ^ 2 * ‖x - b‖ := by
    obtain ⟨b, hb, ht⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
    have hsub : ∀ u v : Qp p, IsFixedByCyclotomicKernel H u → IsFixedByCyclotomicKernel H v →
        ‖((rq H m γ u : Qp p) : ℂ_[p]) - (rq H m γ v : Qp p)‖ ≤ p ^ 2 * ‖(u : ℂ_[p]) - v‖ := fun u v hu hv => by
      rw [← cs, ← cs, PadicComplex.norm_extends, PadicComplex.norm_extends, ← rq_map_sub hH hγ hu hv]
      exact norm_rq_le hH hc fun g hg => by rw [map_sub, hu g hg, hv g hg]
    obtain ⟨L, hL⟩ := lim_of_lip (f := fun n => ((rq H m γ (b n) : Qp p) : ℂ_[p])) (by positivity)
      (fun n k => hsub _ _ (hb n) (hb k)) ht
    refine ⟨L, fun c hc' => ?_⟩
    exact le_of_tendsto_of_tendsto' (hL.sub_const _).norm
      (((ht.sub_const (c : ℂ_[p])).norm).const_mul _) fun n => hsub _ _ (hb n) hc'
  rw [NormalisedTraceOnCompletion, dif_pos this]
  exact this.choose_spec

theorem Rc_lim (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) {b : ℕ → Qp p} (hb : ∀ n, IsFixedByCyclotomicKernel H (b n))
    (ht : Tendsto (fun n => (b n : ℂ_[p])) atTop (𝓝 x)) :
    Tendsto (fun n => ((rq H m γ (b n) : Qp p) : ℂ_[p])) atTop (𝓝 (NormalisedTraceOnCompletion H m γ x)) := by
  have h0 : Tendsto (fun n => (p : ℝ) ^ 2 * ‖x - b n‖) atTop (𝓝 0) := by
    have := ((ht.const_sub x).norm).const_mul ((p : ℝ) ^ 2)
    simpa using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0)
  rw [norm_sub_rev]
  exact Rc_key hH hc hx _ (hb n)

theorem Rc_add (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x y : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) (hy : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g y = y) :
    NormalisedTraceOnCompletion H m γ (x + y) = NormalisedTraceOnCompletion H m γ x + NormalisedTraceOnCompletion H m γ y := by
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
  obtain ⟨c, hc', tc⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hy
  have hbc : ∀ n, IsFixedByCyclotomicKernel H (b n + c n) := fun n g hg => by rw [map_add, hb n g hg, hc' n g hg]
  have h1 := Rc_lim hH hc (x := x + y) (fun g hg => by rw [map_add, hx g hg, hy g hg]) hbc
    (by simpa only [ca] using tb.add tc)
  refine tendsto_nhds_unique h1 (((Rc_lim hH hc hx hb tb).add (Rc_lim hH hc hy hc' tc)).congr fun n => ?_)
  rw [rq_map_add hH hc.1 (hb n) (hc' n), ca]

theorem Rc_fix (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) : ∀ g ∈ Hmm H m, σC g (NormalisedTraceOnCompletion H m γ x) = NormalisedTraceOnCompletion H m γ x := by
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
  exact fixed_of_tendsto_fixed (fun n g hg => rq_fixed_of_mem_Hmm hH hc.1 (hb n) hg) (Rc_lim hH hc hx hb tb)

theorem Rc_id (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ Hmm H m, σC g x = x) : NormalisedTraceOnCompletion H m γ x = x := by
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (Hmm H m) hx
  have h1 := Rc_lim hH hc (fun g hg => hx g (cyclotomicKernelSubgroup_le_level H m hg)) (fun n => isFixedByCyclotomicKernel_of_fixed_level (hb n)) tb
  refine tendsto_nhds_unique h1 (tb.congr fun n => ?_)
  rw [rq_eq_self_of_fixed hc.1 (hb n)]

theorem Rc_mul (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {a x : ℂ_[p]}
    (ha : ∀ g ∈ Hmm H m, σC g a = a) (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) :
    NormalisedTraceOnCompletion H m γ (a * x) = a * NormalisedTraceOnCompletion H m γ x := by
  obtain ⟨e, he, te⟩ := exists_fixed_algebraic_seq_tendsto (Hmm H m) ha
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
  have hbc : ∀ n, IsFixedByCyclotomicKernel H (e n * b n) := fun n g hg => by
    rw [map_mul, he n g (cyclotomicKernelSubgroup_le_level H m hg), hb n g hg]
  have h1 := Rc_lim hH hc (x := a * x)
    (fun g hg => by rw [map_mul, ha g (cyclotomicKernelSubgroup_le_level H m hg), hx g hg]) hbc
    (by simpa only [cm] using te.mul tb)
  refine tendsto_nhds_unique h1 ((te.mul (Rc_lim hH hc hx hb tb)).congr fun n => ?_)
  rw [rq_mul_of_fixed hH hc.1 (he n) (hb n), cm]

theorem Rc_bd (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) : ‖NormalisedTraceOnCompletion H m γ x‖ ≤ p ^ 2 * ‖x‖ := by
  have := Rc_key hH hc hx 0 (fun g _ => map_zero g)
  rwa [rq_map_zero hc.1, cz, sub_zero, sub_zero] at this

theorem Rc_inj (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) : ‖x - NormalisedTraceOnCompletion H m γ x‖ ≤ p ^ 3 * ‖σC γ x - x‖ := by
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
  refine le_of_tendsto_of_tendsto' (tb.sub (Rc_lim hH hc hx hb tb)).norm
    (((((σ_cont γ).tendsto x).comp tb).sub tb).norm.const_mul _) fun n => ?_
  rw [Function.comp, σC_coe, ← cs, ← cs, PadicComplex.norm_extends, PadicComplex.norm_extends]
  exact norm_sub_rq_le hH hc (hb n)

theorem Rc_eqv (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {g : Γ p} (hg : g ∈ H) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) : NormalisedTraceOnCompletion H m γ (σC g x) = σC g (NormalisedTraceOnCompletion H m γ x) := by
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
  have h0 : Tendsto (fun n => ((g (b n) : Qp p) : ℂ_[p])) atTop (𝓝 (σC g x)) :=
    (((σ_cont g).tendsto x).comp tb).congr fun n => by rw [Function.comp, σC_coe]
  have hb' : ∀ n, IsFixedByCyclotomicKernel H (g (b n)) := fun n => isFixedByCyclotomicKernel_apply hg (hb n)
  have h1 := Rc_lim hH hc (fixed_of_tendsto_fixed hb' h0) hb' h0
  refine tendsto_nhds_unique h1 ((((σ_cont g).tendsto _).comp (Rc_lim hH hc hx hb tb)).congr fun n => ?_)
  rw [Function.comp, σC_coe, rq_equivariant hH hc.1 hg (hb n)]

theorem Rc_avg (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {r : ℕ} {x : ℂ_[p]}
    (hx : ∀ g ∈ Hmm H (m + r), σC g x = x) :
    (p : ℂ_[p]) ^ r * NormalisedTraceOnCompletion H m γ x = ∑ i ∈ Finset.range (p ^ r), σC (γ ^ i) x := by
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (Hmm H (m + r)) hx
  have h1 := Rc_lim hH hc (fun g hg => hx g (cyclotomicKernelSubgroup_le_level H _ hg)) (fun n => isFixedByCyclotomicKernel_of_fixed_level (hb n)) tb
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range (p ^ r), σC (γ ^ i) (b n : ℂ_[p])) atTop
      (𝓝 (∑ i ∈ Finset.range (p ^ r), σC (γ ^ i) x)) :=
    tendsto_finsetSum _ fun i _ => ((σ_cont (γ ^ i)).tendsto x).comp tb
  refine tendsto_nhds_unique (h1.const_mul _) (h2.congr fun n => ?_)
  have := congrArg (algebraMap (Qp p) ℂ_[p]) (pow_mul_rq_eq_sum hc.1 (hb n))
  simp only [map_mul, map_pow, map_natCast, map_sum, ← PadicComplex.coe_eq] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => σC_coe _ _

theorem Rc_surj (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) {x : ℂ_[p]}
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g x = x) (h0 : NormalisedTraceOnCompletion H m γ x = 0) :
    ∃ y, (∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g y = y) ∧ NormalisedTraceOnCompletion H m γ y = 0 ∧ σC γ y - y = x := by
  have hγ := hc.1
  obtain ⟨b, hb, tb⟩ := exists_fixed_algebraic_seq_tendsto (CyclotomicKernelSubgroup₃ H) hx
  have t1 := Rc_lim hH hc hx hb tb
  rw [h0] at t1
  have fc : ∀ n, IsFixedByCyclotomicKernel H (b n - rq H m γ (b n)) := fun n g hg => by
    rw [map_sub, hb n g hg, Fq_rq_of_Fq hH hγ (hb n) g hg]
  have tc : Tendsto (fun n => ((b n - rq H m γ (b n) : Qp p) : ℂ_[p])) atTop (𝓝 x) := by
    simpa only [cs, sub_zero] using tb.sub t1
  have hz : ∀ n, rq H m γ (b n - rq H m γ (b n)) = 0 := fun n => by
    rw [rq_map_sub hH hγ (hb n) (Fq_rq_of_Fq hH hγ (hb n)), rq_idempotent hH hγ (hb n), sub_self]
  have hy : ∀ n, ∃ y : Qp p, IsFixedByCyclotomicKernel H y ∧ rq H m γ y = 0 ∧ γ y - y = b n - rq H m γ (b n) := fun n => by
    obtain ⟨r, hr⟩ := lvl hH (fc n) m
    obtain ⟨y, h1, h2, h3⟩ := exists_rq_eq_zero_and_apply_sub_eq hH hc hr (hz n)
    exact ⟨y, isFixedByCyclotomicKernel_of_fixed_level h1, h2, h3⟩
  choose y y1 y2 y3 using hy
  have hl : ∀ n k, ‖(y n : ℂ_[p]) - y k‖ ≤ p ^ 3 *
      ‖((b n - rq H m γ (b n) : Qp p) : ℂ_[p]) - (b k - rq H m γ (b k) : Qp p)‖ := fun n k => by
    have hd : IsFixedByCyclotomicKernel H (y n - y k) := fun g hg => by rw [map_sub, y1 n g hg, y1 k g hg]
    have := norm_sub_rq_le hH hc hd
    rw [rq_map_sub hH hγ (y1 n) (y1 k), y2, y2, sub_zero, sub_zero, map_sub,
      show γ (y n) - γ (y k) - (y n - y k) = (γ (y n) - y n) - (γ (y k) - y k) by ring, y3, y3] at this
    rw [← cs, ← cs, PadicComplex.norm_extends, PadicComplex.norm_extends]
    exact this
  obtain ⟨L, tL⟩ := lim_of_lip (by positivity) hl tc
  have hL := fixed_of_tendsto_fixed y1 tL
  refine ⟨L, hL, ?_, ?_⟩
  · have := Rc_lim hH hc hL y1 tL
    simp only [y2, cz] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · refine tendsto_nhds_unique ((((σ_cont γ).tendsto L).comp tL).sub tL) (tc.congr fun n => ?_)
    rw [Function.comp, σC_coe, ← cs, y3]

theorem isTateSenNormalisedTrace_of_isOpen (hH : IsOpen (H : Set (Γ p))) (hc : Ch H m γ) :
    IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ ((p : ℝ) ^ 3) (NormalisedTraceOnCompletion H m γ) where
  op := hH
  two := hc.1.two
  mem := hc.1.mem_Hmm
  gen := hc.1.nrm
  add _ _ hx hy := Rc_add hH hc hx hy
  fix _ hx := Rc_fix hH hc hx
  id _ hx := Rc_id hH hc hx
  lin _ _ ha hx := Rc_mul hH hc ha hx
  bd x hx := (Rc_bd hH hc hx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_lt_p.le (by omega)) (norm_nonneg _))
  inj _ hx := Rc_inj hH hc hx
  surj _ hx h0 := Rc_surj hH hc hx h0
  eqv _ hg _ hx := Rc_eqv hH hc hg hx
  avg _ _ hx := Rc_avg hH hc hx
  dens x hx ε hε := by
    have hp := one_lt_p (p := p)
    have hpp : (0 : ℝ) < (p : ℝ) ^ p := by positivity
    obtain ⟨b, h1, h2⟩ := axC (CyclotomicKernelSubgroup₃ H) x (ε / (p : ℝ) ^ p) (by positivity) fun g hg => by
      rw [hx g hg, sub_self, norm_zero]; positivity
    rw [mul_div_cancel₀ _ hpp.ne'] at h2
    obtain ⟨r, hr⟩ := lvl hH h1 m
    exact ⟨r, b, fun g hg => by rw [σC_coe, hr g hg], h2⟩
end
end TateSenNormalizedTraceCompletion
end
end PhiModuleTheory.T
end
section

open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
open CyclotomicGenerator AverageBounds TateSenNormalizedTraceCompletion

namespace NormalCoreOpen
variable {p : ℕ} [Fact p.Prime]

theorem core_open {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    IsOpen (H.normalCore : Set (Γ p)) := by
  have := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed H (H.isClosed_of_isOpen hH))

end NormalCoreOpen

theorem ts2 (p : ℕ) [Fact p.Prime] : AlmostEtaleDescent p → NormalisedTracesExist p := fun h => by
  have hp := one_lt_p (p := p)
  refine ⟨(p : ℝ) ^ 3, one_le_pow₀ hp.le, fun H hH => ?_⟩
  have hUo := NormalCoreOpen.core_open hH
  have hUn : H.normalCore.Normal := inferInstance
  have hUH : H.normalCore ≤ H := H.normalCore_le
  obtain ⟨S, α, hS0, hS1, hα1, hα3, hα2⟩ := h ⊤ H.normalCore isOpen_univ hUo hUn
  obtain ⟨mα, hmα⟩ := tower hUo α fun g hg => hα3 g (Hinf_le_Hinf_of_le le_top hg)
    (Hmm_le _ 0 (cyclotomicKernelSubgroup_le_level _ 0 hg))
  obtain ⟨m₁, γ₀, hg⟩ := exists_gen hUo
  refine ⟨max m₁ mα, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_left hm)
  have hγ := hg.pow k
  have hα : ∀ g ∈ Hmm H.normalCore (m₁ + k), g α = α := fun g hg' =>
    hmα g (Hmm_anti _ (le_of_max_le_right hm) hg')
  refine ⟨γ₀ ^ p ^ k, NormalisedTraceOnCompletion H (m₁ + k) (γ₀ ^ p ^ k), isTateSenNormalisedTrace_of_isOpen hH ⟨hγ.mono hUH, fun j r y hy => ?_⟩⟩
  exact bound hUn hS0 hS1 hα1 hα2 (hγ.pow j)
    (fun g hg' => hα g (Hmm_anti _ (Nat.le_add_right _ _) hg')) r
    fun g hg' => hy g (Hmm_mono hUH _ hg')

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure IsAdicThickening (B : Type) [CommRing B] [TopologicalSpace B] {Λ : Type} [NormedCommRing Λ]
    [NormedAlgebra ℂ_[p] Λ] (σ : Γ p → Λ →+* Λ) (τ : Γ p → B →+* B) (θ : B →+* Λ) (t : B)
    (j : Qp p →+* B) (ℓ : Λ → B) : Prop where
  ring : IsTopologicalRing B
  mul : ∀ g h x, τ (g * h) x = τ g (τ h x)
  one : ∀ x, τ 1 x = x
  cont : ∀ x, Continuous fun g => τ g x
  surj : Function.Surjective θ
  ker : ∀ y, θ y = 0 ↔ t ∣ y
  nzd : ∀ y, t * y = 0 → y = 0
  cpl : IsAdicComplete (Ideal.span {t}) B
  θτ : ∀ g y, θ (τ g y) = σ g (θ y)
  τj : ∀ g a, τ g (j a) = j (g a)
  θj : ∀ a, θ (j a) = algebraMap ℂ_[p] Λ (a : ℂ_[p])
  τt : ∀ g, τ g t = j (epsL g) * t
  div : ∀ (κ : ℕ) (f : Γ p → B) (S : Set (Γ p)), ContinuousOn (fun g => t ^ κ * f g) S →
    ContinuousOn (fun g => θ (f g)) S
  sec : ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∀ x, Fxd σ U x →
    θ (ℓ x) = x ∧ ∀ g ∈ U, τ g (ℓ x) = ℓ x
  uq : ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∀ y, (∀ g ∈ U, τ g y = y) → θ y = 0 → y = 0
  lc : ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∀ (f : Γ p → Λ) (S : Set (Γ p)),
    (∀ g ∈ S, Fxd σ U (f g)) → ContinuousOn f S → ContinuousOn (fun g => ℓ (f g)) S
def HasAdicExpansion {B Λ : Type} [CommRing B] [CommRing Λ] (t : B) (ℓ : Λ → B) (y : B) (f : Λ⟦X⟧) : Prop :=
  ∀ κ : ℕ, t ^ κ ∣ y - ∑ k ∈ Finset.range κ, ℓ (coeff k f) * t ^ k

section
variable {R : Type} [CommRing R] {n : ℕ}
def Phi (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (v : Fin n → R⟦X⟧) : Fin n → R⟦X⟧ :=
  W *ᵥ fun l => rescale (u : R) (v l)
def opQ (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (a : ℤ) : ℕ → (Fin n → R⟦X⟧) → Fin n → R⟦X⟧
  | 0, v => v
  | N + 1, v => Phi W u (opQ W u a N v) - ((u ^ (-(a + N)) : Rˣ) : R) • opQ W u a N v
def eqn (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (a : ℤ) (k : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k) → R
  | .inl z => coeff 0 (opQ W u a k (Pi.single z.1 1) z.2)
  | .inr z => coeff z.2.2.1 (opQ W u (a - k) (2 * k) (Pi.single z.1 (X ^ (z.2.2.2 : ℕ))) z.2.1)
end

structure IsPowerSeriesCocycle {R : Type} [NormedCommRing R] {n : ℕ} (U : Subgroup (Γ p)) (γ : Γ p) (u : Γ p → Rˣ)
    (W : Γ p → Matrix (Fin n) (Fin n) R⟦X⟧) : Prop where
  op : IsOpen (U : Set (Γ p))
  mem : γ ∈ U
  ne : chi γ ≠ 1
  two : ‖chi γ - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)
  gen : ∀ g ∈ U, ‖chi g - 1‖ ≤ ‖chi γ - 1‖
  mul : ∀ g ∈ U, ∀ h ∈ U, W (g * h) = W g * (W h).map (rescale (u g : R))
  inf : ∀ h ∈ CyclotomicKernelSubgroup₃ U, W h = 1
  cont : ∀ k i j, ContinuousOn (fun g => coeff k (W g i j)) U
  sm : ∀ g ∈ U, EntriesNormLe₃ ((p : ℝ) ^ (-2 : ℤ)) ((W g).map constantCoeff - 1)
def IsEigenbasis {n : ℕ} (U : Subgroup (Γ p)) (W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧)
    (N : GL (Fin n) (Qp p)⟦X⟧) (w : Fin n → ℤ) : Prop := ∀ g ∈ U,
  W g * N.val.map (rescale (epsL g : Qp p)) * diagonal (fun l => C ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = N.val
def CoF {n : ℕ} (Z : Subgroup (Γ p)) (Y : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) : Prop :=
  ∀ z ∈ Z, ∀ k i j, z (coeff k (Y i j)) = coeff k (Y i j)
def chU (Λ : Type) [CommRing Λ] [Algebra ℂ_[p] Λ] (g : Γ p) : Λˣ :=
  Units.map ((algebraMap ℂ_[p] Λ).comp (algebraMap (Qp p) ℂ_[p])).toMonoidHom (epsL g)

variable (p)
def DecompletionOverAdicThickening : Prop := ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧
  ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ] [IsUltrametricDist Λ]
  (B : Type) [CommRing B] [TopologicalSpace B] (σ : Γ p → Λ →+* Λ) (τ : Γ p → B →+* B) θ t j ℓ H m γ R
  (n : ℕ) (U : Γ p → Matrix (Fin n) (Fin n) B), IsIsometricSemilinearAction σ → IsAdicThickening B σ τ θ t j ℓ → IsTateSenNormalisedTrace σ H m γ C R →
  (p : ℝ) ^ (-m : ℤ) ≤ c → IsContinuousMatrixOneCocycle τ H U → (∀ g ∈ H, EntriesNormLe₃ c ((U g).map θ - 1)) →
  ∃ (M : GL (Fin n) B) (V : Γ p → Matrix (Fin n) (Fin n) B) (W : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧),
    IsPowerSeriesCocycle (Hmm H m) γ (chU Λ) W ∧ ∀ g ∈ Hmm H m, U g * M.val.map (τ g) = M.val * V g ∧
      (∀ i k, HasAdicExpansion t ℓ (V g i k) (W g i k)) ∧ ∀ κ i k, Fxd σ (Hmm H m) (coeff κ (W g i k))
def EigenbasisOfEquations : Prop := ∀ (n : ℕ) (U : Subgroup (Γ p)) γ (W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (a : ℤ)
  (k : ℕ) (Z : Subgroup (Γ p)), IsPowerSeriesCocycle U γ epsL W → IsOpen (Z : Set (Γ p)) → (∀ g ∈ U, CoF Z (W g)) →
  (∀ z, eqn (W γ) (epsL γ) a k z = 0) →
  ∃ (N : GL (Fin n) (Qp p)⟦X⟧) (w : Fin n → ℤ) (Z' : Subgroup (Γ p)), (∀ l, a ≤ w l ∧ w l < a + k) ∧
    IsEigenbasis U W N w ∧ IsOpen (Z' : Set (Γ p)) ∧ CoF Z' N.val
def EquationsOfOpenEigenbasis : Prop := ∀ (n : ℕ) (U U' : Subgroup (Γ p)) γ (W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (a : ℤ)
  (k : ℕ) N w, IsPowerSeriesCocycle U γ epsL W → IsOpen (U' : Set (Γ p)) → U' ≤ U → (∀ l, a ≤ w l ∧ w l < a + k) →
  IsEigenbasis U' W N w → ∀ z, eqn (W γ) (epsL γ) a k z = 0
def IsEv (e : (Qp p)⟦X⟧ →+* BdRPlus p) : Prop :=
  (∀ f, HasAdicExpansion (W.tD p) (G.fD p) (e f) f) ∧ (∀ y f, HasAdicExpansion (W.tD p) (G.fD p) y f → y = e f) ∧
  Function.Injective e ∧
  ∀ (g : Γ p) f, σDp g (e f) = e (rescale (epsL g : Qp p) (PowerSeries.map (g : Qp p →+* Qp p) f))
def EvP : Prop := ∃ e, IsEv p e
def BdREigenbasisInDecompletion : Prop := ∀ (n : ℕ) (U U' Z : Subgroup (Γ p)) γ (W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) e
  (B : GL (Fin n) (BdRPlus p)) (w : Fin n → ℤ), IsEv p e → IsPowerSeriesCocycle U γ epsL W → IsOpen (U' : Set (Γ p)) → U' ≤ U →
  IsOpen (Z : Set (Γ p)) → (∀ g ∈ U, CoF Z (W g)) →
  (∀ g ∈ U', (W g).map e * B.val.map (σDp g) *
    diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = B.val) →
  ∃ (N : GL (Fin n) (Qp p)⟦X⟧) (U'' : Subgroup (Γ p)), IsOpen (U'' : Set (Γ p)) ∧ U'' ≤ U' ∧ IsEigenbasis U'' W N w
def EigenbasisCriterionAtPoint : Prop := ∀ (n : ℕ) (U U' Z : Subgroup (Γ p)) γ (W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) e
  (ρ : LRep p n) (δ : Γ p) (M : GL (Fin n) (BdRPlus p)) (a : ℤ) (k : ℕ), IsEv p e → IsPowerSeriesCocycle U γ epsL W →
  IsOpen (U' : Set (Γ p)) → U' ≤ U → IsOpen (Z : Set (Γ p)) → (∀ g ∈ U, CoF Z (W g)) →
  (∀ g ∈ U', (ρ g).val.map (fun x => G.fD p (δ⁻¹ x)) * M.val.map (σDp g) = M.val * (W g).map e) →
  ((∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs ρ δ w) ↔ ∀ z, eqn (W γ) (epsL γ) a k z = 0)
def FamilyRingsAndPointsExist : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A →
  ∃ (Λ : Type) (_ : NormedCommRing Λ) (_ : NormedAlgebra ℂ_[p] Λ) (_ : CompleteSpace Λ)
    (_ : IsUltrametricDist Λ) (_ : TopologicalSpace (BdRPlusWithCoefficients p A)) (σ : Γ p → Λ →+* Λ) (I : Type)
    (c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]) (θ : BdRPlusWithCoefficients p A →+* Λ) (ℓ : Λ → BdRPlusWithCoefficients p A),
    IsIsometricSemilinearAction σ ∧ IsFixedOrthonormalBasis σ I c ∧ IsAdicThickening (BdRPlusWithCoefficients p A) σ (gD A) θ (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) ℓ ∧
    (∀ g a, gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a)) ∧
    (∀ a, ‖θ (coeffAinfToBdRPlus p A (aR p A a))‖ ≤ 1) ∧
    (∀ y, Fxd σ ⊤ y → ∃ (k : ℕ) (a : A), (p : Λ) ^ k * y = θ (coeffAinfToBdRPlus p A (aR p A a))) ∧
    (∀ (f : Γ p → A) (S : Set (Γ p)), (∀ g ∈ S, ∀ k : ℕ, ∀ᶠ h in 𝓝[S] g, (p : A) ^ k ∣ f h - f g) →
      ContinuousOn (fun g => coeffAinfToBdRPlus p A (aR p A (f g))) S) ∧
    ∀ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p), FiniteDimensional ℚ_[p] E →
      ∃ (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Λ →+* ℂ_[p]), (∀ y, thD p (ev y) = eL (θ y)) ∧
        (∀ b, ev (jD p A b) = b) ∧ (∀ a, ev (coeffAinfToBdRPlus p A (aR p A a)) = G.fD p (δ⁻¹ (x a))) ∧
        (∀ y, ‖eL y‖ ≤ ‖y‖) ∧ (∀ z : ℂ_[p], eL (algebraMap _ _ z) = z) ∧
        ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y, ev (gD A g y) = σDp g (ev y)

end
end PhiModuleTheory.T
end
section

open scoped Matrix
open Matrix PowerSeries

namespace PhiModuleTheory.T
noncomputable section

section
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ}

namespace PowerSeriesVectorOperators

theorem map_rescale (f : R →+* R') (a : R) (φ : R⟦X⟧) :
    PowerSeries.map f (rescale a φ) = rescale (f a) (PowerSeries.map f φ) := by
  ext m; simp [coeff_rescale]

def vmap (f : R →+* R') (v : Fin n → R⟦X⟧) : Fin n → R'⟦X⟧ := fun i => PowerSeries.map f (v i)

theorem powerSeriesVectorMap_sub (f : R →+* R') (v v' : Fin n → R⟦X⟧) : vmap f (v - v') = vmap f v - vmap f v' := by
  funext i; simp [vmap]

theorem powerSeriesVectorMap_smul (f : R →+* R') (c : R) (v : Fin n → R⟦X⟧) : vmap f (c • v) = f c • vmap f v := by
  funext i; ext m; simp [vmap]

theorem powerSeriesVectorMap_single (f : R →+* R') (j : Fin n) (c : R⟦X⟧) :
    vmap f (Pi.single j c) = Pi.single j (PowerSeries.map f c) := by
  funext i; by_cases h : i = j
  · subst h; simp [vmap]
  · simp [vmap, Pi.single_eq_of_ne h]

theorem Phi_map (f : R →+* R') (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (v : Fin n → R⟦X⟧) :
    vmap f (Phi W u v) = Phi (W.map (PowerSeries.map f)) (Units.map (f : R →* R') u) (vmap f v) := by
  funext i
  simp only [vmap, Phi, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_rescale,
    Units.coe_map]
  rfl

theorem unit_map (f : R →+* R') (u : Rˣ) (z : ℤ) :
    f ((u ^ z : Rˣ) : R) = ((Units.map (f : R →* R') u ^ z : R'ˣ) : R') := by
  rw [← map_zpow]; rfl

theorem powerSeriesVectorMap_seriesShiftProduct (f : R →+* R') (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (a : ℤ) (N : ℕ)
    (v : Fin n → R⟦X⟧) :
    vmap f (opQ W u a N v) = opQ (W.map (PowerSeries.map f)) (Units.map (f : R →* R') u) a N (vmap f v) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [opQ, opQ, powerSeriesVectorMap_sub, Phi_map, powerSeriesVectorMap_smul, ih, unit_map]

end PowerSeriesVectorOperators

open PowerSeriesVectorOperators in
theorem eqn_map (f : R →+* R') (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (a : ℤ) (k : ℕ)
    (z : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k)) :
    f (eqn W u a k z) = eqn (W.map (PowerSeries.map f)) (Units.map (f : R →* R') u) a k z := by
  rcases z with z | z
  · have h := congrFun (powerSeriesVectorMap_seriesShiftProduct f W u a k (Pi.single z.1 1)) z.2
    rw [powerSeriesVectorMap_single] at h
    simp only [eqn]
    rw [← map_one (PowerSeries.map f), ← h]
    simp [vmap]
  · have h := congrFun (powerSeriesVectorMap_seriesShiftProduct f W u (a - k) (2 * k) (Pi.single z.1 (X ^ (z.2.2.2 : ℕ)))) z.2.1
    rw [powerSeriesVectorMap_single] at h
    simp only [eqn]
    have e : PowerSeries.map f ((X : R⟦X⟧) ^ (z.2.2.2 : ℕ)) = X ^ (z.2.2.2 : ℕ) := by simp
    rw [← e, ← h]
    simp [vmap]

namespace PowerSeriesVectorOperators

def coeffVector (m : ℕ) (v : Fin n → R⟦X⟧) : Fin n → R := fun i => coeff m (v i)

def Lvl (κ : ℕ) (v : Fin n → R⟦X⟧) : Prop := ∀ m < κ, coeffVector m v = 0

def coeffMatrix₂ (m : ℕ) (W : Matrix (Fin n) (Fin n) R⟦X⟧) : Matrix (Fin n) (Fin n) R := W.map (coeff m)

theorem coeffVector_add (m : ℕ) (v v' : Fin n → R⟦X⟧) : coeffVector m (v + v') = coeffVector m v + coeffVector m v' := by
  funext i; simp [coeffVector]
theorem cvec_map_sub (m : ℕ) (v v' : Fin n → R⟦X⟧) : coeffVector m (v - v') = coeffVector m v - coeffVector m v' := by
  funext i; simp [coeffVector]
theorem coeffVector_smul (m : ℕ) (c : R) (v : Fin n → R⟦X⟧) : coeffVector m (c • v) = c • coeffVector m v := by
  funext i; simp [coeffVector]

theorem cvec_Phi_eq_sum_antidiagonal (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (m : ℕ) (v : Fin n → R⟦X⟧) :
    coeffVector m (Phi W u v) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, ((u : R) ^ x.2) • (coeffMatrix₂ x.1 W *ᵥ coeffVector x.2 v) := by
  funext i
  simp only [coeffVector, Phi, mulVec, dotProduct, map_sum, coeff_mul, coeffMatrix₂, Matrix.map_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff_rescale, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Phi_add (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (v v' : Fin n → R⟦X⟧) :
    Phi W u (v + v') = Phi W u v + Phi W u v' := by
  simp only [Phi, Pi.add_apply, map_add]
  exact mulVec_add _ _ _

theorem Phi_smul (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (c : R) (v : Fin n → R⟦X⟧) :
    Phi W u (c • v) = c • Phi W u v := by
  funext i
  simp only [Phi, mulVec, dotProduct, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext m
  simp [coeff_mul, coeff_rescale, Finset.mul_sum, mul_left_comm]

theorem Phi_zero (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) : Phi W u 0 = 0 := by
  simpa using Phi_smul W u 0 0

theorem Phi_sub (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (v v' : Fin n → R⟦X⟧) :
    Phi W u (v - v') = Phi W u v - Phi W u v' := by
  have h := Phi_add W u (v - v') v'
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem Lvl_add {κ : ℕ} {v v' : Fin n → R⟦X⟧} (h : Lvl κ v) (h' : Lvl κ v') : Lvl κ (v + v') :=
  fun m hm => by rw [coeffVector_add, h m hm, h' m hm, add_zero]
theorem Lvl_sub {κ : ℕ} {v v' : Fin n → R⟦X⟧} (h : Lvl κ v) (h' : Lvl κ v') : Lvl κ (v - v') :=
  fun m hm => by rw [cvec_map_sub, h m hm, h' m hm, sub_zero]
theorem Lvl_smul {κ : ℕ} {v : Fin n → R⟦X⟧} (c : R) (h : Lvl κ v) : Lvl κ (c • v) :=
  fun m hm => by rw [coeffVector_smul, h m hm, smul_zero]
theorem Lvl_zero (κ : ℕ) : Lvl κ (0 : Fin n → R⟦X⟧) := fun m _ => by funext i; simp [coeffVector]

theorem Phi_Lvl (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) {κ : ℕ} {v : Fin n → R⟦X⟧}
    (h : Lvl κ v) : Lvl κ (Phi W u v) := fun m hm => by
  rw [cvec_Phi_eq_sum_antidiagonal]
  refine Finset.sum_eq_zero fun x hx => ?_
  have : x.2 < κ := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    omega
  rw [h _ this, mulVec_zero, smul_zero]

theorem Phi_lead (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) {κ : ℕ} {v : Fin n → R⟦X⟧}
    (h : Lvl κ v) : coeffVector κ (Phi W u v) = ((u : R) ^ κ) • (coeffMatrix₂ 0 W *ᵥ coeffVector κ v) := by
  rw [cvec_Phi_eq_sum_antidiagonal, Finset.sum_eq_single (0, κ)]
  · rintro x hx hne
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have : x.2 < κ := by
      by_contra hc
      exact hne (Prod.ext (by simp; omega) (by simp; omega))
    rw [h _ this, mulVec_zero, smul_zero]
  · intro hc
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) hc

theorem Phi_const (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (v : Fin n → R⟦X⟧) :
    coeffVector 0 (Phi W u v) = coeffMatrix₂ 0 W *ᵥ coeffVector 0 v := by
  have h : Lvl 0 v := fun m hm => absurd hm (Nat.not_lt_zero m)
  simpa using Phi_lead W u h

def mulXPowVector (j : ℕ) (v : Fin n → R⟦X⟧) : Fin n → R⟦X⟧ := fun i => X ^ j * v i

theorem Phi_xmul_eq_smul (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (j : ℕ) (v : Fin n → R⟦X⟧) :
    Phi W u (mulXPowVector j v) = ((u : R) ^ j) • mulXPowVector j (Phi W u v) := by
  funext i
  simp only [Phi, mulXPowVector, mulVec, dotProduct, Pi.smul_apply, map_mul, map_pow, rescale_X,
    Finset.mul_sum, Finset.smul_sum, PowerSeries.smul_eq_C_mul, mul_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem lvl_xmul_self (j : ℕ) (v : Fin n → R⟦X⟧) : Lvl j (mulXPowVector j v) := fun m hm => by
  funext i
  simp [coeffVector, mulXPowVector, coeff_X_pow_mul', Nat.not_le.2 hm]

section
variable (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ)

theorem seriesShiftProduct_add (a : ℤ) (N : ℕ) (v v' : Fin n → R⟦X⟧) :
    opQ W u a N (v + v') = opQ W u a N v + opQ W u a N v' := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [opQ, ih, Phi_add, smul_add]
    abel

theorem seriesShiftProduct_smul (a : ℤ) (N : ℕ) (c : R) (v : Fin n → R⟦X⟧) :
    opQ W u a N (c • v) = c • opQ W u a N v := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [opQ, ih, Phi_smul, smul_sub]
    rw [smul_comm]

theorem seriesShiftProduct_zero (a : ℤ) (N : ℕ) : opQ W u a N (0 : Fin n → R⟦X⟧) = 0 := by
  simpa using seriesShiftProduct_smul W u a N 0 0

theorem seriesShiftProduct_sub (a : ℤ) (N : ℕ) (v v' : Fin n → R⟦X⟧) :
    opQ W u a N (v - v') = opQ W u a N v - opQ W u a N v' := by
  have h := seriesShiftProduct_add W u a N (v - v') v'
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem seriesShiftProduct_sum {ι : Type} (s : Finset ι) (a : ℤ) (N : ℕ) (f : ι → Fin n → R⟦X⟧) :
    opQ W u a N (∑ i ∈ s, f i) = ∑ i ∈ s, opQ W u a N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using seriesShiftProduct_zero W u a N
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, seriesShiftProduct_add, ih]

theorem seriesShiftProduct_comm_Phi (a : ℤ) (N : ℕ) (v : Fin n → R⟦X⟧) :
    opQ W u a N (Phi W u v) = Phi W u (opQ W u a N v) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [opQ, ih, Phi_sub, Phi_smul]

theorem level_seriesShiftProduct (a : ℤ) (N : ℕ) {κ : ℕ} {v : Fin n → R⟦X⟧} (h : Lvl κ v) :
    Lvl κ (opQ W u a N v) := by
  induction N with
  | zero => exact h
  | succ N ih => exact Lvl_sub (Phi_Lvl W u ih) (Lvl_smul _ ih)

theorem seriesShiftProduct_of_eigenvector (a : ℤ) (N : ℕ) {b : R} {v : Fin n → R⟦X⟧} (h : Phi W u v = b • v) :
    opQ W u a N v = (∏ j ∈ Finset.range N, (b - ((u ^ (-(a + (j : ℤ))) : Rˣ) : R))) • v := by
  induction N with
  | zero => simp [opQ]
  | succ N ih =>
    rw [opQ, ih, Phi_smul, h, Finset.prod_range_succ, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring

theorem seriesShiftProduct_add_length (a : ℤ) (N M : ℕ) (v : Fin n → R⟦X⟧) :
    opQ W u a (N + M) v = opQ W u (a + N) M (opQ W u a N v) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [← add_assoc, opQ, opQ, ih]
    push_cast
    rw [add_assoc]
end

def opM (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) : ℕ → (Fin n → R) → Fin n → R
  | 0, c => c
  | N + 1, c => A *ᵥ opM A u a N c - ((u ^ (-(a + N)) : Rˣ) : R) • opM A u a N c

theorem cvec_zero_opQ (W : Matrix (Fin n) (Fin n) R⟦X⟧) (u : Rˣ) (a : ℤ) (N : ℕ) (v : Fin n → R⟦X⟧) :
    coeffVector 0 (opQ W u a N v) = opM (coeffMatrix₂ 0 W) u a N (coeffVector 0 v) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [opQ, opM, cvec_map_sub, Phi_const, coeffVector_smul, ih]

theorem matrixShiftProduct_smul (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) (N : ℕ) (c : R) (x : Fin n → R) :
    opM A u a N (c • x) = c • opM A u a N x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [opM, ih, mulVec_smul, smul_sub]
    rw [smul_comm]

theorem matrixShiftProduct_sub (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) (N : ℕ) (x y : Fin n → R) :
    opM A u a N (x - y) = opM A u a N x - opM A u a N y := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [opM, ih, mulVec_sub, smul_sub]
    abel

theorem matrixShiftProduct_of_eigenvector (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) (N : ℕ) {b : R} {x : Fin n → R}
    (h : A *ᵥ x = b • x) :
    opM A u a N x = (∏ j ∈ Finset.range N, (b - ((u ^ (-(a + (j : ℤ))) : Rˣ) : R))) • x := by
  induction N with
  | zero => simp [opM]
  | succ N ih =>
    rw [opM, ih, mulVec_smul, h, Finset.prod_range_succ, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring

end PowerSeriesVectorOperators
end

end
end PhiModuleTheory.T
end
section

open scoped Matrix
open Matrix PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace LevelUniqueness
open PowerSeriesVectorOperators

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem Lvl_sum {ι : Type} (s : Finset ι) {κ : ℕ} (f : ι → Fin n → R⟦X⟧) (h : ∀ i ∈ s, Lvl κ (f i)) :
    Lvl κ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lvl_zero κ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Lvl_add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cvec_map_sum {ι : Type} (s : Finset ι) (m : ℕ) (f : ι → Fin n → R⟦X⟧) :
    coeffVector m (∑ i ∈ s, f i) = ∑ i ∈ s, coeffVector m (f i) := by
  funext j; simp [coeffVector]

theorem cvec_single_X_pow (m d : ℕ) (i j : Fin n) :
    coeffVector m (Pi.single i (X ^ d) : Fin n → R⟦X⟧) j = if j = i ∧ m = d then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [coeffVector, coeff_X_pow]
  · simp [coeffVector, h]

theorem trunc (k : ℕ) (v : Fin n → R⟦X⟧) : ∃ r, Lvl k r ∧
    v = (∑ i : Fin n, ∑ d ∈ Finset.range k, coeff d (v i) • (Pi.single i (X ^ d) : Fin n → R⟦X⟧)) + r := by
  refine ⟨_, ?_, (add_sub_cancel _ v).symm⟩
  intro m hm
  funext j
  rw [cvec_map_sub, Pi.sub_apply, cvec_map_sum, Finset.sum_apply]
  simp only [cvec_map_sum, Finset.sum_apply, coeffVector_smul, Pi.smul_apply, cvec_single_X_pow, smul_eq_mul]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single m]
  · simp [coeffVector]
  · intro d _ hd
    simp [Ne.symm hd]
  · intro hc; exact absurd (Finset.mem_range.2 hm) hc
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hc; exact absurd (Finset.mem_univ j) hc

theorem matrixShiftProduct_zero (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) (N : ℕ) : opM A u a N 0 = 0 := by
  simpa using matrixShiftProduct_smul A u a N 0 0

theorem matrixShiftProduct_add (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) (N : ℕ) (x y : Fin n → R) :
    opM A u a N (x + y) = opM A u a N x + opM A u a N y := by
  have h := matrixShiftProduct_sub A u a N (x + y) y
  rw [add_sub_cancel_right] at h
  rw [h]; abel

theorem matrixShiftProduct_sum {ι : Type} (s : Finset ι) (A : Matrix (Fin n) (Fin n) R) (u : Rˣ) (a : ℤ) (N : ℕ)
    (f : ι → Fin n → R) : opM A u a N (∑ i ∈ s, f i) = ∑ i ∈ s, opM A u a N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrixShiftProduct_zero A u a N
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, matrixShiftProduct_add, ih]

theorem eqn_const {W : Matrix (Fin n) (Fin n) R⟦X⟧} {u : Rˣ} {a : ℤ} {k : ℕ}
    (hE : ∀ z, eqn W u a k z = 0) (c : Fin n → R) : opM (coeffMatrix₂ 0 W) u a k c = 0 := by
  have h1 : ∀ i, opM (coeffMatrix₂ 0 W) u a k (Pi.single i 1) = 0 := fun i => by
    have e : coeffVector 0 (Pi.single i 1 : Fin n → R⟦X⟧) = Pi.single i 1 := by
      have := fun j => cvec_single_X_pow (R := R) 0 0 i j
      funext j
      by_cases h : j = i
      · subst h; simp [coeffVector]
      · simp [coeffVector, Pi.single_eq_of_ne h]
    rw [← e, ← cvec_zero_opQ]
    funext j
    exact hE (.inl (i, j))
  have h2 : c = ∑ i, c i • (Pi.single i 1 : Fin n → R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h2, matrixShiftProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [matrixShiftProduct_smul, h1, smul_zero]

theorem eqn_lvl {W : Matrix (Fin n) (Fin n) R⟦X⟧} {u : Rˣ} {a : ℤ} {k : ℕ}
    (hE : ∀ z, eqn W u a k z = 0) (v : Fin n → R⟦X⟧) : Lvl k (opQ W u (a - k) (2 * k) v) := by
  obtain ⟨r, hr, e⟩ := trunc k v
  rw [e, seriesShiftProduct_add, seriesShiftProduct_sum]
  refine Lvl_add (Lvl_sum _ _ fun i _ => ?_) (level_seriesShiftProduct W u _ _ hr)
  rw [seriesShiftProduct_sum]
  refine Lvl_sum _ _ fun d hd => ?_
  rw [seriesShiftProduct_smul]
  refine Lvl_smul _ fun m hm => ?_
  funext j
  exact hE (.inr (i, j, ⟨m, hm⟩, ⟨d, Finset.mem_range.1 hd⟩))
end

section
variable {F : Type} [Field F] {n : ℕ} {W : Matrix (Fin n) (Fin n) F⟦X⟧} {u : Fˣ} {a : ℤ} {k : ℕ}

def NoRoot (u : Fˣ) : Prop := ∀ i j : ℤ, ((u ^ i : Fˣ) : F) = ((u ^ j : Fˣ) : F) → i = j

theorem prod_ne (hu : NoRoot u) (w a' : ℤ) (N : ℕ) (h : ∀ j < N, a' + (j : ℤ) ≠ w) :
    ∏ j ∈ Finset.range N, (((u ^ (-w) : Fˣ) : F) - ((u ^ (-(a' + (j : ℤ))) : Fˣ) : F)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j hj he => ?_
  have := hu _ _ (sub_eq_zero.1 he)
  exact h j (Finset.mem_range.1 hj) (by omega)

def cst (c : Fin n → F) : Fin n → F⟦X⟧ := fun i => C (c i)

theorem cvec_zero_cst (c : Fin n → F) : coeffVector 0 (cst c) = c := by
  funext i; simp [coeffVector, cst]

theorem lift_low (hu : NoRoot u) (hE : ∀ z, eqn W u a k z = 0) {w : ℤ} (h1 : a ≤ w) (h2 : w < a + k)
    {c : Fin n → F} (hc : coeffMatrix₂ 0 W *ᵥ c = ((u ^ (-w) : Fˣ) : F) • c) :
    ∃ v, coeffVector 0 v = c ∧ Lvl k (Phi W u v - ((u ^ (-w) : Fˣ) : F) • v) := by
  obtain ⟨N₁, e1⟩ : ∃ N₁ : ℕ, (N₁ : ℤ) = w - (a - k) := ⟨(w - (a - k)).toNat, by omega⟩
  obtain ⟨N₂, e2⟩ : ∃ N₂ : ℕ, (N₂ : ℤ) = a + k - 1 - w := ⟨(a + k - 1 - w).toNat, by omega⟩
  have e3 : 2 * k = N₁ + (1 + N₂) := by omega
  set b : F := ((u ^ (-w) : Fˣ) : F) with hb
  set x := opQ W u (a - k) N₁ (cst c) with hx
  have hl : Phi W u (opQ W u (w + 1) N₂ x) - b • opQ W u (w + 1) N₂ x =
      opQ W u (a - k) (2 * k) (cst c) := by
    rw [e3, seriesShiftProduct_add_length, seriesShiftProduct_add_length, ← hx, show a - (k : ℤ) + (N₁ : ℤ) = w by omega, ← seriesShiftProduct_comm_Phi, ← seriesShiftProduct_smul,
      ← seriesShiftProduct_sub]
    congr 1
    simp [opQ, hb]
  have hc0 : coeffVector 0 (opQ W u (w + 1) N₂ x) =
      ((∏ j ∈ Finset.range N₂, (b - ((u ^ (-(w + 1 + (j : ℤ))) : Fˣ) : F))) *
        ∏ j ∈ Finset.range N₁, (b - ((u ^ (-(a - k + (j : ℤ))) : Fˣ) : F))) • c := by
    rw [cvec_zero_opQ, hx, cvec_zero_opQ, cvec_zero_cst, matrixShiftProduct_of_eigenvector _ u _ _ hc, matrixShiftProduct_smul, matrixShiftProduct_of_eigenvector _ u _ _ hc, smul_smul, mul_comm]
  have hne : ((∏ j ∈ Finset.range N₂, (b - ((u ^ (-(w + 1 + (j : ℤ))) : Fˣ) : F))) *
        ∏ j ∈ Finset.range N₁, (b - ((u ^ (-(a - k + (j : ℤ))) : Fˣ) : F))) ≠ 0 :=
    mul_ne_zero (prod_ne hu w _ _ fun j _ => by omega) (prod_ne hu w _ _ fun j hj => by omega)
  generalize ((∏ j ∈ Finset.range N₂, (b - ((u ^ (-(w + 1 + (j : ℤ))) : Fˣ) : F))) *
        ∏ j ∈ Finset.range N₁, (b - ((u ^ (-(a - k + (j : ℤ))) : Fˣ) : F))) = π at hc0 hne
  refine ⟨π⁻¹ • opQ W u (w + 1) N₂ x, ?_, ?_⟩
  · rw [coeffVector_smul, hc0, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rw [Phi_smul, smul_comm b, ← smul_sub, hl]
    exact Lvl_smul _ (eqn_lvl hE _)

theorem high_inj (hu : NoRoot u) (hE : ∀ z, eqn W u a k z = 0) {w : ℤ} (h1 : a ≤ w) {κ : ℕ}
    (hκ : k ≤ κ) {x : Fin n → F}
    (hx : ((u : F) ^ κ) • (coeffMatrix₂ 0 W *ᵥ x) = ((u ^ (-w) : Fˣ) : F) • x) : x = 0 := by
  have e : coeffMatrix₂ 0 W *ᵥ x = ((u ^ (-(w + κ)) : Fˣ) : F) • x := by
    have h2 : ((u ^ (-(w + κ)) : Fˣ) : F) * (u : F) ^ κ = ((u ^ (-w) : Fˣ) : F) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      congr 2; ring
    have h3 : ((u : F) ^ κ) ≠ 0 := pow_ne_zero _ u.ne_zero
    calc coeffMatrix₂ 0 W *ᵥ x = ((u : F) ^ κ)⁻¹ • (((u : F) ^ κ) • (coeffMatrix₂ 0 W *ᵥ x)) := by
          rw [smul_smul, inv_mul_cancel₀ h3, one_smul]
      _ = _ := by
          rw [hx, ← h2, smul_smul]
          congr 1
          field_simp
  have h3 := eqn_const hE x
  rw [matrixShiftProduct_of_eigenvector _ u _ _ e] at h3
  exact (smul_eq_zero.1 h3).resolve_left (prod_ne hu _ _ _ fun j hj => by omega)

theorem lvl_uniq (hu : NoRoot u) (hE : ∀ z, eqn W u a k z = 0) {w : ℤ} (h1 : a ≤ w)
    {y : Fin n → F⟦X⟧} (hy : Lvl k y) (he : Phi W u y = ((u ^ (-w) : Fˣ) : F) • y) : y = 0 := by
  have h : ∀ d, Lvl (k + d) y := fun d => by
    induction d with
    | zero => exact hy
    | succ d ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < k + d + 1 from hm) with h | rfl
      · exact ih m h
      · refine high_inj hu hE h1 (Nat.le_add_right k d) ?_
        rw [← Phi_lead W u ih, he, coeffVector_smul]
  funext i
  ext m
  have := congrFun (h (m + 1) m (by omega)) i
  simpa [coeffVector] using this
end
end LevelUniqueness

end
end PhiModuleTheory.T
end
section

open scoped Matrix
open Matrix PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace EigenbasisExistence
open PowerSeriesVectorOperators LevelUniqueness

section
variable {F : Type} [Field F] {n : ℕ}

def sol (W : Matrix (Fin n) (Fin n) F⟦X⟧) (u : Fˣ) (b : F) (k : ℕ) (r : Fin n → F⟦X⟧) (κ : ℕ) : Fin n → F :=
  if κ < k then 0 else
    (((u : F) ^ κ) • coeffMatrix₂ 0 W - b • (1 : Matrix (Fin n) (Fin n) F))⁻¹ *ᵥ
      (coeffVector κ r - ∑ j : Fin κ, ((u : F) ^ (j : ℕ)) • (coeffMatrix₂ (κ - j) W *ᵥ sol W u b k r j))
termination_by κ
decreasing_by exact j.2

def solv (W : Matrix (Fin n) (Fin n) F⟦X⟧) (u : Fˣ) (b : F) (k : ℕ) (r : Fin n → F⟦X⟧) : Fin n → F⟦X⟧ :=
  fun i => PowerSeries.mk fun m => sol W u b k r m i

theorem cvec_solv_eq_sol (W : Matrix (Fin n) (Fin n) F⟦X⟧) (u : Fˣ) (b : F) (k : ℕ) (r : Fin n → F⟦X⟧) (m : ℕ) :
    coeffVector m (solv W u b k r) = sol W u b k r m := by
  funext i; simp [coeffVector, solv]

theorem sol_low (W : Matrix (Fin n) (Fin n) F⟦X⟧) (u : Fˣ) (b : F) (k : ℕ) (r : Fin n → F⟦X⟧) {m : ℕ}
    (h : m < k) : sol W u b k r m = 0 := by
  rw [sol, if_pos h]

theorem cvec_Phi_eq_add_sum_fin (W : Matrix (Fin n) (Fin n) F⟦X⟧) (u : Fˣ) (v : Fin n → F⟦X⟧) (κ : ℕ) :
    coeffVector κ (Phi W u v) = ((u : F) ^ κ) • (coeffMatrix₂ 0 W *ᵥ coeffVector κ v) +
      ∑ j : Fin κ, ((u : F) ^ (j : ℕ)) • (coeffMatrix₂ (κ - j) W *ᵥ coeffVector j v) := by
  rw [cvec_Phi_eq_sum_antidiagonal, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j => ((u : F) ^ i) • (coeffMatrix₂ j W *ᵥ coeffVector i v)) κ,
    Finset.sum_range_succ, Nat.sub_self, add_comm,
    Fin.sum_univ_eq_sum_range (fun j => ((u : F) ^ j) • (coeffMatrix₂ (κ - j) W *ᵥ coeffVector j v)) κ]

theorem solve_high {W : Matrix (Fin n) (Fin n) F⟦X⟧} {u : Fˣ} {b : F} {k : ℕ}
    (hinj : ∀ κ, k ≤ κ → ∀ x : Fin n → F, ((u : F) ^ κ) • (coeffMatrix₂ 0 W *ᵥ x) = b • x → x = 0)
    {r : Fin n → F⟦X⟧} (hr : Lvl k r) :
    Lvl k (solv W u b k r) ∧ Phi W u (solv W u b k r) - b • solv W u b k r = r := by
  refine ⟨fun m hm => by rw [cvec_solv_eq_sol, sol_low _ _ _ _ _ hm], ?_⟩
  funext i
  ext κ
  have goal : coeffVector κ (Phi W u (solv W u b k r) - b • solv W u b k r) = coeffVector κ r := by
    rw [cvec_map_sub, coeffVector_smul, cvec_Phi_eq_add_sum_fin]
    simp only [cvec_solv_eq_sol]
    by_cases h : κ < k
    · have : ∀ j : Fin κ, sol W u b k r j = 0 := fun j => sol_low _ _ _ _ _ (j.2.trans h)
      simp [this, sol_low _ _ _ _ _ h, hr κ h]
    · set T := ((u : F) ^ κ) • coeffMatrix₂ 0 W - b • (1 : Matrix (Fin n) (Fin n) F) with hT
      have hTx : ∀ x, T *ᵥ x = ((u : F) ^ κ) • (coeffMatrix₂ 0 W *ᵥ x) - b • x := fun x => by
        rw [hT, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
      have key : ∀ x, T *ᵥ x = 0 → x = 0 := fun x hx =>
        hinj κ (Nat.not_lt.1 h) x (sub_eq_zero.1 ((hTx x).symm.trans hx))
      have hU : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1
        (Matrix.mulVec_injective_iff_isUnit.1 fun x y e =>
          sub_eq_zero.1 (key _ (by rw [mulVec_sub]; exact sub_eq_zero.2 e)))
      have e : sol W u b k r κ = T⁻¹ *ᵥ (coeffVector κ r - ∑ j : Fin κ, ((u : F) ^ (j : ℕ)) •
          (coeffMatrix₂ (κ - j) W *ᵥ sol W u b k r j)) := by
        rw [sol, if_neg h]
      have e2 : T *ᵥ sol W u b k r κ = coeffVector κ r - ∑ j : Fin κ, ((u : F) ^ (j : ℕ)) •
          (coeffMatrix₂ (κ - j) W *ᵥ sol W u b k r j) := by
        conv_lhs => rw [e]
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, one_mulVec]
      rw [hTx] at e2
      rw [add_sub_right_comm, e2, sub_add_cancel]
  exact congrFun (congrArg (fun f => f) goal) i

theorem lift_eig {W : Matrix (Fin n) (Fin n) F⟦X⟧} {u : Fˣ} {a : ℤ} {k : ℕ} (hu : NoRoot u)
    (hE : ∀ z, eqn W u a k z = 0) {w : ℤ} (h1 : a ≤ w) (h2 : w < a + k) {c : Fin n → F}
    (hc : coeffMatrix₂ 0 W *ᵥ c = ((u ^ (-w) : Fˣ) : F) • c) :
    ∃ v, coeffVector 0 v = c ∧ Phi W u v = ((u ^ (-w) : Fˣ) : F) • v := by
  obtain ⟨v₀, e0, hl⟩ := lift_low hu hE h1 h2 hc
  have hr : Lvl k (-(Phi W u v₀ - ((u ^ (-w) : Fˣ) : F) • v₀)) := by
    have := Lvl_smul (-1 : F) hl
    simpa using this
  obtain ⟨hy, ey⟩ := solve_high (fun κ hκ x hx => high_inj hu hE h1 hκ hx) hr
  have hk : 0 < k := by omega
  refine ⟨v₀ + solv W u ((u ^ (-w) : Fˣ) : F) k (-(Phi W u v₀ - ((u ^ (-w) : Fˣ) : F) • v₀)), ?_, ?_⟩
  · rw [coeffVector_add, hy 0 hk, add_zero, e0]
  · rw [Phi_add, smul_add]
    have := ey
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel

theorem span_eig (A : Matrix (Fin n) (Fin n) F) {u : Fˣ} (hu : NoRoot u) (a : ℤ) (N : ℕ) (c : Fin n → F)
    (h : opM A u a N c = 0) :
    c ∈ Submodule.span F {x : Fin n → F | ∃ j : ℕ, j < N ∧ A *ᵥ x = ((u ^ (-(a + (j : ℤ))) : Fˣ) : F) • x} := by
  induction N generalizing c with
  | zero => simpa [opM] using h
  | succ N ih =>
    set y := opM A u a N c with hy
    have e : A *ᵥ y = ((u ^ (-(a + (N : ℤ))) : Fˣ) : F) • y := sub_eq_zero.1 h
    have hp := prod_ne hu (a + N) a N fun j hj => by omega
    generalize hπ : ∏ j ∈ Finset.range N, (((u ^ (-(a + (N : ℤ))) : Fˣ) : F) -
      ((u ^ (-(a + (j : ℤ))) : Fˣ) : F)) = π at hp
    have e2 : opM A u a N y = π • y := by rw [matrixShiftProduct_of_eigenvector A u a N e, hπ]
    have e3 : opM A u a N (c - π⁻¹ • y) = 0 := by
      rw [matrixShiftProduct_sub, matrixShiftProduct_smul, e2, smul_smul, inv_mul_cancel₀ hp, one_smul, ← hy, sub_self]
    have e4 := ih _ e3
    have hm : Submodule.span F {x : Fin n → F | ∃ j : ℕ, j < N ∧ A *ᵥ x = ((u ^ (-(a + (j : ℤ))) : Fˣ) : F) • x} ≤
        Submodule.span F {x : Fin n → F | ∃ j : ℕ, j < N + 1 ∧ A *ᵥ x = ((u ^ (-(a + (j : ℤ))) : Fˣ) : F) • x} :=
      Submodule.span_mono fun x ⟨j, hj, hx⟩ => ⟨j, by omega, hx⟩
    have e5 : y ∈ Submodule.span F {x : Fin n → F | ∃ j : ℕ, j < N + 1 ∧ A *ᵥ x = ((u ^ (-(a + (j : ℤ))) : Fˣ) : F) • x} :=
      Submodule.subset_span ⟨N, by omega, e⟩
    have := Submodule.add_mem _ (hm e4) (Submodule.smul_mem _ π⁻¹ e5)
    simpa using this

theorem eig_basis {W : Matrix (Fin n) (Fin n) F⟦X⟧} {u : Fˣ} {a : ℤ} {k : ℕ} (hu : NoRoot u)
    (hE : ∀ z, eqn W u a k z = 0) :
    ∃ (M : Matrix (Fin n) (Fin n) F) (w : Fin n → ℤ), IsUnit M.det ∧ (∀ l, a ≤ w l ∧ w l < a + k) ∧
      ∀ l, coeffMatrix₂ 0 W *ᵥ (fun i => M i l) = ((u ^ (-(w l)) : Fˣ) : F) • fun i => M i l := by
  set s : Set (Fin n → F) :=
    {x | ∃ j : ℕ, j < k ∧ coeffMatrix₂ 0 W *ᵥ x = ((u ^ (-(a + (j : ℤ))) : Fˣ) : F) • x} with hs
  have top : Submodule.span F s = ⊤ := eq_top_iff.2 fun c _ => span_eig _ hu a k c (eqn_const hE c)
  obtain ⟨b, hbs, hsp, hli⟩ := exists_linearIndependent F s
  let B₀ := Module.Basis.mk hli (by simp [hsp, top])
  let B := B₀.reindex (B₀.indexEquiv (Pi.basisFun F (Fin n)))
  have hB : ∀ l, B l ∈ s := fun l => by
    simp only [B, Module.Basis.reindex_apply, B₀, Module.Basis.mk_apply]
    exact hbs (Subtype.coe_prop _)
  choose j hj hj' using hB
  refine ⟨(Pi.basisFun F (Fin n)).toMatrix B, fun l => a + j l, ?_, fun l => ⟨by show a ≤ a + (j l : ℤ); omega, by
    show a + (j l : ℤ) < a + k
    have := hj l; omega⟩, ?_⟩
  · exact Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _)
  · intro l
    have := hj' l
    convert this using 2 <;> (funext i; simp [Module.Basis.toMatrix_apply])
end
end EigenbasisExistence

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CharacterPowerDensity
open PowerSeriesVectorOperators LevelUniqueness EigenbasisExistence

theorem dens_pow {v b : ℤ_[p]} (h0 : v ≠ 1) (h1 : ‖v - 1‖ < ‖(p : ℤ_[p])‖) (hb : ‖b - 1‖ ≤ ‖v - 1‖) (r : ℕ) :
    ∃ m : ℕ, ‖b - v ^ m‖ ≤ ‖(p : ℤ_[p])‖ ^ r * ‖v - 1‖ := by
  have hq : ‖(p : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  have hv : ‖v‖ = 1 := by
    have e : v = 1 + (v - 1) := by ring
    have hlt : ‖v - 1‖ < ‖(1 : ℤ_[p])‖ := by rw [norm_one]; exact h1.trans_le hq
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
  have hU : IsUnit v := PadicInt.isUnit_iff.2 hv
  induction r with
  | zero => exact ⟨0, by simpa using hb⟩
  | succ r ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨y, hy⟩ := hU
    have hn : ‖v ^ m‖ = 1 := by rw [norm_pow, hv, one_pow]
    obtain ⟨b', hb'⟩ : ∃ b', b = v ^ m * b' :=
      ⟨((y⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ m * b, by rw [← mul_assoc, ← mul_pow, ← hy, y.mul_inv, one_pow, one_mul]⟩
    have e1 : ‖b' - 1‖ = ‖b - v ^ m‖ := by
      rw [hb', show v ^ m * b' - v ^ m = v ^ m * (b' - 1) by ring, norm_mul, hn, one_mul]
    have hvr : ‖v ^ p ^ r - 1‖ = ‖(p : ℤ_[p])‖ ^ r * ‖v - 1‖ := norm_pow_p_pow h1 r
    have hp0 : p ^ r ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    obtain ⟨i, hi⟩ := PeriodModulesAndTowers.SenRamifiedTowerTraces.gen (v := v ^ p ^ r) (b := b') (pow_ne_one' h1 h0 hp0)
      (by rw [hvr]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)).trans h1.le)
      (by rw [e1, hvr]; exact hm)
    refine ⟨m + p ^ r * i, ?_⟩
    rw [pow_add, pow_mul, hb', ← mul_sub, norm_mul, hn, one_mul, pow_succ]
    rw [hvr] at hi
    exact hi.trans_eq (by ring)

theorem norm_chi (g : Γ p) : ‖chi g‖ = 1 :=
  PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem chi_eq_one {U : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ U) : chi h = 1 := by
  by_contra hc
  have h0 : 0 < ‖chi h - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h0 (inv_lt_one_of_one_lt₀ hp1)
  have h1 : ‖chi h - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := (Subgroup.mem_iInf.1 hh m).2
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at h1
  exact absurd h1 (not_le.2 hm)

theorem mem_cyclotomicKernelSubgroup_of_chi_eq_one {U : Subgroup (Γ p)} {h : Γ p} (hU : h ∈ U) (h1 : chi h = 1) : h ∈ CyclotomicKernelSubgroup₃ U :=
  Subgroup.mem_iInf.2 fun m => ⟨hU, by
    change ‖chi h - 1‖ ≤ (p : ℝ) ^ (-m : ℤ)
    rw [h1, sub_self, norm_zero]; positivity⟩

theorem cont_chi : Continuous (chi : Γ p → ℤ_[p]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))

theorem dense_pts {U : Subgroup (Γ p)} {γ : Γ p} (hU : IsOpen (U : Set (Γ p))) (hγ : γ ∈ U) (h0 : chi γ ≠ 1)
    (h1 : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (hg : ∀ g ∈ U, ‖chi g - 1‖ ≤ ‖chi γ - 1‖) {g : Γ p} (hgU : g ∈ U) :
    ∃ (𝓕 : Ultrafilter ℕ) (m : ℕ → ℕ) (h : Γ p), h ∈ CyclotomicKernelSubgroup₃ U ∧
      Tendsto (fun r => γ ^ (m r) * h) 𝓕 (𝓝 g) := by
  choose m hm using fun r => dens_pow h0 h1 (hg g hgU) r
  let x : ℕ → Γ p := fun r => (γ ^ (m r))⁻¹ * g
  have hx : ∀ r, x r ∈ U := fun r => mul_mem (inv_mem (pow_mem hγ _)) hgU
  have hK : IsCompact (U : Set (Γ p)) := (Subgroup.isClosed_of_isOpen U hU).isCompact
  obtain ⟨h, hhU, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK ((hyperfilter ℕ).map x) (by
    simp only [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (Filter.Eventually.of_forall hx))
  have hlim' : Tendsto x (hyperfilter ℕ) (𝓝 h) := hlim
  have t1 : Tendsto (fun r => chi (x r)) (hyperfilter ℕ) (𝓝 (chi h)) := (cont_chi.tendsto h).comp hlim'
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have t2 : Tendsto (fun r => chi (x r)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have b : ∀ r, ‖chi (x r) - 1‖ ≤ ‖(p : ℤ_[p])‖ ^ r * ‖chi γ - 1‖ := fun r => by
      refine le_trans (le_of_eq ?_) (hm r)
      have e : chi g = chi γ ^ m r * chi (x r) := by
        rw [← chi_pow, ← chi_mul]; simp [x]
      rw [e, show chi γ ^ m r * chi (x r) - chi γ ^ m r = chi γ ^ m r * (chi (x r) - 1) by ring,
        norm_mul, norm_pow, norm_chi, one_pow, one_mul]
    refine squeeze_zero (fun _ => norm_nonneg _) b ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const ‖chi γ - 1‖
  have h2 : chi h = 1 := tendsto_nhds_unique t1 (t2.mono_left Nat.hyperfilter_le_atTop)
  refine ⟨hyperfilter ℕ, m, h, mem_cyclotomicKernelSubgroup_of_chi_eq_one hhU h2, ?_⟩
  have t3 := (tendsto_const_nhds (x := g)).mul hlim'.inv |>.mul (tendsto_const_nhds (x := h))
  simp only [inv_mul_cancel_right] at t3
  refine t3.congr fun r => ?_
  simp [x]

variable {n : ℕ} {U : Subgroup (Γ p)} {γ : Γ p} {W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}

theorem rescale_rescale' (a b : Qp p) (f : (Qp p)⟦X⟧) : rescale a (rescale b f) = rescale (a * b) f := by
  ext m; simp [coeff_rescale, mul_pow]; ring

theorem Phi_mul (hW : IsPowerSeriesCocycle U γ epsL W) {g h : Γ p} (hg : g ∈ U) (hh : h ∈ U) (v : Fin n → (Qp p)⟦X⟧) :
    Phi (W (g * h)) (epsL (g * h)) v = Phi (W g) (epsL g) (Phi (W h) (epsL h) v) := by
  simp only [Phi]
  rw [hW.mul g hg h hh, ← mulVec_mulVec]
  congr 1
  funext l
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, rescale_rescale', cyclotomicCharacter_map_mul,
    Units.val_mul]

def EqAt (W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (v : Fin n → (Qp p)⟦X⟧) (w : ℤ) (g : Γ p) : Prop :=
  Phi (W g) (epsL g) v = ((epsL g ^ (-w) : (Qp p)ˣ) : Qp p) • v

theorem EqAt_mul (hW : IsPowerSeriesCocycle U γ epsL W) {v : Fin n → (Qp p)⟦X⟧} {w : ℤ} {g h : Γ p} (hg : g ∈ U) (hh : h ∈ U)
    (eg : EqAt W v w g) (eh : EqAt W v w h) : EqAt W v w (g * h) := by
  rw [EqAt, Phi_mul hW hg hh, eh, Phi_smul, eg, smul_smul, cyclotomicCharacter_map_mul, mul_zpow, Units.val_mul, mul_comm]

theorem cyclotomicCharacter_eq_one_of_mem_kernel {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ U) : epsL h = 1 :=
  Units.ext (by rw [cyclotomicCharacter_val_eq_algebraMap, chi_eq_one hh]; simp)

theorem EqAt_inf (hW : IsPowerSeriesCocycle U γ epsL W) (v : Fin n → (Qp p)⟦X⟧) (w : ℤ) {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ U) :
    EqAt W v w h := by
  rw [EqAt, hW.inf h hh, cyclotomicCharacter_eq_one_of_mem_kernel hh]
  funext i
  simp [Phi]

theorem one_inf : (1 : Γ p) ∈ CyclotomicKernelSubgroup₃ U := one_mem _

theorem EqAt_pow (hW : IsPowerSeriesCocycle U γ epsL W) {v : Fin n → (Qp p)⟦X⟧} {w : ℤ} (e : EqAt W v w γ) (m : ℕ) :
    EqAt W v w (γ ^ m) := by
  induction m with
  | zero => simpa using EqAt_inf hW v w (one_inf (U := U))
  | succ m ih => rw [pow_succ]; exact EqAt_mul hW (pow_mem hW.mem _) hW.mem ih e

end CharacterPowerDensity

end
end PhiModuleTheory.T
end
