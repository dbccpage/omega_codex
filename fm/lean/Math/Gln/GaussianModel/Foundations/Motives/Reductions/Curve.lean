import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals
import Gln.GaussianModel.Foundations.Integers.LocalDistance
import Gln.GaussianModel.Foundations.CurveSquare.Convexity.Convolution

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set
open Integers (placesOver locDist)
open Rules (IsOpenProfile mass comass mass_mono mass_shift comass_shift)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {φ ψ α : Z → ℝ} {w : ℕ} {h : ℝ}

theorem Local.isOpenProfile_constIndicatorProfile_Icc {U : Set Z} {a b : ℝ} (p : 0 ≤ h) (o : IsOpen U) (s : U ⊆ Z.pos ⁻¹' Icc a b) : IsOpenProfile (constIndicatorProfile h U) where
  nonneg := indicator_nonneg fun _ _ => p
  lsc := o.lowerSemicontinuous_indicator p
  bdd := ⟨h, forall_mem_range.2 fun _ => indicator_apply_le' (fun _ => le_rfl) fun _ => p⟩
  compact := .intro (Z.isCompact_preimage_pos isCompact_Icc) fun _ n => indicator_of_notMem (fun m => n (s m)) _

theorem IsShort.mono (s : IsShort ψ) (l : ∀ z, 0 < φ z → 0 < ψ z) : IsShort φ := s.imp fun _ h z p => h z (l z p)

theorem IsShort.shift (s : IsShort ψ) (u : Z) : IsShort (Z.shift u ψ) := s.elim fun ξ h => ⟨ξ + Z.pos u, fun z p => by
  have := h _ p; rw [Z.pos_mul, Z.pos_inv] at this; constructor <;> linarith [this.1, this.2]⟩

namespace Curve
variable (C : Curve D Z)

theorem one_class [C.OneClass] : ∀ p ∈ C.good, ∃ g, ∀ᵐ v ∂placesOver D p, IsConj g (C.frob (p, v)) := OneClass.out

theorem K_zero (p : 0 < w) : C.K w 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [C.rk_K .zero (by simpa using p)])

theorem K_anti (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass ψ < w) (l : φ ≤ ψ) : C.K w ψ ≤ C.K w φ := by
  rw [← sup_eq_right.2 l] at m ⊢; exact (C.K_sup o o' m).trans_le inf_le_left

theorem K_inf (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass (φ ⊔ ψ) < w) : C.K w (φ ⊓ ψ) = C.K w φ ⊔ C.K w ψ := by
  have M {χ} (k : IsOpenProfile χ) (l : χ ≤ φ ⊔ ψ) : mass χ < w := (mass_mono k.profile (o.sup o').profile l).trans_lt m
  have a := M o le_sup_left; have b := M o' le_sup_right
  refine (eq_of_le_of_rk_le (sup_le (C.K_anti (o.inf o') o a inf_le_left) (C.K_anti (o.inf o') o' b inf_le_right)) ?_).symm
  have := rk_sup_add_inf (C.K w φ) (C.K w ψ)
  rw [← C.K_sup o o' m, C.rk_K (o.sup o') m, C.rk_K o a, C.rk_K o' b] at this
  rw [C.rk_K (o.inf o') (M (o.inf o') inf_le_sup)]
  linear_combination -this - Rules.mass_sup_add_inf o.profile o'.profile / w

theorem isOpenProfile_sup {β : Type*} {s : Finset β} {ψ : β → Z → ℝ} (o : ∀ i ∈ s, IsOpenProfile (ψ i)) (n : s.Nonempty) :
    IsOpenProfile (s.sup' n ψ) := Finset.sup'_induction n ψ (fun _ a _ b => a.sup b) o

theorem K_sup' {β : Type*} {s : Finset β} {ψ : β → Z → ℝ} (o : ∀ i ∈ s, IsOpenProfile (ψ i)) (n : s.Nonempty) (m : mass (s.sup' n ψ) < w) :
    C.K w (s.sup' n ψ) = s.inf fun i => C.K w (ψ i) := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i s _ n ih =>
    rw [Finset.forall_mem_cons] at o; rw [Finset.sup'_cons n] at m ⊢
    have k := isOpenProfile_sup o.2 n
    rw [C.K_sup o.1 k m, ih o.2 ((mass_mono k.profile (o.1.sup k).profile le_sup_right).trans_lt m), Finset.inf_cons]

theorem dist_K_of_le (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass ψ < w) (l : φ ≤ ψ) :
    dist (C.K w ψ) (C.K w φ) = (mass ψ - mass φ) / w := by
  rw [dist_of_le (C.K_anti o o' m l), C.rk_K o' m, C.rk_K o ((mass_mono o.profile o'.profile l).trans_lt m)]; ring

theorem dist_K_le (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass φ < w) (m' : mass ψ < w) : dist (C.K w φ) (C.K w ψ) ≤ Z.dist₁ φ ψ / w := by
  have e : Z.dist₁ φ ψ = mass (φ ⊔ ψ) - mass (φ ⊓ ψ) := Flow.dist₁_eq o.profile.integrable o'.profile.integrable
  grw [dist_triangle_right _ _ (C.K w (φ ⊓ ψ)), C.dist_K_of_le (o.inf o') o m inf_le_left, C.dist_K_of_le (o.inf o') o' m' inf_le_right, e]
  linear_combination -Rules.mass_sup_add_inf o.profile o'.profile / w

theorem uniformContinuous_K (o : IsOpenProfile ψ) (m : mass ψ < w) : UniformContinuous fun u => C.K w (Z.shift u ψ) := by
  refine Metric.uniformContinuous_iff.2 fun ε p => ?_
  obtain ⟨δ, d, h⟩ := Metric.eventually_nhds_iff.1 (((Rules.Convex.tendsto_shift o.profile 1).div_const w).eventually_lt_const (by simpa using p))
  refine ⟨δ, d, fun a b l => (C.dist_K_le (o.shift a) (o.shift b) (by simpa) (by simpa)).trans_lt ?_⟩
  rw [← Flow.dist₁_shift b⁻¹, Flow.shift_shift, Flow.shift_shift, mul_inv_cancel]
  exact h (by rwa [← mul_inv_cancel b, dist_mul_right])

theorem energy_shift (o : IsOpenProfile ψ) (u : Z) : C.energy (Z.shift u ψ) = .ofReal (Z.exp u) * C.energy ψ := by
  simpa using! C.energy_smul u o one_pos

theorem energy_const_smul (o : IsOpenProfile ψ) (p : 0 < h) : C.energy (h • ψ) = .ofReal (h ^ 2) * C.energy ψ := by
  simpa using! C.energy_smul 1 o p

theorem ht_K_le (o : IsOpenProfile ψ) (m : mass ψ < w) (e : C.energy ψ ≠ ∞) : ht (C.K w ψ) ≤ comass ψ + (C.energy ψ).toReal / w := by
  have n := Rules.mass_nonneg o.profile
  rw [← sub_le_iff_le_add', le_div_iff₀ (n.trans_lt m)]
  linarith [C.ht_K o m e, mul_nonneg n (Rules.comass_nonneg o.profile)]

theorem ht_K_shift (o : IsOpenProfile ψ) (m : mass ψ < w) (e : C.energy ψ ≠ ∞) (u : Z) :
    Bdl (C.K w (Z.shift u ψ)) ∧ ht (C.K w (Z.shift u ψ)) = Z.exp u * ht (C.K w ψ) := by
  have f : C.energy (Z.shift u ψ) ≠ ∞ := by rw [C.energy_shift o]; finiteness
  refine ⟨(C.bdl_K (o.shift u) (by simpa)).2 f, mul_left_cancel₀ ((Rules.mass_nonneg o.profile).trans_lt m).ne' ?_⟩
  rw [C.ht_K (o.shift u) (by simpa) f, mul_left_comm, C.ht_K o m e, C.energy_shift o]; simp [(Z.exp_pos u).le]; ring

@[simps good frob sites K energy] def copy (g : Equiv.Perm Site) : Curve D Z :=
  { C with
    sites := g '' C.sites
    countable := C.countable.image g
    K w ψ := perm g (C.K w ψ)
    on_K w ψ := On.image (C.on_K w ψ) g
    rk_K o m := by simp [C.rk_K o m]
    K_sup o o' m := by simp [C.K_sup o o' m]
    bdl_K o m := by simp [C.bdl_K o m]
    ht_K o m e := by rw [ht_perm g ((C.bdl_K o m).2 e), C.ht_K o m e]
    slopes_K {_ _ X} o m b l := by simpa [ht_perm _ b] using C.slopes_K (X := perm g⁻¹ X) o m (by simpa) (by simpa using (perm g⁻¹).mono l)
    crossing := by simpa [ReductionLE] using C.crossing
    chain p k w n := by
      obtain ⟨T, a, b, c, d⟩ := C.chain p k w n
      exact ⟨fun a => perm g (T a), fun _ _ l => (perm g).mono (a l), by simpa using b, by simpa using c, by simpa [ReductionLE] using d⟩
    apart p k := (C.apart p k).mono fun v H w n h ξ ι a b c d => by
      rw [← H w n h ξ ι a b c d]; simp only [val_perm, ← Hom.map_inter, Emb.rk_eq, Spec.rk_eq] }

theorem exists_copy {A : Set Site} (c : A.Countable) : ∃ g, Disjoint A (C.copy g).sites := Site.exists_disjoint C.countable c

section
variable {v : L.Place} {a : ℝ} {X Y B : L.Sub Unit}

private theorem reductionLE_of_locDist_le (l : locDist v a X Y ≤ rk Y - rk X) : ReductionLE v a X Y :=
  l.antisymm (.trans (by simpa using (abs_sub_le_iff.1 (abs_rk_sub_le (val v X) (val v Y))).2) (Integers.le_locDist v a X Y))

private theorem reductionLE_of_le (l : X ≤ Y) : ReductionLE v a X Y := reductionLE_of_locDist_le (dist_of_le l ▸ Integers.locDist_le v a X Y)

private theorem reductionLE_trans (p : 0 < a) (h : ReductionLE v a X Y) (k : ReductionLE v a Y B) : ReductionLE v a X B :=
  reductionLE_of_locDist_le (by rw [ReductionLE] at h k; linarith [Integers.locDist_triangle v X Y B p])

end

private def thick (φ : Z → ℝ) (c : ℝ) : Z → ℝ := φ + fun z => (Z.exp z)⁻¹ * constIndicatorProfile c {z | 0 < φ z} z

private theorem thick_apply (o : IsOpenProfile φ) (c z) : thick φ c z = if 0 < φ z then φ z + c / Z.exp z else 0 := by
  split_ifs with h <;> simp [thick, constIndicatorProfile, h, div_eq_inv_mul]; exact le_antisymm (not_lt.1 h) (o.nonneg z)

private theorem isOpen_thick (o : IsOpenProfile φ) {c} (p : 0 ≤ c) : IsOpenProfile (thick φ c) := by
  obtain ⟨a, b, s⟩ := bddBelow_bddAbove_iff_subset_Icc.1 (isBounded_iff_bddBelow_bddAbove.1 (o.compact.image Z.continuous_pos).isBounded)
  exact o.add ((Local.isOpenProfile_constIndicatorProfile_Icc p (o.lsc.isOpen_preimage 0) fun z m => s ⟨z, subset_tsupport _ (ne_of_gt m), rfl⟩).mul
    (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne') fun z => inv_pos.2 (Z.exp_pos z))

theorem crossing_shift {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, ∀ (k w : ℕ) (ψ φ : Z → ℝ), IsOpenProfile ψ → IsOpenProfile φ → IsShort φ → mass ψ < w →
    ∀ h > 0, (∀ z, 0 < φ z → φ z + 2 * h / Z.exp z ≤ ψ z) →
      ReductionLE v (h * Real.log p * D.ord p v) (C.K w ψ) (C.K w (Z.shift (C.frob (p, v) ^ k) φ)) := by
  filter_upwards [C.crossing p good, Integers.ae_order_pos D p] with v cross ord k w ψ φ o o' short m h pos le
  set θ := C.frob (p, v)
  have two : (2 : ℝ) ≤ p := mod_cast p.2.two_le
  have e : Z.exp θ = p := by rw [Flow.exp, C.pos_frob, Real.exp_log (by linarith)]
  have a : 0 < h * Real.log p * D.ord p v := mul_pos (mul_pos pos (Real.log_pos (by linarith))) ord
  let γ (j : ℕ) := thick φ (2 * h / 2 ^ j)
  have O j : IsOpenProfile (γ j) := isOpen_thick o' (by positivity)
  have l j : γ j ≤ ψ := fun z => by
    have := Z.exp_pos z
    simp only [γ, thick_apply o']; split_ifs with q
    · grw [← le z q, div_le_self (a := 2 * h) (b := 2 ^ j) (by positivity) (one_le_pow₀ one_le_two)]
    · exact o.nonneg z
  have S j : IsShort (γ j) := short.mono fun z p => by_contra fun n => by simp [γ, thick_apply o', n] at p
  have M j u : mass (Z.shift u (γ j)) < w := by simpa using (mass_mono (O j).profile o.profile (l j)).trans_lt m
  refine reductionLE_trans (Y := C.K w (Z.shift (θ ^ k) (γ k))) a ?_ (reductionLE_of_le (C.K_anti (o'.shift _) ((O k).shift _) (M ..) fun z => ?_))
  · induction k with
    | zero => simpa using reductionLE_of_le (C.K_anti (O 0) o m (l 0))
    | succ j ih =>
      refine reductionLE_trans a ih ?_
      convert cross w _ _ ((O j).shift (θ ^ j)) ((O (j + 1)).shift (θ ^ (j + 1))) ((S _).shift _) (M ..) (h * p) (by positivity) fun z => ?_ using 2
      · field_simp
      obtain ⟨y, rfl⟩ := mul_right_surjective (θ ^ (j + 1)) z
      have := Z.exp_pos y
      simp only [Flow.shift, mul_inv_cancel_right, show y * θ ^ (j + 1) * θ⁻¹ * (θ ^ j)⁻¹ = y by group, γ, thick_apply o']
      split_ifs <;> intro q
      · rw [Z.exp_mul, show Z.exp (θ ^ (j + 1)) = p ^ (j + 1) by rw [← e, Flow.exp, Z.pos_pow, Real.exp_nat_mul]; rfl]
        calc _ = φ y + (h / 2 ^ j + h / p ^ j) / Z.exp y := by field_simp; ring
          _ ≤ φ y + (h / 2 ^ j + h / 2 ^ j) / Z.exp y := by gcongr
          _ = _ := by ring
      · simp at q
  · simp only [Flow.shift, γ, thick_apply o']; split_ifs with q
    exacts [le_add_of_nonneg_right (div_nonneg (by positivity) (Z.exp_pos _).le), not_lt.1 q]

theorem crossing_pow {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, ∀ (k w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → IsShort α → mass ψ < w →
    ∀ h > 0, (∀ z, 0 < α (z * C.frob (p, v) ^ k) → α (z * C.frob (p, v) ^ k) + 2 * h / Z.exp z ≤ ψ z) →
      ReductionLE v (h * Real.log p * D.ord p v) (C.K w ψ) (C.K w α) :=
  (C.crossing_shift good).mono fun v H k w ψ α o o' s m h pos l => by
    simpa [Flow.shift_shift] using H k w ψ _ o (o'.shift (C.frob (p, v) ^ k)⁻¹) (s.shift _) m h pos (by simpa [Flow.shift] using l)

end Curve
end GaussianFoundations.Motives
