import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootOperators
import Gln.GaussianModel.SteinbergForms.Minors.Nets.CoxRing

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard Function Filter
open scoped NNReal
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {W : Set Width} {S : Set Site}

theorem exists_sources (L : Label K Hs₂ Γ LeafGroup) (c : W.Finite) : ∃ L : Label K Hs₂ Γ LeafGroup, ∀ w ∈ W, Nonempty (L.Source (canonical w)) := by
  choose C _ h using fun w => L.exists_dim_shrink_le (canonical w)
  obtain ⟨B, one, l⟩ := ((eventually_ge_atTop 1).and (c.eventually_all.2 fun w _ => eventually_ge_atTop (C w))).exists
  obtain ⟨e, r, -⟩ := L.exists_part (c := B⁻¹) (by positivity) (inv_le_one_of_one_le₀ one) Set.countable_empty
  exact ⟨L.shrink e, fun w k => ((L.shrink e).exists_source _ ((h w e).trans (ENNReal.ofReal_le_one.2 (by
    grw [r, l w k, mul_inv_cancel₀ (by positivity)]))) Set.countable_empty).nonempty⟩

theorem exists_roots (L : Label K Hs₂ Γ LeafGroup) (ι : Type) [Fintype ι] (c : W.Finite) (k : S.Countable) :
    ∃ R : Roots K ι, (∀ a, Disjoint S (R.sites a)) ∧ ∀ w : ι → Width, (∀ a, (w a).Pos) → (∀ a, w a ∈ W) → ∃ A : R.At, A.w = w := by
  classical
  obtain ⟨L, h⟩ := exists_sources L c
  have := c.to_subtype
  have T (w : W) := (h w w.2).some
  let U := L.allSites ∪ ⋃ w, (T w).sites
  have u : U.Countable := L.countable_allSites.union (Set.countable_iUnion fun w => (T w).countable)
  have this (F : Finset ι) : ∃ g : ι → Equiv.Perm Site, ∀ a ∈ F, Disjoint S (g a '' U) ∧ ∀ b ∈ F, a ≠ b → Disjoint (g a '' U) (g b '' U) := by
    clear_value U
    induction F using Finset.induction with
    | empty => simp
    | insert a F n ih =>
      obtain ⟨g, h⟩ := ih
      obtain ⟨x, d⟩ := Site.exists_disjoint u (k.union (Set.countable_iUnion fun a => u.image (g a)))
      rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
      have := fun b => (d.2 b).symm
      exact ⟨fun b => if b = a then x else g b, fun b m => ⟨by grind, fun c o n => by dsimp only; split_ifs <;> simp_all⟩⟩
  obtain ⟨g, d⟩ := this .univ
  simp only [Finset.mem_univ, true_imp_iff] at d
  refine ⟨⟨fun a => L.copy (g a), fun a => g a '' U, fun _ => u.image _, fun a => (d a).2, fun a b n => ((d a).2 b n).mono ?_ ?_⟩, fun a => (d a).1,
    fun w p m => ⟨⟨w, p, fun a => (T ⟨w a, m a⟩).copy (g a), fun a => Set.image_mono fun _ s => .inr (Set.mem_iUnion_of_mem _ s)⟩, rfl⟩⟩
    <;> exact (L.allSites_copy _).le.trans (Set.image_mono Set.subset_union_left)

theorem same_of_degree {ι : Type} [Fintype ι] {V W : ι → Width} (μ : Lines ι) {w : ℝ} (p : 0 ≤ V) (q : 0 ≤ w) (e : ∀ a j, W a j = V a j + degree μ a j * w) :
    (Cocycle.pi fun a => canonical (σ := σ) (W a)).Same ((Cocycle.pi fun a => canonical (V a)) * μ.1.cocycle w) := by
  obtain rfl := funext₂ e
  refine (Cocycle.Same.pi fun a => canonical_add (p a) fun j => mul_nonneg (degree μ a j).cast_nonneg q).trans ?_
  rw [Cocycle.pi_mul]; exact .mul (.refl _) (Degrees.same μ w).symm

theorem Roots.At.holds {ι : Type} [Fintype ι] {R : Roots K ι} {A : R.At} {W : ι → Width} (μ : Lines ι) {w : ℝ} (p : 0 ≤ W) (q : 0 ≤ w)
    (e : ∀ a j, A.w a j = W a j + degree μ a j * w) : A.Holds W w μ.1 :=
  ⟨fun a j => e a j ▸ le_add_of_nonneg_right (by positivity), same_of_degree μ p q e⟩

variable (σ K) {κ : Type} [Fintype κ] (ρ : κ → Fin 2 → ℕ+)

theorem exists_netSize : ∃ k, ∀ w > 0, ∃ q : Fin k → σ → _, IsNet (canonicalPowerProduct₂ κ (ρ · ·)).1 w q := (wide_canons (ρ · · |>.2)).exists_isNet σ

def netSize : ℕ := (exists_netSize σ ρ).choose

variable {σ}

structure FrameNet where
  R : Roots K κ
  A : ℕ → R.At
  length : ℕ
  w : ℝ
  pos : 0 < w
  w_eq {a} : a ≤ length → ∀ i j, (A a).w i j = (A 0).w i j + a * ρ i j * w

variable {K ρ}

namespace FrameNet
variable (B : FrameNet K ρ) {a : ℕ}

abbrev frame (a : ℕ) (i : κ) : Frame K 𝔾 Lam.Point := (B.A a).frame i

abbrev sites : Set Site := ⋃ i, B.R.sites i

theorem frame_mem (a i) : B.frame a i ∈ frames K := SteinbergForms.Lam.Framing.frame_mem _
theorem countable : B.sites.Countable := Set.countable_iUnion B.R.countable
theorem unit_eq (a i) : (B.frame a i).unit = (B.frame 0 i).unit := rfl
theorem sites_le (a i) : (B.frame a i).sites ⊆ B.R.sites i := (B.A a).subset i

theorem width_eq (l : a ≤ B.length) (i j) : (B.frame a i).width j = (B.frame 0 i).width j + a * ρ i j * (rate * B.w) := by
  simp only [SteinbergForms.Lam.Framing.frame_width, Pi.smul_apply, smul_eq_mul, B.w_eq l]; ring

def net : Fin (netSize σ ρ) → σ → (κ → LeafGroup) → (κ → Hs₂) → Cl := ((exists_netSize σ ρ).choose_spec B.w B.pos).choose

theorem isNet : IsNet (canonicalPowerProduct₂ κ (ρ · ·)).1 B.w B.net := ((exists_netSize σ ρ).choose_spec B.w B.pos).choose_spec

theorem same (l : a < B.length) : (B.A (a + 1)).cocycle.Same ((B.A a).cocycle * (canonicalPowerProduct₂ κ (ρ · ·)).1.cocycle B.w) :=
  same_of_degree _ (fun _ j => ((B.A a).pos _ j).le) B.pos.le fun _ j => by rw [B.w_eq l, B.w_eq l.le]; simp; ring

variable [DecidableEq κ]

theorem net_maps (l : a < B.length) (c) : (B.A a).Maps (B.A (a + 1)) (B.net c) :=
  .of_isSect (B.isNet.power c).1 (.trans (fun _ => .of_forall fun _ => by ext; simp) (B.same l))

def op (a : ℕ) (c : Fin (netSize σ ρ)) : K.Map Unit Unit := if a < B.length then ((B.A a).op (B.A (a + 1)) (B.net c)).val else 0

theorem on_op (a c) : On B.sites (B.op a c).graph := by
  unfold op; split; exacts [Roots.At.on_op (B.isNet.power c).1.1, show (0 : Bop K).On B.sites from .zero]

theorem image_le (a c X i) : (B.op a c).image X ≤ (B.frame (a + 1) i).space := by
  unfold op; split; exacts [(B.net_maps ‹_› c).image_le X i, by simp]

theorem image_K_le (a c i x ψ) : (B.op a c).image ((B.frame a i).K x ψ) ≤ (B.frame (a + 1) i).K x ψ := by
  unfold op; split; exacts [(B.net_maps ‹_› c).image_K_le i x ψ, by simp]

theorem op_comm (a c d) : (B.op (a + 1) c).comp (B.op a d) = (B.op (a + 1) d).comp (B.op a c) := by
  by_cases l : a + 1 < B.length
  · have k := Nat.lt_of_succ_lt l
    simp only [op, l, k, ite_true]
    change Bop.val (_ * _) = Bop.val (_ * _)
    rw [(B.net_maps k d).op_mul (B.isNet.power c).1.1, (B.net_maps k c).op_mul (B.isNet.power d).1.1, mul_comm]
  · simp [op, l]

end FrameNet

theorem exists_frameNet_disjoint (L : Label K Hs₂ Γ LeafGroup) {w : κ → Width} {d : ℝ} (k) (p : ∀ i, (w i).Pos) (q : 0 < d) (c : S.Countable) :
    ∃ B : FrameNet K ρ, (∀ i, (B.frame 0 i).width = w i) ∧ rate * B.w = d ∧ B.length = k ∧ Disjoint B.sites S := by
  have r := rate_pos
  obtain ⟨R, s, h⟩ := exists_roots L κ ((Set.finite_Iic k).image2 (fun (a : ℕ) i j => (w i j + a * ρ i j * d) / rate) Set.finite_univ) c
  choose A e using fun a : ℕ => h (fun i j => (w i j + (a ⊓ k : ℕ) * ρ i j * d) / rate) (fun i j => by have := p i j; positivity)
    fun i => ⟨_, min_le_right a k, i, trivial, rfl⟩
  exact ⟨⟨R, A, k, d / rate, by positivity, fun l i j => by simp only [e, inf_eq_left.2 l]; simp; ring⟩, fun _ => by ext; simp [e]; field,
    mul_div_cancel₀ _ r.ne', rfl, Set.disjoint_iUnion_left.2 fun i => (s i).symm⟩

end SteinbergForms.Minors
