import Gln.GaussianModel.RankTwo.Leaf.Heights.Defs

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem excess_finsetInf_le_sum₅ (a : α) (s : Finset β) (b : β → α) : exc a (s.inf b) ≤ ∑ i ∈ s, exc a (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons i s n ih => rw [inf_cons, sum_cons]; linarith [excess_inf_le₂ a (b i) (s.inf b)]

theorem excess_inf_eq_add (a b c : α) : exc a (b ⊓ c) = exc a b + exc (a ⊓ b) c := by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc]

theorem excess_sup_eq_add (a b c : α) : exc (a ⊔ b) c = exc b c + exc a (b ⊔ c) := by simp [exc, sup_assoc]

theorem sum_excess_sub_anti (a : α) (s : Finset β) {b c : β → α} (l : ∀ i, b i ≤ c i) :
    ∑ i ∈ s, exc a (c i) - exc a (s.inf c) ≤ ∑ i ∈ s, exc a (b i) - exc a (s.inf b) := by
  have e {b c : α} (l : b ≤ c) : exc (a ⊓ c) b = exc a b - exc a c := by rw [eq_sub_iff_add_eq', ← excess_inf_eq_add, inf_eq_right.2 l]
  have := (excess_finsetInf_le_sum₅ (a ⊓ s.inf c) s b).trans (sum_le_sum fun i m => excess_mono₃ (inf_le_inf_left a (inf_le m)) le_rfl)
  simp only [e (l _), e (inf_mono_fun fun i _ => l i), sum_sub_distrib] at this
  linarith

end

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A : Pt → F.Sub ι} {T : Pt → F.Sub Unit} {d : ℕ}
  {δ δ' η : ℝ} {S : Set Site}

theorem arc_add (s t) : arc d (s + t) = arc d s + arc d t := by simp [arc, Angle.spot_add]
@[simp] theorem arc_zero : arc d 0 = 0 := by simp [arc]
@[simp] theorem arc_snd (s) : (arc d s).2 = 0 := rfl

theorem arc_mod (i : ℕ) : arc d (i % d : ℕ) = arc d i := by simp only [arc, Angle.spot_mod]

theorem sum_spot_add (f : Angle → ℝ) (i : ℕ) : ∑ j ∈ range d, f (Angle.spot d i + Angle.spot d j) = ∑ j ∈ range d, f (Angle.spot d j) := by
  induction i with
  | zero => simp
  | succ i h =>
    have := sum_range_sub (fun j => f (Angle.spot d i + Angle.spot d j)) d
    simpa [Angle.spot_add, sub_eq_zero, h, add_assoc, add_comm (Angle.spot d 1)] using this

theorem mem_around {i θ} : i ∈ around d θ ↔ i < d ∧ ‖θ - Angle.spot d i‖ ≤ 3 * Angle.mesh d := by simp [around]
theorem around_subset (θ) : around d θ ⊆ range d := filter_subset ..

theorem index_mem_around (p : 0 < d) {θ φ : Angle} (l : ‖φ - θ‖ ≤ 2 * Angle.mesh d) : Angle.index d φ ∈ around d θ :=
  mem_around.2 ⟨Angle.index_lt p _, by grw [norm_sub_le_norm_sub_add_norm_sub _ φ, norm_sub_rev, l, Angle.norm_sub_spot p]; linarith⟩

theorem finsetInf_const_sup_pow {β : Type*} {X : F.Sub ι} {Q : β → F.Sub Unit} (k : ∀ i, Indep X (Q i)) (s : Finset β) :
    (s.inf fun i => X ⊔ (Q i).pow ι) = X ⊔ (s.inf Q).pow ι ∧ Indep X (s.inf Q) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp [show (⊤ : F.Sub Unit).pow ι = ⊤ by ext; simp], Indep.top_left.symm⟩
  | cons a s _ ih =>
    rw [inf_cons, inf_cons, ih.1]
    refine ⟨(eq_of_le_of_rk_le (by rw [pow_inf]; exact sup_inf_le) ?_).symm, (k a).inf_right ih.2⟩
    have := rk_sup_add_inf (X ⊔ (Q a).pow ι) (X ⊔ (s.inf Q).pow ι)
    rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow ((k a).sup_right ih.2), rk_sup_pow (k a), rk_sup_pow ih.2] at this
    rw [rk_sup_pow ((k a).inf_right ih.2)]
    linear_combination this - (Nat.card ι - rk X) * rk_sup_add_inf (Q a) (s.inf Q)

theorem eventually_rotate {p : Pt → Prop} (h : ∀ᶠ z in generic, p z) : ∀ᶠ z in generic, ∀ w : Pt, w.2 = 0 → p (z + w) :=
  eventually_generic.2 ((eventually_generic.1 h).mono fun _ h _ ⟨_, _⟩ e => by subst e; simpa using h _)

theorem direct_le (p : 0 < d) (z) (i : ℕ) : direct d T A z ≤ A (z + arc d i) ⊔ (T (z + arc d i)).pow ι :=
  arc_mod i ▸ inf_le (f := fun i : ℕ => A (z + arc d i) ⊔ (T (z + arc d i)).pow ι) (mem_range.2 (Nat.mod_lt i p))

theorem on_direct (a : ∀ z, On S (A z)) (t : ∀ z, On S (T z)) (z) : On S (direct d T A z) := by unfold direct; in_class

@[fun_prop] protected theorem Functions.Fn.direct (t : 𝓕.Fn T) (a : 𝓕.Fn A) : 𝓕.Fn (direct d T A) := .finsetInf fun _ => (a.add _).sup (t.add _).pow

theorem Functions.Fn.eventually_arc (a : 𝓕.Fn A) (p : 0 < η) (c : ℝ := 3) :
    ∀ᶠ d in atTop, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ c * Angle.mesh d → dist (A (z + (θ, 0))) (A z) ≤ η := by
  obtain ⟨δ, q, h⟩ := 𝓕.continuous a.choose_spec η p
  filter_upwards [(Angle.tendsto_mesh.const_mul c).eventually_le_const (u := δ) (by simpa)] with d l
  exact h.mono fun z h θ m => h _ (m.trans l)

namespace IsLabel
variable (h : IsLabel 𝓕 d δ T)
include h

theorem nonneg : 0 ≤ δ := 𝓕.nonneg h.size
theorem fn : 𝓕.Fn T := h.size.fn

theorem mono (l : δ ≤ δ') : IsLabel 𝓕 d δ' T :=
  ⟨h.pos, 𝓕.mono h.size l, h.rk_near.mono fun _ => l.trans', h.exhausts.mono fun _ => l.trans', h.covers.mono fun _ h I m θ => by grw [h I m, l]⟩

protected theorem perm (g) : IsLabel 𝓕 d δ fun z => GaussianFoundations.perm g (T z) :=
  ⟨h.pos, 𝓕.perm g h.size, by simpa using h.rk_near, by simpa only [← Hom.map_finsetInf, Emb.rk_eq] using h.exhausts,
    by simpa only [← Hom.map_finsetInf, Emb.excess_hom_eq] using h.covers⟩

theorem between : ∀ᶠ z in generic, ∀ θ, exc ((around d θ).inf fun i => T (z + arc d i)) (T (z + (θ, 0))) ≤ δ := h.covers.mono fun z c θ => by
  grw [c _ (around_subset θ), Set.eq_empty_of_forall_notMem (s := {φ | Angle.index d (φ - θ) = 0 ∧ Angle.index d φ ∉ around d θ}) fun φ m => m.2 (index_mem_around h.pos ?_)]
  · simp
  have := Angle.norm_sub_spot h.pos (φ - θ)
  rw [m.1] at this; simp at this; linarith [Angle.mesh_pos d]

theorem corank_near : |corank T - 1 / d| ≤ δ := le_of_tendsto ((h.fn.tendsto.const_sub 1).sub_const _).abs h.rk_near

theorem abs_excess_directImage_sub_mean_le (t : ∀ z, On S (T z)) (a : ∀ z, On Sᶜ (A z)) : ∀ᶠ z in generic, ∀ Y, On Sᶜ Y →
    |exc Y (direct d T A z) - (∑ i ∈ range d, exc Y (A (z + arc d i))) / d| ≤ 3 * Nat.card ι * (d * δ) := by
  filter_upwards [eventually_rotate h.rk_near, h.exhausts] with z r x Y y
  have p : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h.pos
  have n := h.nonneg
  have e w : exc Y (A w ⊔ (T w).pow ι) = exc Y (A w) * (1 - rk (T w)) := by
    rw [← excess_sup_pow₂ (On.indep_compl (t w) y).symm (On.indep_compl (t w) (a w)).symm]; rw [exc, exc, ← sup_sup_distrib_right, sup_assoc]
  have up := excess_finsetInf_le_sum₅ Y (range d) fun i => A (z + arc d i) ⊔ (T (z + arc d i)).pow ι
  have lo := sum_excess_sub_anti Y (range d) fun i : ℕ => le_sup_right (a := A (z + arc d i)) (b := (T (z + arc d i)).pow ι)
  rw [← pow_finsetInf, exc_pow_eq_rk_mul_one_sub (On.indep_compl (Class.finsetInf _ fun _ _ => t _) y).symm] at lo
  simp only [e, exc_pow_eq_rk_mul_one_sub (On.indep_compl (t _) y).symm, ← mul_sum, ← mul_sub] at up lo
  have s₁ : ∑ i ∈ range d, (1 - rk (T (z + arc d i))) ≤ 1 + d * δ :=
    (sum_le_card_nsmul _ _ (1 / d + δ) fun i _ => by linarith [le_of_abs_le (r (arc d i) rfl)]).trans (by simp [mul_add, h.pos.ne'])
  have s₂ : |∑ i ∈ range d, exc Y (A (z + arc d i)) * (1 - rk (T (z + arc d i))) - (∑ i ∈ range d, exc Y (A (z + arc d i))) / d| ≤ d * (Nat.card ι * δ) := by
    rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (Nat.card ι * δ) fun i _ => ?_).trans (by simp))
    rw [div_eq_mul_one_div, ← mul_sub, abs_mul, abs_of_nonneg (exc_nonneg ..)]
    exact mul_le_mul ((excess_le_rk₂ ..).trans (rk_le_card _)) (r _ rfl) (abs_nonneg _) (by simp)
  replace lo := lo.trans ((mul_le_mul_of_nonneg_left (show _ ≤ 2 * (d * δ) by nlinarith) (rk_nonneg Y)).trans
    (mul_le_mul_of_nonneg_right (rk_le_card Y) (by positivity)))
  have : 0 ≤ Nat.card ι * (d * δ) := by positivity
  rw [abs_le] at s₂ ⊢; unfold direct
  constructor <;> linarith

theorem excess_directImage_sup_le (i : ∀ z w, Indep (A z) (T w)) (c : ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ 3 * Angle.mesh d → dist (A (z + (θ, 0))) (A z) ≤ η) :
    ∀ᶠ z in generic, ∀ w : Pt, w.2 = 0 → exc (direct d T A z) (A (z + w) ⊔ (T (z + w)).pow ι) ≤ Nat.card ι * δ + overlap * η * (1 / d + δ) := by
  filter_upwards [eventually_rotate c, eventually_rotate h.rk_near, h.between] with z c r b ⟨θ, _⟩ e
  subst e; specialize c (θ, 0) rfl
  have p : 0 ≤ η := dist_nonneg.trans (c 0 (by simpa using (Angle.mesh_pos d).le))
  have := h.nonneg
  refine (excess_triangle₄ _ ((around d θ).inf fun j => A (z + (θ, 0)) ⊔ (T (z + arc d j)).pow ι) _).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))
  · rw [(finsetInf_const_sup_pow (fun _ => i _ _) _).1]
    exact (excess_sup_sup ..).trans (by simp; gcongr; exact b θ)
  refine (excess_finsetInf_le_sum₅ ..).trans ((sum_le_card_nsmul _ _ (η * (1 / d + δ)) fun j m => ?_).trans (by grw [nsmul_eq_mul, card_around, mul_assoc]))
  grw [direct_le h.pos z j, excess_sup_pow₂ (i _ _) (i _ _)]
  refine mul_le_mul ((excess_le_dist₂ ..).trans ?_) (by linarith [le_of_abs_le (r (arc d j) rfl)]) (sub_nonneg.2 (rk_le_one _)) p
  simpa [arc, add_assoc] using c (Angle.spot d j - θ) (norm_sub_rev θ _ ▸ (mem_around.1 m).2)

theorem dist_direct (i : ∀ z w, Indep (A z) (T w)) (c : ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ 3 * Angle.mesh d → dist (A (z + (θ, 0))) (A z) ≤ η) :
    ∀ᶠ z in generic, ∀ w : Pt, w.2 = 0 → dist (direct d T A z) (direct d T A (z + w)) ≤ 2 * d * (Nat.card ι * δ + overlap * η * (1 / d + δ)) := by
  have : ∀ᶠ z in generic, ∀ w : Pt, w.2 = 0 → exc (direct d T A z) (direct d T A (z + w)) ≤ #(range d) • (Nat.card ι * δ + overlap * η * (1 / d + δ)) :=
    (h.excess_directImage_sup_le i c).mono fun z h w e => (excess_finsetInf_le_sum₅ ..).trans (sum_le_card_nsmul _ _ _ fun j _ => by rw [add_assoc]; exact h _ (by simpa))
  filter_upwards [this, eventually_rotate this] with z a b w e
  specialize a w e; specialize b w e (-w) (by simpa)
  simp only [add_neg_cancel_right, card_range, nsmul_eq_mul] at a b
  rw [dist_eq_excess_add_excess]; linarith

end IsLabel

theorem exists_label [LabelClaim] [Complete F] [IsRich F] (𝓕 : Functions 𝒜) (p : 0 < d) (q : 0 < δ) (c : S.Countable) :
    ∃ T, IsLabel 𝓕 d δ T ∧ ∃ R : Set Site, R.Countable ∧ Disjoint S R ∧ ∀ z, On R (T z) := by
  obtain ⟨T, -, h⟩ := LabelClaim.out 𝓕.gradedSizeData p q
  obtain ⟨R, r, o⟩ := h.fn.exists_on
  obtain ⟨g, e⟩ := Site.exists_disjoint r c
  exact ⟨_, h.perm g, _, r.image g, e, fun z => On.image (o z) g⟩

end RankTwoForms.Leaf
