import Gln.GaussianModel.SteinbergForms.Descent.Angles.FormLimits

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

universe u
variable {I : Type} {C : Type u} [Triangles C] {h s n : ℕ} (c : (Fin h × Fin s) × Fin n ↪ I) (e : Fin h ↪ I) {γ η : ℝ}
  (P : Finset ((Fin h × Fin s) × Fin n)) (T : Finset (Fin h)) {κ : Fin h → ℂ}

@[fun_prop] theorem continuous_bias : Continuous bias := by unfold bias; simp only [Complex.mk_eq_add_mul_I]; fun_prop

@[simp] theorem bias_zero : bias 0 = 2⁻¹ := by simp [bias, Complex.ext_iff]

theorem coef_small (h d : ℕ) (p : 0 < η) : ∀ᶠ γ in 𝓝 0, ∀ (s n T) (R : Finset ((Fin h × Fin s) × Fin n)), #R ≤ d →
    |(coef γ T R).im| ≤ η ∧ (coef γ T R).re ≤ η := by
  let f (N : Fin (d + 1)) (m : Fin h → Fin (d + 1)) (T : Finset (Fin h)) (γ : ℝ) : ℂ :=
    N.1 * (bias γ).log + ∑ b, Complex.log (1 + Complex.I * γ * ((if b ∈ T then 0 else 1) + (m b).1 / bias γ))
  have c (N m T) : ContinuousAt (f N m T) 0 := .add (.const_mul (.clog (by fun_prop) (.inl (by simp))) _)
    (tendsto_finsetSum _ fun b _ => ContinuousAt.clog (by fun_prop (disch := simp)) (by simp))
  have key (N m T) : ∀ᶠ γ in 𝓝 0, |(f N m T γ).im| ≤ η ∧ (f N m T γ).re ≤ η := by
    refine .and ((Complex.continuous_im.continuousAt.comp (c N m T)).abs.eventually_le_const ?_)
      ((Complex.continuous_re.continuousAt.comp (c N m T)).eventually_le_const ?_) <;> simp [f, Complex.log_re, Complex.log_im, Complex.arg_inv, pi_ne_zero.symm, p]
    exact (neg_nonpos.2 (by positivity)).trans_lt p
  simp only [← eventually_all] at key
  refine key.mono fun γ H s n T R l => ?_
  simpa only [f, coef] using H ⟨#R, Nat.lt_succ_of_le l⟩ (fun b => ⟨#{k ∈ R | k.1.1 = b}, Nat.lt_succ_of_le ((card_filter_le ..).trans l)⟩) T

theorem sum_coef_empty : ∑ T, (-1) ^ (h - #T) * (coef (h := h) (s := s) (n := n) γ T ∅).exp = (-(γ * Complex.I)) ^ h := by
  convert Fin.sum_pow_mul_eq_add_pow (n := h) 1 (-1 * (1 + Complex.I * γ)) using 2 with T
  swap; · ring
  have : (1 + Complex.I * γ).log.exp = _ := Complex.exp_log (by simp [Complex.ext_iff])
  rw [mul_pow]
  simp [coef, Complex.exp_sum, apply_ite, prod_ite, this, filter_not, card_sdiff]

def part (b : Fin h) : Finset I := {k ∈ P | k.1.1 = b}.map c

theorem disjoint_part (Q) : Pairwise fun a b => Disjoint (part c P a) (part c Q b) := fun a b _ => by
  simp only [part, Finset.disjoint_map]; rw [disjoint_left]; grind

theorem part_subset (b) : part c P b ⊆ P.map c := map_subset_map.2 (filter_subset ..)

variable [DecidableEq I]

@[simp] theorem biUnion_part : univ.biUnion (part c P) = P.map c := by ext; simp only [part, mem_biUnion, Finset.mem_map, Finset.mem_filter]; aesop

theorem sum_plain {β : Type*} [Fintype β] {J : β → Finset I} (d : Pairwise fun a b => Disjoint (J a) (J b)) (τ) :
    ∑ b, plain (J b) τ = plain (univ.biUnion J) τ := by
  ext : 2 <;> simp [sum_biUnion (d.set_pairwise _)]

theorem sum_delta : ∑ b, delta {e b} = delta (univ.map e) := by
  ext : 2; simp [eq_comm]; simp only [sum_log, delta_log, sum_singleton, sum_map]

variable (γ) in
def blocks (κ : Fin h → ℂ) : Form I := ∑ b, heavy (part c P b) (fun _ => bias γ) (fun _ => γ) (κ b)

theorem vertex_eq : vertex c γ P T = blocks c γ P fun b => if b ∈ T then Complex.I else Complex.I - γ := rfl

@[simp] theorem blocks_coins : (blocks c γ P κ).coins = P.map c := by simp [blocks]

@[simp] theorem vertex_coins : (vertex c γ P T).coins = P.map c := blocks_coins ..

theorem isHeavy_blocks_of_im_pos (p : 0 < γ) (q : ∀ b, 0 < (κ b).im) : (blocks c γ P κ).IsBlockProduct :=
  .sum (fun b => .heavy (fun _ _ => ⟨p, p.le⟩) (q b)) (disjoint_part c P P)

theorem isHeavy_vertex_of_pos (p : 0 < γ) : (vertex c γ P T).IsBlockProduct := isHeavy_blocks_of_im_pos c P p fun _ => by split <;> simp

theorem wide_eq : wide c e γ P = ∑ b, extra (part c P b) (fun _ => bias γ) (fun _ => γ) (e b) γ := by
  ext : 2
  · rw [wide_coins, ← biUnion_part]; simp [-biUnion_part]; grind
  · simp only [wide_log, vertex, sum_log, delta_log, sum_map, extra_log, sum_add_distrib, mem_filter_univ, part]

section
variable (d : ∀ b k, e b ≠ c k)
include d

omit [DecidableEq I] in
theorem notMem_part (a b) : e a ∉ part c P b := by simp [part, (d _ _).symm]

theorem disjoint_extra : Pairwise fun a b => Disjoint (insert (e a) (part c P a)) (insert (e b) (part c P b)) := fun a b n => by
  simp [notMem_part c e P d, disjoint_part c P P n, n.symm]

end

theorem stable_wide (p : 0 < γ) (d : ∀ b k, e b ≠ c k) : (wide c e γ P).weight.IsStable := by
  rw [wide_eq]
  exact Weak.stable (.sum (fun b => ⟨_, tends_extra (fun _ _ => ⟨p, p.le⟩) p (notMem_part c e P d b b)⟩) (disjoint_extra c e P d))

theorem exists_rest (p : 0 < γ) (q : ∀ b, 0 < (κ b).im) (b) : ∃ G : Form I, G.IsBlockProduct ∧ G.coins ⊆ P.map c ∧ Disjoint G.coins (part c P b) ∧
    (∀ x, blocks c γ P (Function.update κ b x) = G + heavy (part c P b) (fun _ => bias γ) (fun _ => γ) x) ∧
      ∀ k, k.1.1 = b → blocks c γ (insert k P) κ = G + heavy (insert (c k) (part c P b)) (fun _ => bias γ) (fun _ => γ) (κ b) := by
  refine ⟨∑ b ∈ univ.erase b, heavy (part c P b) (fun _ => bias γ) (fun _ => γ) (κ b), .sum (fun b => .heavy (fun _ _ => ⟨p, p.le⟩) (q b)) (disjoint_part c P P),
    by simp [part_subset], by simpa [disjoint_biUnion_left] using fun _ n => disjoint_part c P P n, fun x => ?_, fun k e => ?_⟩ <;>
    rw [blocks, ← sum_erase_add _ _ (mem_univ b)] <;> refine congrArg₂ _ (sum_congr rfl fun a m => ?_) ?_
  · simp [ne_of_mem_erase m]
  · simp
  · simp [part, filter_insert, e, (ne_of_mem_erase m).symm]
  · simp [part, filter_insert, e]

theorem blocks_le [Fintype I] (K : Conditions I C) (p : 0 < γ) (q : ∀ b, 0 < (κ b).im) {G : Form I} (H : Weak G) (d : Disjoint G.coins (P.map c)) {S}
    (o : Disjoint S (P.map c)) : K.at (G + blocks c γ P κ) S ≤ ∑ R ∈ P.powerset,
      rot (#R * (bias γ).log + ∑ b, Complex.log (-Complex.I * (κ b - #{k ∈ R | k.1.1 = b} * (γ / bias γ)))) (K.at (G + delta (R.map c)) S) := by
  induction P using Finset.induction generalizing G κ with
  | empty =>
    rw [powerset_empty, sum_singleton, ← at_add_const K (H.add (weak_delta (.map c ∅)) d).stable]
    refine le_of_eq (congrArg (K.at · S) ?_); ext <;> simp [blocks, part]
  | insert k P nk ih =>
    obtain ⟨F, f, sub, dF, x, y⟩ := exists_rest c P p q k.1.1
    rw [map_insert, disjoint_insert_right] at d o
    have nP : c k ∉ P.map c := by simpa
    have sub' := part_subset c P k.1.1
    have l := (H.add f.weak (d.2.mono_right sub)).le_insert K (τ := fun _ => bias γ) (a := fun _ => γ) (fun _ _ => ⟨p, p.le⟩) (q k.1.1)
      (by simp [d.1, d.2.mono_right sub', dF, notMem_mono sub nP]) (notMem_mono sub' nP) o.1
    simp only [add_assoc G F, ← x, ← y k rfl, Function.update_eq_self] at l
    rw [sum_powerset_insert nk]
    refine l.trans (add_le_add (ih q H d.2 o.2) ?_)
    rw [add_right_comm]
    refine (rot_mono (ih (fun b => ?_) (H.add (weak_delta _) (by simp [d.1])) (by simp [d.2, nk]) o.2) _).trans_eq ?_
    · rw [Function.update_apply]; split; exacts [(im_face_pos (τ := bias γ) ⟨p, p.le⟩ (q _)).1, q b]
    refine (rot_sum ..).trans (sum_congr rfl fun R m => ?_)
    have nR := notMem_of_mem_powerset_of_notMem m nk
    rw [rot_rot, map_insert, delta_insert (by simpa), add_assoc, ← add_assoc (bias γ).log]
    congr 2
    · simp [nR]; ring
    refine sum_congr rfl fun b _ => ?_
    congr 2
    obtain rfl | ne := eq_or_ne b k.1.1
    · simp [filter_insert, nR]; ring
    · simp [filter_insert, ne, ne.symm]

theorem eventually_turns {f g : ℝ → ℂ} (c : ContinuousAt f 0) (d : ContinuousAt g 0) (x : f 0 = Complex.I) (y : g 0 = Complex.I) (l : ∀ γ > 0, 1 ≤ (f γ).im)
    (p : 0 < η) : ∀ᶠ γ in 𝓝[>] 0, Turns (f γ) (g γ) (-η) η := by
  obtain ⟨δ, q, T⟩ := exists_turns_small p
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(d.sub c).norm.eventually_lt_const (u := δ) (by simpa [x, y]),
    (Complex.continuous_im.continuousAt.comp d).eventually_const_lt (u := 0) (by simp [y])] with γ u v m using T _ _ (l γ m) v u

theorem moves_step (p : 0 < η) (small : 4 * η < π) : ∀ᶠ γ in 𝓝[>] 0, ∀ {I : Type} [DecidableEq I] [Fintype I] {C : Type u} [Triangles C] (K : Conditions I C) {h s n}
    (c : (Fin h × Fin s) × Fin n ↪ I) (P S),
    (∀ k ∉ P, Moves (K.at (vertex c γ (insert k P) univ) S) (K.at (vertex c γ P univ) S) (-(4 * η)) (4 * η)) ∧
      ∀ T, ∀ b ∉ T, Moves (K.at (vertex c γ P (insert b T)) S) (K.at (vertex c γ P T) S) (-η) η := by
  have arg {f : ℝ → ℂ} (c : Continuous f) (z : f 0 = 2⁻¹) : ∀ᶠ γ in 𝓝[>] 0, |(f γ).arg| < η / 2 := nhdsWithin_le_nhds <|
    ((Complex.continuousAt_arg (.inl (by simp [z]))).comp' c.continuousAt).abs.eventually_lt_const (by simpa [z, Complex.arg_inv, pi_ne_zero.symm])
  have lo (γ : ℝ) (p : 0 < γ) : 1 ≤ (Complex.I - γ / bias γ).im := by simpa using (im_div_nonpos (τ := bias γ) ⟨p, p.le⟩).1
  filter_upwards [self_mem_nhdsWithin, arg continuous_bias bias_zero, arg (f := (1 - bias ·)) (by fun_prop) (by norm_num),
    eventually_turns (g := fun γ => Complex.I - γ / (bias γ - 1)) (by fun_prop (disch := simp)) (by fun_prop (disch := norm_num)) (by simp) (by simp) lo p,
    eventually_turns (by fun_prop (disch := simp)) continuousAt_const (by simp) rfl lo p,
    eventually_turns (g := fun γ => Complex.I - γ) continuousAt_const (by fun_prop) rfl (by simp) (by simp) p] with γ (q : 0 < γ) u v T₁ T₂ T₃
  intro I _ _ C _ K h s n c P S
  have ok {J : Finset I} (k) (_ : k ∈ J) : 0 < (bias γ).im ∧ 0 ≤ γ := ⟨q, q.le⟩
  obtain ⟨_, _⟩ := abs_lt.1 u
  obtain ⟨_, _⟩ := abs_lt.1 v
  refine ⟨fun k nk => ?_, fun T b nb => ?_⟩
  · obtain ⟨G, H, sub, d, x, y⟩ := exists_rest c P (κ := fun _ => Complex.I) q (by simp) k.1.1
    obtain ⟨_, _, L⟩ := (H.good K).pencil ok d S
    have nP : c k ∉ P.map c := by simpa
    have x := x Complex.I
    rw [Function.update_eq_self] at x
    simp only [vertex_eq, mem_univ, ↓reduceIte, x, y k rfl]
    exact (((mass_le_mass_heavy_insert (x := -(2 * η)) (y := 2 * η) ok one_pos (H.good K) (by simp [d, notMem_mono sub nP]) (notMem_mono (part_subset ..) nP)
      (fun _ q => (H.add (.heavy ok q) d).good K) (T₁.mono (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) S).2.1.trans
        (rot_moves _ _)).trans (L.moves T₂)).mono (by rw [Complex.log_im]; linarith) (by rw [Complex.log_im]; linarith)
  · obtain ⟨G, H, -, d, x, -⟩ := exists_rest c P (κ := fun b => if b ∈ T then Complex.I else Complex.I - γ) q (fun _ => by split <;> simp) b
    obtain ⟨_, _, L⟩ := (H.good K).pencil ok d S
    have := L.moves T₃
    simp only [← x, vertex_eq] at this ⊢
    convert this <;> grind

end SteinbergForms.Descent.Angle
