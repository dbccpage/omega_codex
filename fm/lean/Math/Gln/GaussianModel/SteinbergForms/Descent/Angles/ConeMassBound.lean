import Gln.GaussianModel.SteinbergForms.Descent.Angles.FormLimits

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

universe u
variable {I : Type} [DecidableEq I] [Fintype I] {C : Type*} [Triangles C] (K : Conditions I C) {F G : Form I} {J : Finset I} {k : I} {γ t : ℝ}

def charge (F : Form I) (S : Finset I) (E : C) : (Finset I → ℂ) →+ ℂ :=
  .mk' (fun g => ∑ T, g T * ((F.on S).val T * (K.σ (.single T)).Z E)) (by simp [add_mul, sum_add_distrib])

theorem Z_eq_add (s : F.weight.IsStable) (s' : G.weight.IsStable) (c : G.coins = F.coins) {g : Finset I → ℂ}
    (e : ∀ T, (G.log T).exp = (1 + g T) * (F.log T).exp) (S E) : (K.at G S).Z E = (K.at F S).Z E + charge K F S E g := by
  simp only [at_Z K s, at_Z K s', charge, AddMonoidHom.mk'_apply, val_on, c, e, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def velocity (γ : ℝ) (k : I) (T : Finset I) : ℂ := Complex.I * (γ / if k ∈ T then bias γ else bias γ - 1)

theorem mass_delta_le (H : G.IsBlockProduct) (n : k ∉ G.coins) (p : 0 < γ) (l : 1 ≤ t) (e : G + plain {k} (fun _ => bias γ) = F) (S θ E) :
    γ * t * (K.at (G + delta {k}) S).mass E ≤ t ^ 2 * (K.at F S).mass E +
      (t ^ 2 - 1) * ((seen θ * charge K F S E (velocity γ k)).re - (seen θ * (K.at F S).Z E).re) := by
  have i {z : ℂ} (q : 0 < z.im) : 0 < (1 / 2 + γ * z).im := by simp [p, q]
  have h {z : ℂ} (q : 0 < z.im) := H.add (.plain {k} (i q)) (by simpa)
  have x {z : ℂ} (q : 0 < z.im) (T) : ((G + plain {k} fun _ => 1 / 2 + γ * z).log T).exp = (G.log T).exp * if k ∈ T then 1 / 2 + γ * z else 1 - (1 / 2 + γ * z) := by
    rw [add_log, Complex.exp_add, exp_plain fun _ _ => i q, prod_singleton]
  obtain ⟨a, b, P⟩ := exists_pencil (f := fun z => G + plain {k} fun _ => 1 / 2 + γ * z) (fun z q => (h q).good K) (fun _ => rfl)
    (fun T z q => by
      simp only [add_log, plain_log, sum_singleton]
      split <;> exact continuousAt_const.add (.clog (by fun_prop) (.inr (by simp [p.ne', q.ne']))))
    (fun T => ⟨(G.log T).exp / 2, (G.log T).exp * if k ∈ T then (γ : ℂ) else -γ, fun z q => by rw [x q]; split <;> ring⟩) S
  have o : 1 / 2 + γ * Complex.I = bias γ := by simp [bias, Complex.ext_iff]
  have one : 0 < Complex.I.im := one_pos
  have two : 0 < (Complex.I + Complex.I).im := by simp
  have z := Z_eq_add K (h one).stable (h two).stable rfl (g := velocity γ k) (fun T => by
    obtain ⟨_, _, _⟩ := ne_of_im (τ := bias γ) p
    rw [x one, x two, mul_add, ← add_assoc, o, velocity]; split <;> field) S E
  have z : a E = (K.at F S).Z E - charge K F S E (velocity γ k) := by rw [← e, ← o]; linear_combination P.Z_eq two E - 2 * P.Z_eq one E - z
  have u := P.mass_sub_le (norm_seen θ) l E
  rw [o, e, z, mul_sub (seen θ), Complex.sub_re] at u
  suffices γ * t * (K.at (G + delta {k}) S).mass E ≤ (K.at (G + plain {k} fun _ => 1 / 2 + γ * (t * Complex.I)) S).mass E by linarith
  have pt : 0 < t := by positivity
  refine le_of_tendsto (((H.tends.add (tends_delta k p) (by simpa)).mass K S E).const_mul _) ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 pt)] with r ⟨q, lt⟩
  have := P.min_mul_mass_le (inv_pos.2 q) pt E
  rw [min_eq_right (lt_inv_of_lt_inv₀ q lt).le, le_inv_mul_iff₀ q] at this
  rw [← add_assoc, at_add_const K (h (by simpa [-Complex.ofReal_inv])).stable, rot_mass]
  refine le_of_eq_of_le ?_ this
  simp only [← mul_assoc]; congr 1
  simp [exp_log (div_pos q p)]; field

theorem moves_plain_heavy (H : G.IsBlockProduct) (d : Disjoint G.coins J) (p : 0 < γ) (S) :
    Moves (K.at (G + plain J fun _ => bias γ) S) (K.at (G + heavy J (fun _ => bias γ) (fun _ => γ) Complex.I) S) (-(π / 2 + 1 / 2)) (π / 2 + 1 / 2) := by
  have ok (k) (_ : k ∈ J) : 0 < (bias γ).im ∧ 0 ≤ γ := ⟨p, p.le⟩
  have pos (t : ℝ) (q : 0 < t) : 0 < (0 + Complex.I / t).im := by simpa
  have T := tends_plain ok pos (by simp)
  rw [show (plain J fun _ => bias γ) + const (-Complex.I * Complex.I).log = plain J fun _ => bias γ by ext <;> simp] at T
  obtain ⟨t, m, q⟩ := (((H.tends.add T d).moves K (H.add (isHeavy_plain_const J p) d) S one_half_pos).and self_mem_nhdsWithin).exists
  rw [← add_assoc, at_add_const K (H.add (.heavy ok (pos t q)) d).stable] at m
  obtain ⟨_, _, P⟩ := (H.good K).pencil ok d S
  have l := norm_ratio_lt (y := Complex.I) (pos t q) one_pos
  obtain ⟨η, u, v, w⟩ := ((eventually_gt_nhds pi_div_two_pos).and ((continuous_sin.tendsto' _ _ sin_pi_div_two).eventually_const_lt l)).exists_lt
  have : (1 - ratio (0 + Complex.I / t) Complex.I).arg = 0 :=
    Complex.arg_eq_zero_iff.2 ⟨sub_nonneg.2 ((Complex.re_le_norm _).trans l.le), by simp [ratio, Complex.div_im]⟩
  exact ((m.trans (rot_moves _ _)).trans (P.moves (u := -η) (v := η) ⟨pos t q, one_pos, η, ⟨v, u⟩, w, by linarith, by linarith⟩)).mono
    (by rw [Complex.ofReal_im]; linarith) (by rw [Complex.ofReal_im]; linarith)

theorem Weak.sum_delta_le (H : Weak G) (d : Disjoint G.coins J) (p : 0 < γ) (S E) :
    ∑ k ∈ J, (K.at (G + plain (J.erase k) (fun _ => bias γ) + delta {k}) S).mass E ≤
      √(#J) / γ * (K.at (G + heavy J (fun _ => bias γ) (fun _ => γ) Complex.I) S).mass E := by
  have ok (k) (_ : k ∈ J) : 0 < (bias γ).im ∧ 0 ≤ γ := ⟨p, p.le⟩
  have top := IsBlockProduct.heavy (κ := Complex.I) ok one_pos
  wlog h : G.IsBlockProduct generalizing G with W
  · obtain ⟨f, H⟩ := H
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun k m => ?_) (((H.add top.tends d).mass K S E).const_mul _)
      (eventually_nhdsWithin_of_forall fun t r => W (H.heavy r).weak (by rwa [H.coins]) (H.heavy r))
    have z := H.add (isHeavy_plain_const (J.erase k) p).tends (d.mono_right (erase_subset ..))
    exact tendsto_mass (l := 𝓝[>] 0) K (eventually_nhdsWithin_of_forall fun t r => stable_on (stable_add (z.heavy r).stable (stable_delta _)
      (by simp [H.coins, disjoint_right.1 d m])) S) (tendsto_on (by simp [H.coins]) (fun T => (z.log T).add tendsto_const_nhds) S) E
  obtain rfl | ne := J.eq_empty_or_nonempty
  · simp
  have pN : (0 : ℝ) < #J := by simpa
  have z := Z_eq_add K (h.add (isHeavy_plain_const J p) d).stable (h.add top d).stable rfl (g := ∑ k ∈ J, velocity γ k) (fun T => by
    simp only [add_log, Complex.exp_add, exp_log_heavy_eq_mul (κ := Complex.I) ok one_pos, Finset.sum_apply, velocity, ← mul_sum]
    grind [Complex.I_sq]) S
  have := le_mass (φ := fun E => ∑ k ∈ J, γ * √(#J + 1) * (K.at (G + plain (J.erase k) (fun _ => bias γ) + delta {k}) S).mass E) (σ := K.at _ _)
    ((h.add (isHeavy_plain_const J p) d).good K S).cuts (moves_plain_heavy K h d p S) (by linarith [one_le_pi_div_two])
    (fun T => by rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => by grw [mass_le _ T, mul_add]) pN 0 (#J * (#J + 1)) (fun θ E => by
      refine (sum_le_sum fun k m => mass_delta_le K (F := G + plain J fun _ => bias γ) (h.add (isHeavy_plain_const (J.erase k) p) (d.mono_right (erase_subset ..)))
        (by simp [disjoint_right.1 d m]) p (by simp) (by ext <;> simp [m, add_assoc]) S θ E).trans ?_
      have n := ((K.at (G + plain J fun _ => bias γ) S).mass E - seen θ * (K.at (G + plain J fun _ => bias γ) S).Z E).re_le_norm
      rw [norm_sub_rev, Complex.sub_re, Complex.ofReal_re] at n
      rw [sq_sqrt (by positivity), z, mul_add (seen θ), Complex.add_re, map_sum, mul_sum, Complex.re_sum]
      simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      linear_combination (#J * (#J + 1)) * n) E
  rw [← mul_sum, ← le_div_iff₀' (by positivity), mul_div_right_comm] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg ..))
  rw [← div_sqrt (x := #J), div_div, mul_comm γ]; gcongr; linarith

theorem exists_mass_le_pow_mul_mass_plain (p : 0 < γ) : ∃ M ≥ 1, ∀ {I : Type} [DecidableEq I] [Fintype I] {C : Type u} [Triangles C] (K : Conditions I C) {G J}, Weak G →
    Disjoint G.coins J → ∀ S E, (K.at G S).mass E ≤ M ^ #J * (K.at (G + plain J fun _ => bias γ) S).mass E := by
  obtain ⟨M, _, l⟩ := exists_mass_le_mul_mass_insert.{u} (t := bias γ) (κ := Complex.I) ⟨p, le_rfl⟩ one_pos
  refine ⟨max M 1, le_max_right .., fun K G J ⟨f, H⟩ d S E => ?_⟩
  have := (K.at (G + plain J fun _ => bias γ) S).mass_nonneg E
  grw [← le_max_left]
  clear this
  refine le_of_tendsto_of_tendsto (H.mass K S E) (((H.add (isHeavy_plain_const J p).tends d).mass K S E).const_mul _) (eventually_nhdsWithin_of_forall fun t r => ?_)
  dsimp only
  induction J using Finset.induction with
  | empty => simp [show plain ∅ _ = 0 from rfl]
  | insert k J n ih =>
    grw [ih (d.mono_right (subset_insert ..)), card_insert_of_notMem n, pow_succ, mul_assoc]; gcongr
    simpa [plain_eq_heavy_zero_I] using l (τ := fun _ => bias γ) (a := 0) rfl rfl (fun _ _ => ⟨p, le_rfl⟩) ((H.heavy r).good K) (by rwa [H.coins]) n S E

theorem sum_mass_le {α : Type*} [Fintype α] {h : ℕ} {V : Fin h → Form I} {W : Fin h → α → Form I} (X : Fin h → Finset I)
    (v : ∀ b, Weak (V b) ∧ (V b).coins ⊆ X b) (w : ∀ b j, Weak (W b j) ∧ (W b j).coins ⊆ X b) (d : Pairwise fun a b => Disjoint (X a) (X b)) {M : ℝ} (p : 0 ≤ M)
    {S E} (l : ∀ b G, Weak G → Disjoint G.coins (X b) → ∑ j, (K.at (G + W b j) S).mass E ≤ M * (K.at (G + V b) S).mass E) (H : Weak G)
    (e : ∀ b, Disjoint G.coins (X b)) : ∑ f : Fin h → α, (K.at (G + ∑ b, W b (f b)) S).mass E ≤ M ^ h * (K.at (G + ∑ b, V b) S).mass E := by
  induction h generalizing G with
  | zero => simp
  | succ h ih =>
    have d' := d.comp_of_injective (Fin.succ_injective h)
    have o (b : Fin h) := d b.succ_ne_zero
    have := l 0 (G + ∑ b : Fin h, V b.succ) (H.add (.sum (fun _ => (v _).1) fun _ _ n => (d' n).mono (v _).2 (v _).2)
      (by simpa [disjoint_biUnion_right] using fun _ => (e _).mono_right (v _).2))
      (by simpa [disjoint_biUnion_left, e] using fun _ => (o _).mono_left (v _).2)
    grw [Fin.sum_univ_succ V, ← add_assoc, add_right_comm, pow_succ, mul_assoc, ← this, mul_sum, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine sum_le_sum fun j _ => ?_
    rw [add_right_comm]
    simpa [Fin.sum_univ_succ, add_assoc] using ih (X ·.succ) (fun _ => v _) (fun _ => w _) d' (fun _ => l _) (H.add (w 0 j).1 ((e 0).mono_right (w 0 j).2))
      fun b => disjoint_union_left.2 ⟨e _, (o b).symm.mono_left (w 0 j).2⟩

end SteinbergForms.Descent.Angle
