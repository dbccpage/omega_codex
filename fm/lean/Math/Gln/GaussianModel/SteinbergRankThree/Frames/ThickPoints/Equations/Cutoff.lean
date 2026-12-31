import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Sums
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

namespace Equations
variable {X : Type*} [TopologicalSpace X] {F : Set (X → ℝ)} {s s' t t' : Set X}

structure IsStone (F : Set (X → ℝ)) : Prop where
  continuous {f} : f ∈ F → Continuous f
  bounds {f} : f ∈ F → ∀ x, 0 ≤ f x ∧ f x ≤ 1
  zero : 0 ∈ F
  one : 1 ∈ F
  and {f g} : f ∈ F → g ∈ F → (fun x => f x * g x) ∈ F
  or {f g} : f ∈ F → g ∈ F → (fun x => 1 - (1 - f x) * (1 - g x)) ∈ F

def Parts (F : Set (X → ℝ)) (s t : Set X) (ε : ℝ) : Prop := ∃ f ∈ F, (∀ x ∈ s, f x ≤ ε) ∧ ∀ x ∈ t, 1 - ε ≤ f x

omit [TopologicalSpace X] in
theorem Parts.mono {ε δ} (h : Parts F s t ε) (a : s' ⊆ s) (b : t' ⊆ t) (l : ε ≤ δ) : Parts F s' t' δ :=
  have ⟨f, m, p, q⟩ := h; ⟨f, m, fun x i => (p x (a i)).trans l, fun x i => by linarith [q x (b i)]⟩

namespace IsStone
variable (h : IsStone F)
include h

theorem union_left {ε δ} (a : Parts F s t ε) (b : Parts F s' t δ) (e : 0 ≤ ε) (d : 0 ≤ δ) : Parts F (s ∪ s') t (ε + δ) := by
  obtain ⟨⟨f, m, a, a'⟩, g, n, b, b'⟩ := And.intro a b
  refine ⟨_, h.and m n, fun x i => ?_, fun x i => ?_⟩ <;> obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (h.bounds m x) (h.bounds n x)
  · exact i.elim (fun i => by nlinarith [a x i]) fun i => by nlinarith [b x i]
  · nlinarith [a' x i, b' x i]

theorem union_right {ε δ} (a : Parts F s t ε) (b : Parts F s t' δ) (e : 0 ≤ ε) (d : 0 ≤ δ) : Parts F s (t ∪ t') (ε + δ) := by
  obtain ⟨⟨f, m, a, a'⟩, g, n, b, b'⟩ := And.intro a b
  refine ⟨_, h.or m n, fun x i => ?_, fun x i => ?_⟩ <;> obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (h.bounds m x) (h.bounds n x)
  · nlinarith [a x i, b x i]
  · exact i.elim (fun i => by nlinarith [a' x i]) fun i => by nlinarith [b' x i]

theorem amplify (a : Parts F s t (1 / 8)) : ∀ ε > 0, Parts F s t ε := by
  have step {ε} (p : 0 ≤ ε) (l : ε ≤ 1 / 8) : Parts F s t ε → Parts F s t (ε * (1 / 2)) := by
    refine fun ⟨f, m, a, b⟩ => ⟨_, h.or (h.and m m) (h.and m m), fun x i => ?_, fun x i => ?_⟩ <;> obtain ⟨u, v⟩ := h.bounds m x
    · nlinarith [mul_self_le_mul_self u (a x i), mul_self_nonneg (f x * f x)]
    · nlinarith [mul_self_le_mul_self (a := 1 - f x * f x) (b := 2 * ε) (by nlinarith) (by nlinarith [b x i])]
  have k (n : ℕ) : Parts F s t (1 / 8 * (1 / 2) ^ n) := by
    induction n with
    | zero => simpa using a
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact step (by positivity) (mul_le_of_le_one_right (by simp) (pow_le_one₀ (by simp) (by norm_num))) ih
  intro ε e
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one e one_half_lt_one
  exact (k n).mono le_rfl le_rfl (by linarith)

theorem parts (c : IsCompact s) (c' : IsCompact t) (k : ∀ x ∈ s, ∀ y ∈ t, ∃ f ∈ F, f x = 0 ∧ 0 < f y) : ∀ ε > 0, Parts F s t ε := by
  refine c.induction_on (p := fun s => ∀ ε > 0, Parts F s t ε) (fun ε e => ⟨1, h.one, by simp, by simp [e.le]⟩)
    (fun _ _ l a ε e => (a ε e).mono l le_rfl le_rfl)
    (fun _ _ a b ε e => have e := half_pos e; add_halves ε ▸ h.union_left (a _ e) (b _ e) e.le e.le) fun x i => ?_
  refine c'.induction_on (p := fun t => ∃ U ∈ 𝓝[s] x, ∀ ε > 0, Parts F U t ε) ⟨_, univ_mem, fun ε e => ⟨0, h.zero, by simp [e.le], by simp⟩⟩
    (fun _ _ l ⟨U, u, a⟩ => ⟨U, u, fun ε e => (a ε e).mono le_rfl l le_rfl⟩) (fun _ _ ⟨U, u, a⟩ ⟨V, v, b⟩ => ⟨_, inter_mem u v, fun ε e => ?_⟩) fun y j => ?_
  · have e := half_pos e
    exact add_halves ε ▸ h.union_right ((a _ e).mono inf_le_left le_rfl le_rfl) ((b _ e).mono inf_le_right le_rfl le_rfl) e.le e.le
  obtain ⟨f, m, a, b⟩ := k x i y j
  have p (n : ℕ) : (fun x => 1 - (1 - f x) ^ n) ∈ F := by
    induction n with
    | zero => simpa [Pi.zero_def] using h.zero
    | succ n ih => simpa [pow_succ] using h.or ih m
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (x := 1 / 8) (by norm_num) (sub_lt_self 1 b)
  have o := h.continuous (p n)
  exact ⟨_, nhdsWithin_le_nhds ((o.tendsto y).eventually_const_le (u := 1 - 1 / 8) (by linarith)), _,
    nhdsWithin_le_nhds ((o.tendsto x).eventually_le_const (u := 1 / 8) (by simp [a])), h.amplify ⟨_, p n, fun _ => id, fun _ => id⟩⟩

end IsStone

theorem excess_top_perm {Ω : Lin} [Tensor Ω] (π) (A : Ω.Sub Unit) : exc ⊤ (perm π A) = exc ⊤ A := by simp [exc]

end Equations

namespace Surface.Var
open Equations Jets
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E E' : Profile G} {Y A : Ω.Sub Unit} {ε c : ℝ}

def Symmetries.weights (R : v.Symmetries Φ) : Set (G → ℝ) :=
  {f | ∃ Y A : Ω.Sub Unit, R.field Y ∧ R.field A ∧ 0 < exc ⊤ A ∧ ∀ u, exc Y (v.act u A) = f u * exc ⊤ A}

theorem excess_top_act (a : v.field A) (u) : exc ⊤ (v.act u A) = exc ⊤ A := by
  rw [← (v.act u).exc_apply_apply (Class.top _) a, v.act_const u (Class.top _)]

theorem Symmetries.isStone (R : v.Symmetries Φ) : IsStone R.weights := by
  have k {f g} : f ∈ R.weights → g ∈ R.weights → (fun x => f x * g x) ∈ R.weights ∧ (fun x => 1 - (1 - f x) * (1 - g x)) ∈ R.weights := by
    rintro ⟨Y, A, y, a, p, e⟩ ⟨Y', A', y', a', p', e'⟩
    obtain ⟨Z, z, oY, oA⟩ := Sys.exists_sites Y A
    obtain ⟨π, oY', oA'⟩ := exists_copy Y' A' z
    replace e' (u) : exc (perm π Y') (v.act u (perm π A')) = g u * exc ⊤ (perm π A') := by
      simpa [excess_top_perm, PartialFieldEmb.map_perm _ π (R.field_le a')] using e' u
    replace p' : 0 < exc ⊤ (perm π A') := by rwa [excess_top_perm]
    replace y' := R.field.perm_mem π y'
    replace a' := R.field.perm_mem π a'
    generalize perm π Y' = Y' at *
    generalize perm π A' = A' at *
    have r := excess_top_sum_eq_mul oA oA'
    have b := R.field_le a
    have b' := R.field_le a'
    refine ⟨⟨Y ⊓ Y', A ⊔ A', Class.inf _ y y', Class.sup _ a a', r ▸ mul_pos p p', fun u => ?_⟩,
      Y ⊔ Y', A ⊔ A', Class.sup _ y y', Class.sup _ a a', r ▸ mul_pos p p', fun u => ?_⟩
    · rw [(v.act u).map_sup b b', excess_inf_sup_of_on_compl₂ oY ((v.act u).on b oA) oY' ((v.act u).on b' oA'), e, e', r]; ring
    · have s := excess_top_sum_eq_mul (Class.sup _ oY ((v.act u).on b oA)) (Class.sup _ oY' ((v.act u).on b' oA'))
      rw [sup_sup_sup_comm, ← (v.act u).map_sup b b'] at s
      simp only [excess_sup_right_eq_sub₃ ⊤, top_sup_eq] at s
      rw [excess_top_act b, excess_top_act b', excess_top_act (Class.sup _ b b'), e, e', r] at s
      rw [r]; linarith
  refine ⟨fun {f} ⟨Y, A, _, a, p, e⟩ => ?_, fun {f} ⟨Y, A, _, a, p, e⟩ u => ⟨?_, ?_⟩, ⟨⊥, ⊥, Class.bot _, Class.bot _, by simp, by simp⟩,
    ⟨⊤, ⊥, Class.top _, Class.bot _, by simp, by simp⟩, fun a b => (k a b).1, fun a b => (k a b).2⟩
  · have := v.act.continuous (R.field_le a)
    exact (by fun_prop : Continuous fun u => exc Y (v.act u A) / exc ⊤ A).congr fun u => by rw [e, mul_div_cancel_right₀ _ p.ne']
  · exact nonneg_of_mul_nonneg_left (e u ▸ exc_nonneg ..) p
  · rw [← mul_le_iff_le_one_left p, ← e, ← excess_top_act (R.field_le a) u]; exact excess_mono₃ le_top le_rfl

theorem Symmetries.field_translate (R : v.Symmetries Φ) (a : R.field A) (u) : R.field (v.act u A) :=
  have ⟨φ, _, e⟩ := R.translate u; e a ▸ R.act.mem φ a

theorem Setting.parts (R : v.Setting Φ) {K K' : Set G} (c : IsCompact K) (c' : IsCompact K') (i : K ⊆ interior S.nhd) (i' : K' ⊆ interior S.nhd)
    (d : Disjoint K K') : ∀ ε > 0, Parts R.weights K K' ε := R.isStone.parts c c' fun u m u' m' => by
  obtain ⟨B, b, p⟩ := R.exists_act_ne (i m) (i' m') (d.ne_of_mem m m')
  have q : 0 < exc ⊤ B := excess_top_act (R.field_le b) u' ▸ p.trans_le (excess_mono₃ le_top le_rfl)
  exact ⟨fun x => exc (v.act u B) (v.act x B) / exc ⊤ B, ⟨_, B, R.field_translate b u, b, q, fun _ => (div_mul_cancel₀ _ q.ne').symm⟩, by simp, div_pos p q⟩

theorem acts_le_of_still (e : S.IsCell E) (y : v.field Y) (a : v.field A) {V : Set G} (n : V ∈ 𝓝 1)
    (s : ∀ α : Profile G, tsupport α ⊆ V → α.peak ≤ E.peak → v.acts α A A ≤ ε) (h : ∀ u ∈ tsupport E, exc Y (v.act u A) ≤ c) (p : 0 ≤ c + ε) :
    v.acts E Y A ≤ c + ε := by
  refine le_of_mul_le_mul_left (le_of_small (f := fun _ => E.area * v.acts E Y A) (g := fun η => E.area * (c + ε) + η * exc ⊤ A) fun η q => ?_) e.pos
  obtain ⟨n, ψ, g, t, k, l⟩ := exists_tiling E (p := fun g ψ => S.IsCell ψ ∧ (ψ.about g ≤ E → v.acts ψ (v.act g⁻¹ Y) A ≤ c + ε)) (fun g t _ => by
    have w : ∀ᶠ u in 𝓝 1, u * g ∈ tsupport E → g ∈ tsupport E := by
      by_cases m : g ∈ tsupport E
      · simp [m]
      exact (((continuous_mul_const g).tendsto' 1 g (one_mul g)).eventually_mem ((isClosed_tsupport E).compl_mem_nhds m)).mono fun _ a b => (a b).elim
    filter_upwards [plateau_support n, plateau_support w, plateau_support S.nhd_mem, plateau_ne_zero] with ψ u w i z
    refine ⟨⟨i, z⟩, fun l => ?_⟩
    obtain ⟨x, o⟩ := DFunLike.ne_iff.1 z
    have h := h g (w (subset_tsupport _ o) (Divisor.tsupport_subset l (subset_tsupport _ (by simpa using o))))
    rw [← (v.act g⁻¹).exc_apply_apply y (v.act.mem g a), v.act.inv_apply_apply g a] at h
    linarith [s ψ u (by simpa using Divisor.peak_mono l), le_of_abs_le (v.abs_acts_sub_excess_le ⟨i, z⟩ a (v.act g⁻¹ Y))]) q
  have b := le_of_abs_le (t.abs_acts e (fun i => (k i).1) y a)
  have m := Finset.sum_le_sum (s := .univ) fun i _ => mul_le_mul_of_nonneg_left ((k i).2 (t.about_le i)) (ψ i).area_nonneg
  rw [← Finset.sum_mul] at m
  linarith [mul_le_mul_of_nonneg_right t.sum_le p, mul_le_mul_of_nonneg_right l (exc_nonneg ⊤ A)]

theorem Symmetries.excess_act_scaling (R : v.Symmetries Φ) (y : R.field Y) (a : R.field A) (φ u) :
    exc (R.act φ Y) (v.act ((R.scaling φ).aut u) (R.act φ A)) = exc Y (v.act u A) := by
  rw [← R.act_act φ u a, (R.act φ).exc_apply_apply y (R.field_translate a u)]

theorem Symmetries.excess_top_symmetry_act (R : v.Symmetries Φ) (a : R.field A) (φ) : exc ⊤ (R.act φ A) = exc ⊤ A := by
  simp [exc, PartialRankEmbedding.rk_eq _ a]

theorem Setting.exists_cutoff (R : v.Setting Φ) (i : tsupport E ⊆ interior S.nhd) (i' : tsupport E' ⊆ interior S.nhd)
    (d : Disjoint (tsupport E) (tsupport E')) (e : 0 < ε) : ∃ Y A : Ω.Sub Unit, R.field Y ∧ R.field A ∧ 0 < exc ⊤ A ∧
      (∀ φ, S.IsCell ((R.scaling φ).app E) → v.acts ((R.scaling φ).app E) (R.act φ Y) (R.act φ A) ≤ ε * exc ⊤ A) ∧
      (E' ≠ 0 → v.leaves E' Y A ≤ ε * exc ⊤ A) := by
  obtain ⟨f, ⟨Y, A, y, a, p, k⟩, l, l'⟩ := R.parts E.hasCompactSupport E'.hasCompactSupport i i' d _ (half_pos e)
  have q := mul_pos (half_pos e) p
  obtain ⟨θ, t, still⟩ := R.still a _ q
  obtain ⟨s, b⟩ := ((Real.tendsto_exp_atTop.const_mul_atTop t).eventually_ge_atTop E.peak).exists
  have y' := R.act.mem (R.Fr s) y
  have a' := R.act.mem (R.Fr s) a
  have w (u) := (R.excess_act_scaling y a (R.Fr s) u).trans (k u)
  simp only [R.aut_Fr] at w
  refine ⟨_, _, y', a', ?_⟩
  simp only [leaves, R.excess_top_symmetry_act a]
  refine ⟨p, fun φ c => ?_, fun z => ?_⟩
  · obtain ⟨V, n, still⟩ := still (R.Fr s * φ)
    rw [R.scale_Fr_mul, R.act.mul_apply _ _ a] at still
    refine (acts_le_of_still c (R.field_le (R.act.mem φ y')) (R.field_le (R.act.mem φ a')) n (fun α u h => still α u (h.trans ?_)) ?_
      (add_pos q q).le).trans_eq (by ring)
    · rw [Scaling.peak_app]; nlinarith [R.scale_pos φ]
    · rw [Scaling.tsupport_app]
      rintro _ ⟨u, m, rfl⟩
      rw [R.excess_act_scaling y' a', w]; exact mul_le_mul_of_nonneg_right (l u m) p.le
  · linarith [v.le_acts ⟨i'.trans interior_subset, z⟩ (R.field_le a') fun u m =>
      (mul_le_mul_of_nonneg_right (l' u (subset_tsupport _ m.ne')) p.le).trans (w u).ge]

end Surface.Var
end SteinbergRankThree
