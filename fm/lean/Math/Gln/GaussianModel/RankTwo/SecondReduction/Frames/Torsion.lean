import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Windows
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Polynomial Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {α κ κ' : Type} [Finite κ] [Finite κ']
  {𝒜 : Ordinary Q R K} {x : Row α 𝒜} {a m n ε σ : ℝ} {A : α → K.Sub Unit} {D : α →₀ ℝ} {Y Z : K.Mod Unit}

theorem act_smul_eq (f : K.Map κ κ') (M : K.Mod κ) (h : Apart Y M := by sites) (k : Apart Y (sub f.graph) := by sites) : f.act (Y • M) = Y • f.act M := by
  rw [act_eq_relImage f M, smul_relImage h k, ← act_eq_relImage, left_eq_inf, act_le_iff, ← Lax.map_pow, preact_sub,
    Anchored.preimage_pow (by sites), Hom.map_sup, Lax.map_pow]
  exact le_sup_of_le_right (smul_le_span_pow ..)

theorem len_jet (V : K.Sub κ) (h : Apart Z (sub V)) (w : ball 0 ≲ Z) (a) : len (ball a) (sub V ⊔ Z.pow κ) = len (ball a) Z * exc ⊤ V := by
  have s : span Z = ⊤ := by simpa using w.span_le
  have := len_smul_left (ball a) Z (lat ⊤ ⊔ sub V)
  rw [lat_sup_sub, smul_sup_eq (I := Z)] at this
  simp only [ball_smul, lat_top, Hom.map_sup, twist_ball, add_zero, twist_sub, smul_ball_eq, twist_zero, smul_sub_eq, s, Lin.Sub.pow_top, inf_top_eq] at this
  rwa [len_sup_of_le le_sup_right, sup_comm] at this

theorem excess_finsetSup_le_sum₃ {L : Lin} [Ranked L] (s : Finset α) (U : α → L.Sub κ) (V) : exc (s.sup U) V ≤ ∑ j ∈ s, exc (U j) V := by
  grw [← exc_finsetSup_le_sum, sup_const_le (s := s) (a := V)]

theorem integral_sub_shift_le {f : ℝ → ℝ} (h : Antitone f) (z : ∀ u, 0 ≤ f u) (p : 0 ≤ m) : ∫ u in 0..a, (f u - f (u + m)) ≤ m * f 0 := by
  have i (s t) : IntervalIntegrable f MeasureTheory.volume s t := h.intervalIntegrable
  rw [intervalIntegral.integral_sub (i ..) (Antitone.intervalIntegrable fun _ _ l => h (by gcongr)), intervalIntegral.integral_comp_add_right, zero_add,
    intervalIntegral.integral_interval_sub_interval_comm (i ..) (i ..) (i ..)]
  exact (sub_le_self _ (intervalIntegral.integral_nonneg (by linarith) fun u _ => z u)).trans
    ((intervalIntegral.integral_mono_on p (i ..) intervalIntegrable_const fun _ l => h l.1).trans (by simp))

variable (x) in
structure Scaled extends Uniformiser 𝒜 where
  c : α → Qbar
  pt (k i) : x.pt k i = val i * c k
  int (k) : Powers R (c k)
  distinct : Pairwise fun j k => Distinct R (c j) (c k)

namespace Scaled
variable (t : Scaled x)

variable (κ) in
abbrev zeros (D : α →₀ ℝ) (k : α) : K.Sub κ := (𝒜.rem κ (Q.root (t.c k) (D k))).ker

variable (κ) in
def natural (A : α → K.Sub Unit) (D : α →₀ ℝ) : K.Sub κ := D.support.inf fun k => t.zeros κ D k ⊔ (A k).pow κ

variable [PolyClosed R] [Q.Linear]

theorem on_zeros (z : 0 ≤ D) (k) : On 𝒜.sites (t.zeros κ D k) := (𝒜.on_oper (IsMonic.root (Q := Q) (t.int k) (z k)).rem).preimage (Class.bot _)

theorem rem_dilate (k) (z : 0 ≤ ε) : (𝒜.rem κ (Q.root (t.c k) ε)).comp (t.dilate κ) = (t.dilate κ).comp (𝒜.rem κ (x.root k ε)) := by
  have d (i) (p : Qbar[X]) : (p.comp (C (t.val i) * X)).degree ≤ p.degree := by simpa using Acts.degree_affine_le (t.val i) 0 p
  have q := IsMonic.root (Q := Q) (t.int k) z
  have q' := x.isMonic_root k z
  ext1 y
  rw [Lin.Map.comp_apply, Lin.Map.comp_apply, Uniformiser.dilate, 𝒜.oper_rem t.isOper q', Acts.rem, 𝒜.oper_oper q.rem t.isOper d]
  refine 𝒜.oper_ext fun i p => ?_
  refine (div_modByMonic_unique (C (t.val i) ^ Q.len ε i * (p /ₘ x.root k ε i).comp (C (t.val i) * X)) _ (q.monic i) ⟨?_, (d i _).trans_lt ?_⟩).2
  · simp only [modByMonic_eq_sub_mul_div, Row.root, Width.root, t.pt, sub_comp, mul_comp, pow_comp, X_comp, C_comp, C_mul, ← mul_sub, mul_pow]; ring
  · exact (degree_modByMonic_lt p (q'.monic i)).trans_eq (by simp only [Row.root, Width.root, degree_pow, degree_X_sub_C])

theorem relations_eq (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D) : x.relations κ A D = (t.dilate κ).preimage (t.natural κ A D) := by
  rw [natural, apply_inf_eq_inf_comp (t.dilate κ).preimage (t.dilate κ).preimage_inf (by simp)]
  refine inf_congr rfl fun k _ => ?_
  rw [Function.comp, ← Anchored.preimage_pow (f := 𝒜.rem κ _) ⟨_, 𝒜.on_oper (IsMonic.root (Q := Q) (t.int k) (z k)).rem, o k⟩, ← Lin.Map.preimage_comp,
    t.rem_dilate k (z k), Lin.Map.preimage_comp, Anchored.preimage_pow ⟨_, t.on_dilate, o k⟩, t.ker_dilate, bot_sup_eq, Acts.cond]

theorem le_len_lattice {Z : α → K.Mod Unit} {ℓ : α → ℝ} (o : ∀ k, Lies 𝒜.sitesᶜ (Z k)) (w : ∀ k, ball 0 ≲ Z k) (d : Thin ε D) (p : 0 ≤ σ)
    (fit : n ≤ Nat.card κ) (h : ∀ k, ∀ a ∈ Set.Icc 0 n, σ * (n - a) - ℓ k ≤ len (ball a) (Z k)) (s : Finset α) (l : ∑ k ∈ s, D k ≤ n) :
    σ * (∑ k ∈ s, D k) * (n - (∑ k ∈ s, D k + ε) / 2) - ∑ k ∈ s, D k * ℓ k ≤ len (t.lattice κ) (s.inf fun k => sub (t.zeros κ D k) ⊔ (Z k).pow κ) := by
  classical
  have b := t.lattice_le (κ := κ)
  have q (k) := IsMonic.root (Q := Q) (t.int k) (d k).1
  have v (k) : ball 0 ≲ sub (t.zeros κ D k) ⊔ (Z k).pow κ := by simpa using ((w k).pow (κ := κ)).trans_le le_sup_right
  induction s using Finset.induction with
  | empty => simp
  | insert k s m ih =>
    obtain ⟨W, deg, van, onto⟩ := exists_newton (𝒜 := 𝒜) (κ := κ) (fun k _ => q k) (fun i _ j _ ne => .root (t.int i) (t.int j) (t.distinct ne))
      (l.trans fit) (mem_insert_self k s)
    have z : 0 ≤ ∑ k ∈ s, D k := sum_nonneg fun k _ => (d k).1
    have u : ball 0 ≲ s.inf fun k => sub (t.zeros κ D k) ⊔ (Z k).pow κ := within_finsetInf_iff.2 fun k _ => v k
    have ⟨d0, d1⟩ := d k
    have v := v k
    simp only [sum_insert m] at l deg ⊢
    have ih := ih (by linarith)
    have h := h k _ ⟨add_nonneg d0 z, l⟩
    have i : twist (D k + ∑ k ∈ s, D k) (lat W) ≤ t.lattice κ ⊓ s.inf fun k => sub (t.zeros κ D k) ⊔ (Z k).pow κ :=
      le_inf (le_trans (by gcongr) (t.twist_polys_le (add_nonneg d0 z) (l.trans fit)))
        (Finset.le_inf fun j i => le_sup_of_le_left (twist_le_sub.2 (lat_le_sub_iff.2 (van j (mem_insert_of_mem i) (ne_of_mem_of_not_mem i m)))))
    have e := len_jet (t.zeros κ D k) (.symm ⟨_, lies_sub.2 (t.on_zeros (fun k => (d k).1) k), o k⟩) (w k) (D k + ∑ k ∈ s, D k)
    have r : exc ⊤ (t.zeros κ D k) = D k := by
      have := Ordinary.rk_cond (𝒜 := 𝒜) (κ := κ) (q k) (by linarith) (Class.bot _)
      simp_all [exc, Acts.cond]
    have onto := (twist (D k + ∑ k ∈ s, D k)).mono onto
    simp only [twist_ball, add_zero, Hom.map_sup, twist_sub] at onto
    have j := len_mono_left onto (sub (t.zeros κ D k) ⊔ (Z k).pow κ)
    rw [len_sup_of_le le_sup_left, e, r] at j
    rw [inf_insert, inf_comm, len_inf_eq _ _ _ (by within)]
    nlinarith [len_mono_left i (sub (t.zeros κ D k) ⊔ (Z k).pow κ), mul_nonneg (mul_nonneg p d0) (sub_nonneg.2 d1)]

omit t in
theorem red_deep (z : 0 ≤ a) : ValuedField.red (𝒜.deep κ a) = 𝒜.res.deep κ a := by
  have := red_le_preimage (𝒜.red_oper (κ := κ) (κ' := κ) (.jet .zero (Q.len a))) (Y := 𝒜.deep κ a) (Z := ⊥) le_rfl
  rw [Lax.map_bot] at this
  exact eq_of_le_of_rk_le (a := ValuedField.red (𝒜.deep κ a)) (b := 𝒜.res.deep κ a) this (by rw [Spec.rk_eq, Acts.rk_deep _ z, Acts.rk_deep _ z])

theorem act_smul_deep (o : Lies 𝒜.sitesᶜ Y) (z : 0 ≤ a) : (t.dilate κ).act (Y • lat (𝒜.deep κ a)) ≤ (twist a Y).pow κ := by
  have d : On 𝒜.sites (𝒜.deep κ a) := (𝒜.on_oper (.jet .zero _)).preimage (Class.bot _)
  have f : On 𝒜.sites (t.dilate κ).graph := t.on_dilate
  have := Lies.act (lies_lat.2 d) (t.on_dilate (κ := κ))
  rw [act_smul_eq (t.dilate κ) (lat (𝒜.deep κ a)), ← smul_ball_eq]
  exact smul_le_right (t.act_deep_le z)

include t in
theorem mul_excess_window_le {β : Type} [Fintype β] {Y : β → K.Mod Unit} {e : β → ℝ} (o : ∀ k, On 𝒜.sitesᶜ (A k)) (y : ∀ j, Lies 𝒜.sitesᶜ (Y j)) (i : ∀ j, Y j ≤ ball 0)
    (d : Thin ε D) (p : 0 ≤ σ) (ha : 0 ≤ a) (hm : 0 ≤ m) (he : ∀ j, e j ≤ m) (l : a + m ≤ mass D) (fit : m ≤ Nat.card κ') :
    a * exc ((univ.sup fun j => fib (Y j)).pow κ') (x.window κ' A D a m) ≤ mass D * (x.error A D σ + σ * ε / 2) +
      ∑ j, (∑ k ∈ D.support, D k * len (Y j) (ball (e j) ⊔ sub (A k)) + (m - e j) * exc ((fib (Y j)).pow _) (x.fibre A D)) := by
  have z : 0 ≤ D := fun k => (d k).1
  let κ := Fin ⌈mass D⌉₊
  obtain ⟨S, off, bdd, big, small⟩ : ∃ S, Lies 𝒜.sitesᶜ S ∧ S ≲ ball 0 ∧ (∀ j, twist (mass D - e j) (Y j) ≤ S) ∧
      ∀ B, len S (ball (mass D) ⊔ sub B) ≤ ∑ j, len (Y j) (ball (e j) ⊔ sub B) := by
    refine ⟨univ.sup fun j => twist (mass D - e j) (Y j), Class.finsetSup _ fun j _ => Lies.twist (y j) _, by simpa using fun j => (i j).within,
      fun j => le_sup_of_le (mem_univ j) le_rfl, fun B => (len_finsetSup_le _ _ _ fun j _ => by within [i j]).trans_eq (sum_congr rfl fun j _ => ?_)⟩
    simpa using len_twist (mass D - e j) (Y j) (ball (e j) ⊔ sub B) (by within [i j])
  let Z (k) := S ⊔ (ball (mass D) ⊔ sub (A k))
  let T := D.support.inf fun k => sub (t.zeros κ D k) ⊔ (Z k).pow κ
  have low : _ ≤ len _ T := t.le_len_lattice (κ := κ) (Z := Z) (ℓ := fun k => mass D * dist (rk (A k)) (1 - σ) + ∑ j, len (Y j) (ball (e j) ⊔ sub (A k)))
    (fun k => by have := o k; simp only [Z]; sites) (fun k => by simp only [Z]; within) d p (le_card_ceil (mass D)) (fun k a h => by
      have e := len_target (ball a) (A k) (sub_nonneg.2 h.2)
      have g := len_triangle (ball a) (S ⊔ (ball (mass D) ⊔ sub (A k))) (ball (mass D) ⊔ sub (A k))
      rw [len_sup] at g
      simp [exc] at e
      simp only [Real.dist_eq, Z]
      nlinarith [small (A k), le_abs_self (rk (A k) - (1 - σ)), abs_nonneg (rk (A k) - (1 - σ)), h.1, h.2]) D.support le_rfl
  have into {X : K.Mod Unit} (h : ∀ k, X ≤ Z k) : X.pow κ ≤ T := Finset.le_inf fun k _ => le_sup_of_le_right (by gcongr; exact h k)
  have top : twist (mass D) (ball 0) ≤ (t.dilate κ).submodulePreimage T := act_le_iff.1 <|
    (act_oper_le t.isOper (a := mass D) (by simp)).trans (by simpa using into (X := ball (mass D)) fun k => le_sup_of_le_right le_sup_left)
  have lead_ge {X : K.Mod Unit} {s b} (o : Lies 𝒜.sitesᶜ X) (z : 0 ≤ b) (h : ∀ k, twist (s + b) X ≤ Z k) :
      𝒜.res.deep κ b ⊓ (fib X).pow κ ≤ lead s ((t.dilate κ).submodulePreimage T) := by
    have d : On 𝒜.sites (𝒜.deep κ b) := (𝒜.on_oper (.jet .zero _)).preimage (Class.bot _)
    have := lead_mono (le_refl s) (act_le_iff.1 ((t.act_smul_deep (Lies.twist o s) z).trans (into (by simpa [twist_twist, add_comm] using h))))
    rwa [twist_smul, lead_twist, lead_smul_lat, red_deep z, sub_self, lead_zero] at this
  have rel (s) (h : s ≤ mass D) : x.fibre A D ⊔ 𝒜.res.deep κ (mass D - s) ≤ lead s ((t.dilate κ).submodulePreimage T) := by
    refine sup_le ?_ (by simpa using lead_ge (s := s) (lies_ball _ 0) (sub_nonneg.2 h) fun k => le_sup_of_le_right (by simp))
    rw [Row.fibre, ← lead_sub s, t.relations_eq o z, ← preact_sub]
    gcongr
    refine Finset.le_inf fun k h => (sub.mono (inf_le h)).trans ?_
    rw [Hom.map_sup, Lax.map_pow]; gcongr; exact le_sup_of_le_right le_sup_right
  have up := len_act_le (t.dilate κ) (ball 0) ((t.dilate κ).submodulePreimage T) ⟨_, top⟩
  rw [← top_inf_eq ((t.dilate κ).submodulePreimage T), act_inf_preact, ← Lax.map_top sub.toLax, act_sub] at up
  simp only [t.range_dilate, Lax.map_top, top_inf_eq, len_eq_integral_gens (mass_nonneg z) top] at up
  generalize (t.dilate κ).submodulePreimage T = U at *
  let f (s) := σ * (mass D - s) + x.torsion A D σ - gens (twist s (ball 0)) U
  have int (s s') : IntervalIntegrable f MeasureTheory.volume s s' := .sub (Continuous.intervalIntegrable (by fun_prop) ..) (antitone_gens ..).intervalIntegrable
  have le (s) (h : s ≤ mass D) : exc (lead s U) (x.fibre A D ⊔ 𝒜.res.deep κ (mass D - s)) ≤ f s := by
    have := x.count_le (A := A) (D := D) p (sub_nonneg.2 h)
    rw [Row.count, Acts.count_eq] at this
    simp only [f, twist_ball, add_zero, gens_ball, exc, sup_of_le_left (rel s h)]; linarith
  have h1 := intervalIntegral.integral_mono_interval (sub_nonneg.2 l) (by linarith : _ ≤ mass D - m) (sub_le_self _ hm)
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun s h => (exc_nonneg ..).trans (le s h.2)) (int ..)
  let r (j u) := exc (𝒜.res.deep κ u ⊓ (fib (Y j)).pow κ) (x.fibre A D)
  have anti (j) : Antitone (r j) := fun _ _ _ => by simp only [r]; gcongr
  have ir (j) : IntervalIntegrable (fun u => r j u - r j (u + (m - e j))) MeasureTheory.volume 0 a :=
    (anti j).intervalIntegrable.sub (Antitone.intervalIntegrable fun _ _ l => anti j (by gcongr))
  have iu : IntervalIntegrable (fun u => f (mass D - m - u)) MeasureTheory.volume 0 a := by simpa using (int (mass D - m) (mass D - m - a)).comp_sub_left (mass D - m)
  have is := IntervalIntegrable.sum univ fun j _ => ir j
  have h2 := intervalIntegral.integral_mono_on (f := fun _ => exc ((univ.sup fun j => fib (Y j)).pow κ') (x.window κ' A D a m)) ha
    intervalIntegrable_const (is.add iu) fun u h => by
      have le := le (mass D - m - u) (by linarith [h.1])
      rw [show mass D - (mass D - m - u) = u + m by ring] at le
      have w : x.window κ' A D u m ≤ x.window κ' A D a m := (x.isIdeal_fibre o z).window_le h.1 h.2 hm fit
      have v : (univ.sup fun j => fib (Y j)).pow κ' ≤ (𝒜.res.raise κ' κ u).preimage (univ.sup fun j => 𝒜.res.deep κ u ⊓ (fib (Y j)).pow κ) := by
        rw [apply_sup_eq_sup_comp (Lin.Sub.pow κ') (fun _ _ => Lin.Sub.pow_sup ..) (by simp)]
        refine Finset.sup_le fun j _ v k => Lin.Map.mem_preimage.2 (le_sup (f := fun j => 𝒜.res.deep κ u ⊓ (fib (Y j)).pow κ) (mem_univ j) ⟨?_, ?_⟩)
        · simpa using 𝒜.res.raise_mem_deep (κ' := κ) (x := v) h.1 le_rfl (by simp)
        · exact 𝒜.res.oper_mem (.mul (.X_pow (Q.short_len _))) (𝒜.stable_res (Lies.fib (y j))) k
      grw [← w, v, Row.window, Acts.window, Lin.Map.excess_preimage_le₄, excess_triangle₄ _ (lead (mass D - m - u) U), le, excess_finsetSup_le_sum₃, Finset.sum_apply]
      gcongr with j
      have k : 𝒜.res.deep κ (u + (m - e j)) ⊓ (fib (Y j)).pow κ ≤ 𝒜.res.deep κ u ⊓ (fib (Y j)).pow κ := by gcongr; linarith [he j]
      grw [← sup_le (lead_ge (s := mass D - m - u) (b := u + (m - e j)) (y j) (by linarith [he j, h.1])
        fun k => le_sup_of_le_left ((twist_le_twist (by linarith) le_rfl).trans (big j))) (le_sup_left.trans (rel _ (by linarith [h.1])))]
      simp only [r, exc, ← sup_assoc, sup_of_le_left k]; linarith
  have h4 := sum_le_sum (s := univ) fun j _ => integral_sub_shift_le (a := a) (anti j) (fun _ => exc_nonneg ..) (sub_nonneg.2 (he j))
  rw [intervalIntegral.integral_add is iu, intervalIntegral.integral_comp_sub_left f, sub_zero, sub_sub, add_comm m a] at h2
  simp only [Finset.sum_apply, intervalIntegral.integral_finsetSum fun j _ => ir j] at h2
  grw [h4] at h2
  simp only [r, Acts.deep_zero, top_inf_eq] at h2
  have h3 : ∫ s in 0..mass D, f s = σ * mass D ^ 2 / 2 + mass D * x.torsion A D σ - ∫ s in 0..mass D, gens (twist s (ball 0)) U := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (antitone_gens ..).intervalIntegrable,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..) intervalIntegrable_const]
    simp [intervalIntegral.integral_comp_sub_left fun s => s]; ring
  simp only [mul_add, sum_add_distrib, mul_left_comm _ (mass D), ← mul_sum] at low
  rw [← totalRankDeviation, ← Orbits.mass, Uniformiser.lattice] at low
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  simp only [mul_sum] at low
  rw [Row.error, sum_add_distrib, sum_comm]; linarith

end Scaled
end RankTwoForms.Integers.Frames
