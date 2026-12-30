import Gln.GaussianModel.MaassForms.Factor.Basic

noncomputable section
namespace Maass.Factor
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {N N' M A A' B X : Ω.Sub Unit} {E E' : Divisor G P} {δ δ' η : ℝ} {T : Frame Ω G P}

variable (v) in
def Vanishes (E : Divisor G P) (N A : Ω.Sub Unit) (δ : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ T in late v.toGround, exc (N ⊓ T.K 0) (v.Γ T A ⊔ T.K E) ≤ T.unit * (δ + η)

theorem Γ_inf_const (m : T ∈ v.frames) (a : v.field A) (n : v.const N) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ N) : v.Γ T (A ⊓ N) = v.Γ T A ⊓ N := by
  rw [v.Γ_inf m ⟨a, o⟩ ⟨v.const_le n, o'⟩, v.Γ_const m n o', inf_comm N, ← inf_assoc, inf_of_le_left (v.Γ_le T A)]

theorem excess_sections_kernel (m : T ∈ v.frames) (a : v.field A) (o : On T.sitesᶜ A) (E) :
    exc (v.Γ T A) (T.K E) = T.unit * (v.h0 A T.width - v.h0 A (T.width - E.mass)) := by
  have := v.rk_Γ_inf m ⟨a, o⟩ E
  rw [pow_unit] at this; rw [excess_eq_rank_sub_rank_inf₂, this, v.rk_Γ m ⟨a, o⟩, mul_sub]

theorem excess_val (n : v.const N) (a : v.field A) (y) : exc N (v.val y (A ⊓ N)) = exc N A := by
  have f := v.field.inf a (v.const_le n)
  rw [excess_of_ge₂ (((v.val y).mono f (v.const_le n) inf_le_right).trans (v.val_const y n).le), (v.val y).rk_eq f, excess_eq_rank_sub_rank_inf₂, inf_comm]

theorem eventually_abs_excess_sections_sub_le (n : v.const N) (a : v.Subbundle₃ A) (d : v.Div E) (p : 0 < η) : ∀ᶠ T in late v.toGround,
    |exc (N ⊓ T.K E) (v.Γ T A) - T.unit * ((T.width - E.mass) * exc N A + v.ht (A ⊓ N))| ≤ T.unit * η := by
  have b : v.Subbundle₃ (A ⊓ N) := v.Subbundle₃.inf a (v.const_iff.1 n).1
  filter_upwards [eventually_mem_frames, eventually_on_sites_compl N, eventually_on_sites_compl A, tendsto_frameWidth_atTop.eventually_ge_atTop E.mass,
    (v.tendsto_h1 b).comp (tendsto_frameWidth_atTop.atTop_add (tendsto_const_nhds (x := -E.mass))) (Metric.closedBall_mem_nhds _ p)] with T m o o' w h
  have r := v.rk_Γ_inf m (A := A ⊓ N) ⟨v.mem_field_of_bdl b, (On _).inf o' o⟩ E
  rw [Γ_inf_const m (v.mem_field_of_bdl a) n o' o, pow_unit, inf_assoc, inf_comm] at r
  have u := T.unit_pos
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 h) u.le)
  rw [excess_eq_rank_sub_rank_inf₂, r, Indep.rk_inf (by apart), T.rk_K_of_le w, excess_eq_rank_sub_rank_inf₂, inf_comm N, Real.norm_eq_abs, ← abs_of_pos u, ← abs_mul, abs_of_pos u, abs_sub_comm]
  simp only [Curve.Var.h1, comp, ← sub_eq_add_neg]; ring_nf

namespace Vanishes

theorem mono (h : Vanishes v E N A δ) (e : E' ≤ E) (n : N' ≤ N) (a : A ≤ A') (l : δ ≤ δ') : Vanishes v E' N' A' δ' := fun η p =>
  (h η p).mono fun T k => (excess_mono₃ (by gcongr) (by gcongr)).trans (k.trans (by have := T.unit_pos; gcongr))

theorem source (h : Vanishes v E N A δ) (N' : Ω.Sub Unit) : Vanishes v E N' A (δ + E.mass * exc N' N) := fun η p => by
  filter_upwards [h η p, eventually_on_sites_compl N, eventually_on_sites_compl N'] with T k o o'
  have b : exc (N' ⊓ T.K 0) (N ⊓ T.K 0 ⊔ (v.Γ T A ⊔ T.K E)) ≤ exc N' N * exc (T.K 0) (T.K E) := by
    rw [← excess_inf_sup_eq_mul₃ (by apart), ← excess_inf_right_of_le (N ⊔ T.K E) inf_le_right, sup_comm N, sup_inf_assoc_of_le _ (T.K_le E), sup_comm (T.K E)]
    gcongr; simp
  have c := mul_le_mul_of_nonneg_left (T.excess_kernel_le 0 E) (exc_nonneg N' N)
  rw [tsub_zero] at c
  linarith [excess_le_excess_sup_add (N' ⊓ T.K 0) (N ⊓ T.K 0) (v.Γ T A ⊔ T.K E)]

theorem sup_const (h : Vanishes v E N A δ) (x : v.const X) (l : X ≤ A) : Vanishes v E (N ⊔ X) A δ := fun η p => by
  filter_upwards [h η p, eventually_mem_frames, eventually_on_sites_compl N, eventually_on_sites_compl X] with T k m o o'
  have : X ⊓ T.K 0 ≤ v.Γ T A := by simpa [v.Γ_const m x o'] using v.Γ_mono T l
  rw [Indep.sup_inf (by apart) (by apart)]
  exact (excess_sup_le₂ ..).trans (by rwa [excess_eq_zero₂.2 (this.trans le_sup_left), add_zero])

theorem divisor (h : Vanishes v E N A δ) (n : v.const N) (a : v.Subbundle₃ A) (l : E ≤ E') :
    Vanishes v E' N A (δ + (E'.mass - E.mass) * exc N A) := fun η p => by
  have b : v.Subbundle₃ (N ⊔ A) := v.Subbundle₃.sup (v.const_iff.1 n).1 a
  have t {B} (b : v.Subbundle₃ (ι := Unit) B) (μ : ℝ) : Tendsto (fun w => v.h0 B w - v.h0 B (w - μ)) atTop (𝓝 (μ * rk B)) := by
    convert ((v.tendsto_h1 b).sub ((v.tendsto_h1 b).comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id))).add_const (μ * rk B) using 2
    · simp [Curve.Var.h1, ← sub_eq_add_neg]; ring
    · simp
  filter_upwards [h _ (half_pos p), eventually_mem_frames, eventually_on_sites_compl N, eventually_on_sites_compl A, tendsto_frameWidth_atTop.eventually
    ((((t b E'.mass).sub (t a E'.mass)).sub ((t b E.mass).sub (t a E.mass))).eventually_le_const (lt_add_of_pos_right _ (half_pos p)))] with T k m o o' h
  have s : v.Γ T A ≤ v.Γ T (N ⊔ A) := by gcongr; simp
  have s' : N ⊓ T.K 0 ≤ v.Γ T (N ⊔ A) := by simpa [v.Γ_const m n o] using v.Γ_mono T (le_sup_left (a := N) (b := A))
  have e (E : Divisor G P) := excess_sup_left₃ (v.Γ T (N ⊔ A)) (v.Γ T A) (T.K E)
  simp only [sup_of_le_left s, excess_sections_kernel m (v.mem_field_of_bdl a) o', excess_sections_kernel m (v.mem_field_of_bdl b) (by apart)] at e
  have l' : v.Γ T A ⊔ T.K E' ≤ v.Γ T A ⊔ T.K E := by gcongr
  rw [show exc N A = rk (N ⊔ A) - rk A from rfl]
  linarith [e E, e E', excess_eq_add_of_le (N ⊓ T.K 0) l', excess_eq_add_of_le (v.Γ T (N ⊔ A)) l', mul_le_mul_of_nonneg_left h T.unit_pos.le,
    excess_mono₃ (inf_le_inf_right (v.Γ T A ⊔ T.K E) s') (le_refl (v.Γ T A ⊔ T.K E'))]

theorem relative (h : Vanishes v E N A δ) (h' : Vanishes v (E' + E) N' A δ') (n : v.const N) (b : v.const B) (a : v.Subbundle₃ A)
    (d : v.Div E) (d' : v.Div E') (l : N' ≤ N) (e : N ⊔ A = B) :
    Vanishes v E' N' (A ⊓ N) (δ + δ' + v.ht A - v.ht (A ⊓ N) - E.mass * exc N A) := fun η p => by
  have p : 0 < η / 4 := by positivity
  have nb : N ≤ B := e ▸ le_sup_left
  have ab : A ≤ B := e ▸ le_sup_right
  filter_upwards [(tendsto_frame_sub d').eventually (h _ p), h' _ p, eventually_abs_excess_sections_sub_le n a d' p, eventually_abs_excess_sections_sub_le b a (d'.add d) p, eventually_mem_frames, eventually_on_sites_compl N,
    eventually_on_sites_compl A, eventually_on_sites_compl B] with T k k' r r' m o oa ob
  have f : v.dom T A := ⟨v.mem_field_of_bdl a, oa⟩
  rw [v.Γ_sub m f d', pow_unit] at k
  rw [v.Γ_inf m f ⟨v.const_le n, o⟩, v.Γ_const m n o, pow_unit]
  rw [inf_of_le_left ab, show exc B A = exc N A by simp [← e, exc]] at r'
  have s : v.Γ T A ≤ B ⊓ T.K 0 := by simpa [v.Γ_const m b ob] using v.Γ_mono T ab
  set S := v.Γ T A
  have j {X} (l : X ≤ B) : exc X (B ⊓ T.K (E' + E) ⊔ S) = exc X (S ⊔ T.K (E' + E)) := by
    rw [← excess_inf_right_of_le (S ⊔ _) l, sup_inf_assoc_of_le _ (s.trans inf_le_left), sup_comm, inf_comm]
  have k : exc (N ⊓ T.K E') (S ⊔ T.K (E' + E)) ≤ _ := (excess_mono₃ (by simp) (sup_le_sup_right inf_le_left _)).trans k
  rw [← j (inf_le_left.trans nb)] at k
  rw [← j (inf_le_left.trans (l.trans nb))] at k'
  have i : exc (N' ⊓ T.K 0) (S ⊓ (N ⊓ T.K 0) ⊔ T.K E') ≤ exc (N' ⊓ T.K 0) (N ⊓ T.K E' ⊔ S) := by
    rw [← excess_inf_right_of_le (_ ⊔ S) (inf_le_inf_right _ l), sup_inf_assoc_of_le _ (inf_le_inf_left _ (T.K_le _)), sup_comm]
    gcongr; simp
  have := excess_sup_le₂ (N' ⊓ T.K 0) (N ⊓ T.K E') (B ⊓ T.K (E' + E) ⊔ S)
  have := excess_le_excess_sup_add (N' ⊓ T.K 0 ⊔ N ⊓ T.K E') (B ⊓ T.K (E' + E)) S
  rw [excess_sup_left₃ _ _ S] at this
  simp only [Divisor.mass_add, Frame.sub_unit] at r' k
  linarith [(abs_le.1 r).1, (abs_le.1 r').2]

theorem _root_.Maass.Factor.eventually_excess_inf_le_mul_add {ε : ℝ} (n : v.const N) (c : v.const M) (a : v.field A) (b : v.Subbundle₃ B) (l : B ≤ M) (d : v.Div E)
    (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) (p : 0 < ε) : ∀ᶠ T in late v.toGround,
      exc (N ⊓ M ⊓ T.K 0) (v.Γ T (A ⊓ M ⊔ N ⊓ B) ⊔ T.K E) ≤ exc (N ⊓ T.K 0) (v.Γ T A ⊔ T.K E) * exc M B + T.unit * ε := by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (rk N * E.mass)
  obtain ⟨W, fill⟩ := v.dist_Γ_val b p
  obtain ⟨R, _, _, _, _⟩ := exists_separate i
  have f := v.mem_field_of_bdl b
  filter_upwards [eventually_mem_frames, eventually_on_sites_compl N, eventually_on_sites_compl M, eventually_on_sites_compl A, eventually_on_sites_compl B, tendsto_frameWidth_atTop.eventually_ge_atTop (W + E.mass)] with T m oN om oa ob w
  let X := (v.Γ T A ⊔ T.K E) ⊓ (N ⊓ T.K 0)
  let S := X ⊓ M ⊔ N ⊓ v.Γ T B
  have ΓB : v.Γ T B ≤ M ⊓ T.K 0 := by simpa [v.Γ_const m c om] using v.Γ_mono T l
  have s : S ≤ N ⊓ M ⊓ T.K 0 := sup_le (by rw [inf_right_comm N]; exact inf_le_inf_right _ inf_le_right) (by rw [inf_assoc]; gcongr)
  have := le_of_cells (E := E) (fun D => exc (N ⊓ T.K 0) (X ⊔ T.K D) * exc M B + rk N * (η * T.unit * D.mass) - exc (N ⊓ M ⊓ T.K 0) (S ⊔ T.K D))
    (fill.mono fun β fill D y _ le => by
      have le := le_self_add.trans le
      have q : T.K (D + β.about y) ≤ T.K D := T.K_anti le_self_add
      have : On Rᶜ (v.val y B) := (v.val y).on f ‹_›
      have := (v.val y).on f ob
      have r : exc M (v.val y B) = exc M B := by
        rw [excess_of_ge₂ l, excess_of_ge₂ (((v.val y).mono f (v.const_le c) l).trans (v.val_const y c).le), (v.val y).rk_eq f]
      have fill := fill _ (v.sub_mem m (d.mono le)) (by simp; linarith [Divisor.mass_mono le]) ob y
      rw [dist_comm, v.Γ_sub m ⟨f, ob⟩ (d.mono le)] at fill
      have fill : exc (v.val y B ⊓ T.K D) (v.Γ T B ⊔ T.K (D + β.about y)) ≤ _ :=
        (excess_mono₃ (by simp [Frame.mark]) (sup_le_sup inf_le_left (by simp))).trans ((excess_le_dist₂ ..).trans fill)
      rw [excess_graded₂ s q, excess_graded₂ (s := X) inf_le_right q, inf_assoc N (T.K 0), inf_assoc (N ⊓ M), inf_of_le_right (T.K_le D)]
      have e₁ : exc (N ⊓ T.K D ⊓ M) ((X ⊔ T.K (D + β.about y)) ⊔ v.val y B) = _ := excess_inf_sup_eq_mul₃ (by unfold X; apart)
      rw [← excess_inf_right_of_le _ le_rfl, ker_times (by unfold X; apart), r] at e₁
      have e₂ : exc (v.val y B ⊓ T.K D ⊓ N) ((v.Γ T B ⊔ T.K (D + β.about y)) ⊓ N) = _ := isProduct_inf.excess_tensor_eq (by apart) (by apart)
      have e₃ : (X ⊔ T.K (D + β.about y)) ⊓ M = _ := Indep.sup_inf (by unfold X; apart) (by apart)
      rw [Indep.sup_inf (by apart) (by apart)] at e₂
      set K := T.K (D + β.about y)
      have i₁ : exc (N ⊓ M ⊓ T.K D) (v.val y B ⊓ T.K D ⊓ N ⊔ (S ⊔ K)) ≤ _ := e₁.le.trans' (excess_mono₃ (inf_right_comm ..).le (sup_le
        (le_sup_of_le_right ((inf_le_inf_right _ inf_le_left).trans (e₃.le.trans (sup_le_sup le_sup_left inf_le_left))))
        (le_sup_of_le_left fun _ h => ⟨⟨h.2.1, h.1.2⟩, h.1.1⟩)))
      have i₂ : exc (v.val y B ⊓ T.K D ⊓ N) (S ⊔ K) ≤ _ := e₂.le.trans' (excess_mono₃ le_rfl (sup_le_sup (le_sup_of_le_right (inf_comm ..).le) inf_le_left))
      simp only [Divisor.mass_add, Divisor.mass_about, Frame.sub_unit] at fill ⊢
      linarith [excess_le_excess_sup_add (N ⊓ M ⊓ T.K D) (v.val y B ⊓ T.K D ⊓ N) (S ⊔ K), mul_le_mul_of_nonneg_left fill (rk_nonneg N)])
  have z (Y Z) : exc (Y ⊓ T.K 0) (Z ⊔ T.K 0) = 0 := excess_eq_zero₂.2 (inf_le_right.trans le_sup_right)
  simp only [z, Divisor.mass_zero] at this
  have k : exc (N ⊓ T.K 0) (X ⊔ T.K E) ≤ _ := (excess_mono₃ le_rfl le_sup_left).trans (excess_inf_right_of_le _ le_rfl).le
  refine (excess_mono₃ le_rfl (sup_le (sup_le ?_ ?_ : S ≤ _) le_sup_right)).trans (by
    linarith [mul_le_mul_of_nonneg_left k (exc_nonneg M B), mul_lt_mul_of_pos_left small T.unit_pos])
  · refine (inf_le_inf_right _ inf_le_left).trans ?_
    rw [Indep.sup_inf (by apart) (by apart), ← Γ_inf_const m a c oa om]
    exact sup_le_sup (v.Γ_mono T le_sup_left) inf_le_left
  · rw [inf_comm, ← Γ_inf_const m f n ob oN, inf_comm]
    exact le_sup_of_le_left (v.Γ_mono T le_sup_right)

theorem times (h : Vanishes v E N A δ) (n : v.const N) (c : v.const M) (a : v.field A) (b : v.Subbundle₃ B) (l : B ≤ M) (d : v.Div E)
    (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) : Vanishes v E (N ⊓ M) (A ⊓ M ⊔ N ⊓ B) (δ * exc M B) := fun ε p => by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (exc M B + 1)
  filter_upwards [h η p, eventually_excess_inf_le_mul_add n c a b l d i p] with T h k
  linarith [mul_le_mul_of_nonneg_right h (exc_nonneg M B), mul_lt_mul_of_pos_left small T.unit_pos]

end Vanishes

theorem vanishes_K (m : T ∈ v.frames) (w : 0 < T.width) (d : v.Div E) (p : 0 < η) :
    ∀ᶠ α in thin G, Vanishes v E (T.K E) (T.K (α.about v.pt)) (T.unit * α.mass * η) := by
  filter_upwards [C.excess_move_zeros_le (.of_finite (Set.toFinite {0, E})) (T.width + (E.mass + 1)) p,
    tendsto_mass_thin.eventually_le_const (lt_min w one_pos)] with α h small ε e
  filter_upwards [eventually_mem_frames, eventually_disjoint_sites T.countable, tendsto_frameWidth_atTop.eventually_ge_atTop (E.mass + 1)] with U u s l
  obtain ⟨D, dD, mD, free⟩ := v.exists_div E (sub_nonneg.2 l)
  rw [le_min_iff] at small
  have h := h T m.1 _ (v.sub_mem u dD).1 s.symm (by simp [mD]) E (by simp) 0 (by simp) 0 (by simp) E (by simp) (by simp) α.mass (by simp)
    (by simp [small]) (by simp [mD, small])
  have k := U.K_inf (E := D) (E' := E) (by rw [Divisor.sup_eq_add free]; simp [mD]; linarith)
  rw [free.eq_bot, Divisor.bot_eq_zero] at k
  have s' : Disjoint (U.sub D).sites T.sites := s
  rw [← v.Γ_K (v.sub_mem u dD) m s', v.Γ_sub u ⟨v.field_K m α, by apart⟩ dD] at h
  rw [k, Indep.inf_sup (by apart) (by apart)]
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 (inf_le_right.trans le_sup_right : T.K E ⊓ U.K E ≤ _), add_zero]
  refine ((excess_mono₃ (by simp) (sup_le (le_sup_of_le_right (inf_le_right.trans (U.K_anti le_add_self))) (le_sup_of_le_left inf_le_left))).trans h).trans ?_
  simp; linarith [mul_pos U.unit_pos e]

end Maass.Factor
