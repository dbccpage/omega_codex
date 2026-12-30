import Gln.GaussianModel.Foundations.Motives.Crossings.ProfileOrders

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}
  {A B B' C C' P P' : Z → ℝ} {a b m : ℝ} {K K' U V : Set Z}

theorem of_ae {p : L.Place → Prop} {s} (n : s ∈ 𝓝 v) (c : IsClosed {v | p v}) (h : ∀ᵐ v, v ∈ s → p v) : p v :=
  c.closure_subset (mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 (Measure.dense_of_ae h v)).mp (mem_of_superset n fun _ m h => h m)))

theorem move_len (h : Crossing c.square 0 B C) (b' : c.square.Fin B') (p' : c.square.Fin P') (p : c.square.Fin P)
    (f₁ : Fits c.square.box P' B' B) (f₂ : Fits c.square.box P P' (Z.adj C)) (H : Factor c.square) :
    exc (H.K P) (H.K B') * (c.square.cross 0 B C - ∫ v, c.crossLen B C v) ≤ 0 ∧
      ∀ᵐ v, ∀ᵐ a ∂volume.restrict (Ioi 0), c.crossTail B C v a * excessAtDepth (H.K P) (H.K B') v a = 0 := by
  let g v a := c.crossTail B C v a * excessAtDepth (H.K P) (H.K B') v a
  let x := c.square.cross 0 B C - ∫ v, c.crossLen B C v
  have n v : 0 ≤ g v := fun a => mul_nonneg (crossTail_nonneg h.2.profile h.3.profile) (excAt_nonneg ..)
  suffices ∀ ε > 0, (∀ᵐ v, IntegrableOn (g v) (Ioi 0)) ∧ (Integrable fun v => ∫ a in Ioi 0, g v a) ∧ 0 ≤ x ∧
      exc (H.K P) (H.K B') * x + ∫ v, ∫ a in Ioi 0, g v a ≤ ε by
    obtain ⟨i, j, k, -⟩ := this 1 one_pos
    have le := le_of_forall_gt_imp_ge_of_dense fun ε q => (this ε q).2.2.2
    have n' : 0 ≤ fun v => ∫ a in Ioi 0, g v a := fun v => integral_nonneg (n v)
    refine ⟨le_of_add_le_of_nonneg_left le (integral_nonneg n'), ?_⟩
    filter_upwards [i, (integral_eq_zero_iff_of_nonneg n' j).1 ((le_of_add_le_of_nonneg_right le (mul_nonneg (exc_nonneg ..) k)).antisymm
      (integral_nonneg n'))] with v i z using (integral_eq_zero_iff_of_nonneg (n v) i).1 z
  intro ε hε
  obtain ⟨w, m⟩ := exists_gt (mass (0 + B + C))
  obtain ⟨F, e, d, l⟩ := ((h.move b' p' p f₁ f₂ H m hε).and <| (wide_disjoint H.countable).and (wide_gt w)).exists
  obtain ⟨top, cross, -⟩ := h.plain F (m.trans l)
  have onto := h.onto F m l.le; have tl := width_mul_tail_sub_cork_eq_crossTail F h (m.trans l); have loc := width_mul_locLen_eq_crossLen F h (m.trans l)
  simp only [zero_add, F.K_zero, top_inf_eq, sheaf_top, top_le_iff] at e onto tl loc
  have lies : Lies H.sitesᶜ (sheaf (F.K B) ⊔ sheaf (F.K C)) := by lies
  generalize sheaf (F.K B) ⊔ sheaf (F.K C) = G at *
  have z : sheafCorank G = 0 := by simp [sheafCorank, top]
  have ap {I : L.Sheaf Unit} (h : Lies H.sites I) := (Lies.apart_compl h lies).symm
  have a₁ := ap (lies_sheaf (H.on_K B')); have a₂ := a₁.sup_right (ap (lies_sheaf (H.on_K P)))
  have eq : sheaf (H.K P ⊓ F.T w) ⊔ (G ⊔ sheaf (H.K B')) = G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
    have := sup_inf_sheaf H.sitesᶜ (sheaf (F.T w)) G (H.K P) (o := by rw [compl_compl]; member)
    rw [onto, top_inf_eq] at this
    rw [sheaf_inf (H.bundle_kernel_of_finite p) (F.neutral_T w).1]; order
  have eg v : g v = fun a => F.width * ((tail (G ⊔ sheaf (H.K B')) v a - sheafCorank (G ⊔ sheaf (H.K B'))) -
      (tail (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) v a - sheafCorank (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))))) := funext fun a => by
    have k I : sheafCorank (G ⊔ I) = 0 := by simp [sheafCorank, top]
    simp only [g, ← tl, z, k, tail_sup a₁, tail_sup a₂, excAt_eq (H.bundle_kernel_of_finite p) (H.bundle_kernel_of_finite b'), tail_sheaf, sheafCorank_sheaf (H.bundle_kernel_of_finite b'), sup_comm (sheaf (H.K P))]; ring
  have i := (ae_integrableOn_tail (G ⊔ sheaf (H.K B'))).and (ae_integrableOn_tail (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))))
  have el : (fun v => F.width * (locLen (G ⊔ sheaf (H.K B')) v - locLen (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) v)) =ᵐ[volume]
      fun v => ∫ a in Ioi 0, g v a := i.mono fun v i => by simp only [eg]; rw [integral_const_mul, integral_sub i.1 i.2]; rfl
  have ex : x = F.width * hid G := by simp only [x, hid, ← loc, integral_const_mul, mul_sub, cross]
  refine ⟨i.mono fun v i => eg v ▸ (i.1.sub i.2).const_mul _, (((integrable_locLen _).sub (integrable_locLen _)).const_mul _).congr el,
    ex ▸ mul_nonneg F.width_pos.le (hiddenDegree_nonneg _), le_of_eq_of_le ?_ e⟩
  rw [← integral_congr_ae el, integral_const_mul, integral_sub (integrable_locLen _) (integrable_locLen _), integral_locLen, integral_locLen,
    hiddenPart_sup a₁, hiddenPart_sup a₂, z, Sheaf.len, eq, ex]
  simp only [sheafCorank, Hom.map_sup, sat_sheaf (H.bundle_kernel_of_finite p), sat_sheaf (H.bundle_kernel_of_finite b'), exc, sup_comm (H.K P)]; ring

theorem _root_.GaussianFoundations.Rules.Fits.anti (h : Fits c.square.box P B C) (l : B' ≤ B) (l' : C' ≤ C) : Fits c.square.box P B' C' := fun x y =>
  c.square.box_le le_rfl (l _) (mul_le_mul_of_nonneg_left (l' y) (inv_pos.2 (Z.exp_pos x)).le) (h x y)

theorem move (b : IsOpenProfile B) (q : IsOpenProfile C) (z : B ⊓ C = 0) (b' : c.square.Fin B') (p' : c.square.Fin P') (p : c.square.Fin P)
    (f₁ : Fits c.square.box P' B' B) (f₂ : Fits c.square.box P P' (Z.adj C)) (pos : 0 < c.crossTail B C v a) : c.Vanishes P B' v a := by
  obtain ⟨f, x, hf⟩ := exists_inner c.square b; obtain ⟨g, y, hg⟩ := exists_inner c.square q
  obtain ⟨n, pos⟩ := ((x.crossTail y v a).eventually (lt_mem_nhds pos)).exists
  have h : Crossing c.square 0 (f n) (g n) := ⟨.zero, (hf n).1, (hg n).1, inf_eq_zero (x.1 n).1 (y.1 n).1 (disjoint_of_within (hf n).2 (hg n).2 z)⟩
  obtain ⟨H, l, l'⟩ := ((wide_gt (C := c.square) (mass (B' ⊔ P))).and (wide_gt (mass (0 + f n + g n)))).exists
  have o : IsOpen {v | 0 < c.crossTail (f n) (g n) v a} := by
    simp only [← width_mul_tail_sub_cork_eq_crossTail H h l', mul_pos_iff_of_pos_left H.width_pos, sub_pos]; exact (lowerSemicontinuous_tail _ a).isOpen_preimage _
  refine of_ae (o.mem_nhds pos) (isClosed_vanishes b'.profile p.profile a) ?_
  filter_upwards [(move_len h b' p' p (f₁.anti le_rfl ((hf n).2.le b)) (f₂.anti le_rfl (adj_mono ((hg n).2.le q))) H).2] with v k pos
  refine (vanishes_iff H b'.profile p.profile l.le).2 (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self k, ae_restrict_mem measurableSet_Ioc] with b k m
  exact (mul_eq_zero.1 k).resolve_left (pos.trans_le (antitone_crossTail (x.1 n) (y.1 n) m.2)).ne'

end Crossings

namespace Curve.Below
open Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {m a b m' a' b' : ℝ}

theorem mono (h : c.Below m a b) (l : m ≤ m') (l₁ : a' ≤ a) (l₂ : b' ≤ b) : c.Below m' a' b' :=
  h.imp fun ε h => ⟨h.1, c.square.box_le (by linarith) (by linarith) (by linarith) h.2⟩

theorem box : c.Below m a b → c.square.box m a b = 0 := fun ⟨ε, p, h⟩ => c.square.box_le (by linarith) (by linarith) (by linarith) h

theorem symm (h : c.Below m a b) : c.Below m b a := h.imp fun _ h => ⟨h.1, (GraphBoxes.symm ..).trans h.2⟩

theorem pos (p : 0 ≤ a) (q : 0 ≤ b) : c.Below m a b → 0 < m := fun ⟨ε, _, h⟩ => lt_of_not_ge fun l =>
  absurd ((GraphBoxes.zero (c := c) (by positivity) (by positivity)).symm.trans (c.square.box_le (by linarith) le_rfl le_rfl h)) (by positivity)

theorem of_lt (p : 0 ≤ a) (l : a < m) : c.Below m a 0 := by
  obtain ⟨a', l₁, l⟩ := exists_between l; obtain ⟨m', l₂, l₃⟩ := exists_between l
  have p' := p.trans_lt l₁; have q := p'.trans l₂
  obtain ⟨b, r, h⟩ := c.square.box_eq_zero ((div_lt_one q).2 l₂)
  have := c.square.isEven.smul q zero_le_one (div_pos p' q).le r.le
  rw [h, mul_zero, mul_one, mul_div_cancel₀ _ q.ne'] at this
  exact ⟨min (m' * b) (min (a' - a) (m - m')), by simp [*], c.square.box_le (by grind) (by grind) (by grind) this⟩

theorem eventually {X : Type*} {l : Filter X} {m' a' b' : X → ℝ} (h : c.Below m a b) (t : ∀ r < m, ∀ᶠ x in l, r < m' x)
    (t₁ : Tendsto a' l (𝓝 a)) (t₂ : Tendsto b' l (𝓝 b)) : ∀ᶠ x in l, c.Below (m' x) (a' x) (b' x) := by
  obtain ⟨ε, p, h⟩ := h; have p := half_pos p
  filter_upwards [t _ (sub_lt_self m p), t₁.eventually (gt_mem_nhds (lt_add_of_pos_right a p)), t₂.eventually (gt_mem_nhds (lt_add_of_pos_right b p))]
    with x _ _ _ using ⟨_, p, c.square.box_le (by linarith) (by linarith) (by linarith) h⟩

end Curve.Below

namespace Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}
  {A B B' C C' P P' : Z → ℝ} {a b m : ℝ} {K K' U V : Set Z} (𝓔 : Zeros.Energy Z) {Q : Z → ℝ → Prop}

theorem exists_tame {X : Type} [TopologicalSpace X] {K : Set X} (k : IsCompact K) {π : X → Z} (co : Continuous π) {R : X → ℝ → Prop}
    (r : ∀ x, Monotone (R x)) (q : ∀ z, Antitone (Q z)) (h : ∀ x ∈ K, ∃ s t, 0 ≤ s ∧ s < t ∧ (∀ᶠ x in 𝓝 x, R x s) ∧ ∀ᶠ z in 𝓝 (π x), Q z t) :
    ∃ A, 𝓔.Tame A ∧ (∀ x ∈ K, R x (A (π x))) ∧ ∀ z ∈ tsupport A, Q z (A z) := by
  refine k.induction_on (p := fun K => ∃ A, 𝓔.Tame A ∧ (∀ x ∈ K, R x (A (π x))) ∧ ∀ z ∈ tsupport A, Q z (A z)) ⟨0, .zero, by simp⟩
    (fun _ _ s ⟨A, a, h, k⟩ => ⟨A, a, fun x m => h x (s m), k⟩) (fun _ _ ⟨A, a, h, k⟩ ⟨B, b, h', k'⟩ => ⟨_, a.sup b, ?_, fun z m => ?_⟩) fun x m => ?_
  · rintro x (m | m); exacts [r x (le_max_left ..) (h x m), r x (le_max_right ..) (h' x m)]
  · obtain l | l | l := lt_trichotomy (A z) (B z)
    · simpa [l.le] using k' z (subset_tsupport _ ((a.nonneg z).trans_lt l).ne')
    · obtain m | m := tsupport_binop_subset max (max_self 0) A B m
      exacts [by simpa [l] using k z m, by simpa [l] using k' z m]
    · simpa [l.le] using k z (subset_tsupport _ ((b.nonneg z).trans_lt l).ne')
  obtain ⟨s, t, n, l, h, h'⟩ := h x m
  obtain ⟨δ, p, h'⟩ := nhds_basis_closedBall.eventually_iff.1 h'
  obtain ⟨A, a, one, le, near⟩ := 𝓔.exists_peak (π x) p
  refine ⟨_, nhdsWithin_le_nhds (h.and (((a.2.comp co).const_mul t).continuousAt.eventually (lt_mem_nhds (a := s) (by simpa [one])))),
    _, a.smul (n.trans l.le), fun y h => r y h.2.le h.1, fun z m => q z (mul_le_of_le_one_right (n.trans l.le) (le z)) (h' ?_)⟩
  exact closure_minimal (fun z m => (near z (right_ne_zero_of_mul m)).le) isClosed_closedBall m

theorem exists_above (k : IsCompact K) (co : Continuous B) (n : 0 ≤ B) (q : ∀ z, Antitone (Q z)) (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 (B x, x), Q p.2 p.1) :
    ∃ A, 𝓔.Tame A ∧ (∀ x ∈ K, B x < A x) ∧ ∀ z ∈ tsupport A, Q z (A z) :=
  exists_tame 𝓔 k continuous_id (R := fun x s => B x < s) (fun _ _ _ l h => h.trans_le l) q fun x m =>
    let ⟨t, l, h⟩ := (h x m).curry_nhds.exists_gt; let ⟨s, l, l'⟩ := exists_between l
    ⟨s, t, (n x).trans l.le, l', co.continuousAt.eventually (gt_mem_nhds l), h⟩

variable (c) in
structure Inside (P : Z → ℝ) (K : Set Z) (B : Z → ℝ) (K' : Set Z) (C : Z → ℝ) : Prop where
  profile : IsOpenProfile P
  left : IsCompact K ∧ Continuous B ∧ 0 ≤ B
  right : IsCompact K' ∧ Continuous C ∧ 0 ≤ C
  below : ∀ x ∈ K, ∀ y ∈ K', c.Below (P (x * y)) (B x) (C y / Z.exp x)

@[fun_prop] theorem _root_.Continuous.div_exp {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Z} (h : Continuous f) (k : Continuous g) :
    Continuous fun x => f x / Z.exp (g x) := h.div (by fun_prop) fun _ => (Z.exp_pos _).ne'

theorem Inside.exists_fits (h : Inside c P K B K' C) (o : IsOpen V) (s : K' ⊆ V) : ∃ B₁ C₁ P₁, c.square.energy.Tame B₁ ∧ c.square.energy.Tame C₁ ∧
    c.square.energy.Tame P₁ ∧ (∀ x ∈ K, B x < B₁ x) ∧ (∀ y ∈ K', C y < C₁ y) ∧ P₁ ≤ P ∧ tsupport C₁ ⊆ V ∧ Fits c.square.box P₁ B₁ (Z.adj C₁) := by
  obtain ⟨p, ⟨k, cb, nb⟩, ⟨k', cc, nc⟩, h⟩ := h
  have ev {X : Type} [TopologicalSpace X] (f : X → Z) (a b : X → ℝ) {x} (h : c.Below (P (f x)) (a x) (b x)) (cf : Continuous f)
      (ca : Continuous a) (cb : Continuous b) : ∀ᶠ x in 𝓝 x, c.Below (P (f x)) (a x) (b x) :=
    h.eventually (p.2.comp cf x) ca.continuousAt cb.continuousAt
  obtain ⟨B₁, b, l₁, h⟩ := exists_above c.square.energy k cb nb (Q := fun x t => ∀ y ∈ K', c.Below (P (x * y)) t (C y / Z.exp x))
    (fun x s t l h y m => (h y m).mono le_rfl l le_rfl) fun x m => k'.eventually_forall_of_forall_eventually fun y m' =>
      ev _ _ _ (h x m y m') (by fun_prop) (by fun_prop) (.div_exp (by fun_prop) (by fun_prop))
  have := b.2
  obtain ⟨C₁, q, l₂, h⟩ := exists_above c.square.energy k' cc nc (Q := fun y t => y ∈ V ∧ ∀ x ∈ tsupport B₁, c.Below (P (x * y)) (B₁ x) (t / Z.exp x))
    (fun y s t l h => ⟨h.1, fun x m => (h.2 x m).mono le_rfl le_rfl (div_le_div_of_nonneg_right l (Z.exp_pos x).le)⟩) fun y m =>
    (continuousAt_snd.eventually_mem (o.mem_nhds (s m))).and <| IsCompact.eventually_forall_of_forall_eventually b.compact fun x m' =>
      ev _ _ _ (h x m' y m) (by fun_prop) (by fun_prop) (.div_exp (by fun_prop) (by fun_prop))
  have := q.2
  obtain ⟨P₁, r, f, l₃⟩ := exists_tame c.square.energy (IsCompact.prod b.compact q.compact) continuous_mul (Q := fun z t => t < P z)
    (R := fun x s => c.Below s (B₁ x.1) (C₁ x.2 / Z.exp x.1)) (fun x s t l h => h.mono l le_rfl le_rfl) (fun z s t l h => l.trans_lt h) fun x m => by
      obtain ⟨s, l, h⟩ := (((h _ m.2).2 _ m.1).eventually (l := 𝓝 (P (x.1 * x.2))) (m' := id) (fun _ => lt_mem_nhds) tendsto_const_nhds tendsto_const_nhds).exists_lt
      obtain ⟨t, l, l'⟩ := exists_between l
      exact ⟨s, t, (h.pos (b.nonneg _) (div_nonneg (q.nonneg _) (Z.exp_pos _).le)).le, l, h.eventually (fun _ l => .of_forall fun _ => l)
        (Continuous.tendsto (by fun_prop) x) (Continuous.tendsto (.div_exp (by fun_prop) (by fun_prop)) x), p.2 _ _ l'⟩
  refine ⟨B₁, C₁, P₁, b, q, r, l₁, l₂, Within.le ⟨Square.Fin.profile r.1, r.2, l₃⟩ p, fun y m => (h y m).1, fun x y => ?_⟩
  by_cases z : B₁ (x * y) = 0; simp [z]
  by_cases z' : C₁ y⁻¹ = 0; simp [Flow.adj, z']
  convert (f (x * y, y⁻¹) ⟨subset_tsupport _ z, subset_tsupport _ z'⟩).box using 2 <;> simp [Flow.adj]; ring

theorem thin_le (co : Continuous B) (n : 0 ≤ B) (p : 0 < B 1) : ∀ᶠ α in c.square.thin, α ≤ B := by
  obtain ⟨δ, q, h⟩ := nhds_basis_closedBall.eventually_iff.1 (co.continuousAt.eventually (le_mem_nhds (half_lt_self p)))
  filter_upwards [c.square.eventually_diagonal q, c.square.eventually_diagonal (half_pos p)] with α a b z
  by_cases e : α z = 0
  exacts [e ▸ n z, (b.1.2 z).trans (h (a.1.3 e))]

theorem thin_within (u : U ∈ 𝓝 1) : ∀ᶠ α in c.square.thin, Zeros.Within U α ∧ c.square.Fin α ∧ 0 < mass α := by
  obtain ⟨δ, q, h⟩ := nhds_basis_closedBall.mem_iff.1 u
  filter_upwards [c.square.eventually_diagonal q] with α a
  exact ⟨⟨a.3, a.1.1.3, a.1.1.1, (closure_minimal (fun _ => a.1.3) isClosed_closedBall).trans h⟩, a.2, a.mass_pos⟩

theorem Inside.lower (h : Inside c P K B K' C) (one : 1 ∉ K') : ∃ B₁ C₁, c.square.energy.Tame B₁ ∧ Zeros.Within {1}ᶜ C₁ ∧ (∀ x ∈ K, B x < B₁ x) ∧
    (∀ y ∈ K', C y < C₁ y) ∧ ∀ᶠ α in c.square.thin, ∀ v a, 0 < c.crossTail α C₁ v a → c.Vanishes P B₁ v a := by
  obtain ⟨M, C₁, P₁, m, q, p, l₁, l₂, l₃, s, f₂⟩ := h.exists_fits isOpen_compl_singleton (subset_compl_singleton_iff.2 one)
  obtain ⟨B₁, D, M₁, b, d, m₁, l₄, l₅, l₆, -, f₁⟩ := Inside.exists_fits (c := c) (P := M) (K' := {1}) (C := 0) ⟨m.1.1, h.left,
    ⟨isCompact_singleton, continuous_const, le_rfl⟩, fun x k => by simpa using .of_lt (h.left.2.2 x) (l₁ x k)⟩ isOpen_univ (subset_univ _)
  refine ⟨B₁, C₁, b, q.within s, l₄, l₂, ?_⟩
  filter_upwards [thin_le (continuous_adj d.2) (Square.Fin.adj d.1).1.1 (by simpa [Flow.adj] using l₅),
    thin_within ((isClosed_tsupport C₁).compl_mem_nhds (s · rfl))] with α l ⟨w, f, _⟩ v a pos
  exact (move f.1 q.1.1 (inf_eq_zero w.3 q.nonneg (disjoint_left.2 w.4)) b.1 m₁.1 p.1 (f₁.anti le_rfl l) (f₂.anti l₆ le_rfl) pos).mono
    b.1.1.profile p.1.1.profile b.1.1.profile h.1.profile le_rfl l₃

theorem Inside.upper (h : Inside c P K B K' C) (one : 1 ∉ tsupport P) : ∃ B₁ C₁ P₁, c.square.energy.Tame B₁ ∧ c.square.energy.Tame C₁ ∧
    Zeros.Within {1}ᶜ P₁ ∧ (∀ x ∈ K, B x < Z.adj B₁ x) ∧ (∀ y ∈ K', C y < C₁ y) ∧ P₁ ≤ P ∧ B₁ ⊓ C₁ = 0 ∧
    (∀ B C, Crossing c.square 0 B C → B ≤ B₁ → C ≤ C₁ → c.square.cross 0 B C ≤ ∫ v, c.crossLen B C v) ∧
    ∀ᶠ α in c.square.thin, ∀ v a, 0 < c.crossTail B₁ C₁ v a → c.Vanishes P₁ α v a := by
  obtain ⟨M, C₁, P₁, m, q, p, l₁, l₂, l₃, -, f₂⟩ := h.exists_fits isOpen_univ (subset_univ _)
  obtain ⟨D, B₁, M₁, d, b, m₁, l₅, l₄, l₆, -, f₁⟩ := Inside.exists_fits (c := c) (P := M) (K := {1}) (B := 0) ⟨m.1.1,
    ⟨isCompact_singleton, continuous_const, le_rfl⟩, h.left, by simpa using fun x k => .symm (.of_lt (h.left.2.2 x) (l₁ x k))⟩ isOpen_univ (subset_univ _)
  replace f₂ := f₂.anti l₆ le_rfl
  have s : tsupport P₁ ⊆ {1}ᶜ := (Zeros.tsupport_subset_of_le p.nonneg l₃).trans (by simpa)
  have pos {P B C} (f : Fits c.square.box P B (Z.adj C)) {x y} (p : 0 < B x) (q : 0 < C y) : 0 < P (x * y) := lt_of_not_ge fun l => by
    have h := c.square.box_le l le_rfl le_rfl (f (x * y) y⁻¹)
    simp only [Flow.adj, inv_inv, mul_inv_cancel_right] at h
    have := Z.exp_pos (x * y); have := Z.exp_pos y⁻¹
    exact absurd ((c.square.isEven.zero p.le (by positivity)).symm.trans h) (by positivity)
  have z : Z.adj B₁ ⊓ C₁ = 0 := funext fun y => le_antisymm (le_of_not_gt fun l => by
    have := pos f₂ (pos f₁ (l₅ 1 rfl) (pos_of_mul_pos_right (lt_min_iff.1 l).1 (inv_pos.2 (Z.exp_pos y)).le)) (lt_min_iff.1 l).2
    exact s (subset_tsupport _ this.ne') (by simp)) (le_min (b.transpose.nonneg y) (q.nonneg y))
  have ev := (thin_le (c := c) d.2 d.nonneg (l₅ 1 rfl)).and (thin_within ((isClosed_tsupport P₁).compl_mem_nhds (s · rfl)))
  refine ⟨Z.adj B₁, C₁, P₁, b.transpose, q, p.within s, by simpa, l₂, l₃, z, fun B C k l l' => ?_,
    ev.mono fun α ⟨l, _, f, _⟩ v a => move b.transpose.1.1 q.1.1 z f m₁.1 p.1 (f₁.anti l le_rfl) f₂⟩
  obtain ⟨α, le, w, f, n⟩ := ev.exists
  have k' : Crossing c.square 0 α P₁ := ⟨.zero, f, p.1, inf_eq_zero w.3 p.nonneg (disjoint_left.2 w.4)⟩
  obtain ⟨H, lt⟩ := (wide_gt (C := c.square) (mass (0 + α + P₁))).exists
  refine sub_nonpos.1 (nonpos_of_mul_nonpos_right (move_len k f m₁.1 p.1 (f₁.anti le l) (f₂.anti le_rfl (adj_mono l')) H).1
    (pos_of_mul_pos_right ?_ H.width_pos.le))
  have := k'.sup_K' H lt; simp only [zero_add] at this
  simpa [exc, sup_comm (H.K P₁), this, (k'.plain H lt).2.2]

end GaussianFoundations.Crossings
