import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.ScalarPoincareSeries

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H α : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

section

variable {J : Jets K P} {I I' : J.Sub} {x y : α → J.Fun} {s t : J.Fun}

theorem mem_closure_of_nhds' {I : AddSubgroup J.Fun} (h : ∀ A : AddSubgroup J.Fun, (A : Set J.Fun) ∈ 𝓝 0 → I ≤ A → s ∈ A) : s ∈ closure (I : Set J.Fun) := by
  refine mem_closure_iff_nhds_zero.2 fun U u => ?_
  obtain ⟨p, -, l⟩ := J.hasBasis_ball.mem_iff.1 u
  obtain ⟨x, a, y, b, rfl⟩ := AddSubgroup.mem_sup.1 (h (J.ball p.1 p.2 ⊔ _) (mem_of_superset (J.ball_mem_nhds p.1 p.2) fun _ => AddSubgroup.mem_sup_left) le_sup_right)
  exact ⟨y, b, l (by simpa only [sub_add_cancel_right] using! neg_mem a)⟩

theorem mem_closure_of_nhds (h : ∀ A : AddSubgroup J.Fun, (A : Set J.Fun) ∈ 𝓝 0 → I.toAddSubgroup ≤ A → s ∈ A) : s ∈ I.topologicalClosure := mem_closure_of_nhds' h

variable (I x s) in
def Conv : Prop := ∀ A : AddSubgroup J.Fun, (A : Set J.Fun) ∈ 𝓝 0 → I.toAddSubgroup ≤ A → ∀ᶠ F : Finset α in atTop, ∑ a ∈ F, x a - s ∈ A

namespace Conv

theorem of_hasSum (h : HasSum y t) (a : ∀ a, x a - y a ∈ I) (b : t - s ∈ I) : Conv I x s := fun A n l =>
  ((tendsto_sub_nhds_zero_iff.2 h).eventually_mem n).mono fun F m => by simpa using add_mem (add_mem (l (sum_mem (t := F) fun k _ => a k)) m) (l b)

theorem map {F} [FunLike F J.Fun J.Fun] [AddMonoidHomClass F J.Fun J.Fun] (h : Conv I x s) (Φ : F) (c : Continuous Φ) (l : ∀ s ∈ I, Φ s ∈ I') :
    Conv I' (Φ <| x ·) (Φ s) := fun A n k => by
  simpa using h (A.comap (Φ : J.Fun →+ J.Fun)) (c.tendsto' 0 0 (map_zero Φ) n) fun s m => k (l s m)

theorem mono (h : Conv I x s) (l : I ≤ I') : Conv I' x s := h.map (1 : J.End) continuous_id l

theorem add (h : Conv I x s) (k : Conv I y t) : Conv I (fun a => x a + y a) (s + t) := fun A n l =>
  ((h A n l).and (k A n l)).mono fun F m => by rw [sum_add_distrib, add_sub_add_comm]; exact add_mem m.1 m.2

theorem congr (h : Conv I x s) (m : s - t ∈ I) : Conv I x t := fun A n l => (h A n l).mono fun F k => by simpa using add_mem k (l m)

theorem unique (h : Conv I x s) (k : Conv I x t) (c : IsClosed (I : Set J.Fun)) : s - t ∈ I := c.closure_subset <| mem_closure_of_nhds fun A n l =>
  let ⟨_, a, b⟩ := ((h A n l).and (k A n l)).exists; by simpa using sub_mem b a

theorem of_comp (e : α ≃ α) (h : Conv I (x <| e ·) s) : Conv I x s := fun A n l =>
  let ⟨F, k⟩ := eventually_atTop.1 (h A n l)
  eventually_atTop.2 ⟨F.map e.toEmbedding, fun G l => by simpa using k (G.map e.symm.toEmbedding) fun a m => by simpa using l (mem_map_of_mem _ m)⟩

end Conv

end

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] {μ : Line P Γ H} {w : ℝ} {l : ℕ} {q : Fin l → σ → H → P → Cl} {ω : P → ℝ≥0}

theorem size_le_ell {a b : ℝ} (l : a < b) : ∀ᶠ i : σ in σ.𝒰, size a i ≤ (ℓ : ℝ≥0) ^ expo b i := (inv_pow_exponent_le_size (neg_lt_neg l)).mono fun i h => by
  rwa [size_neg, inv_pow, inv_le_inv₀ (pow_pos ell_pos _) (size_pos ..)] at h

variable (σ) in
theorem exists_isMult [Nonempty P] (a : Ample ω) (R) : ∀ᶠ R' in atTop, ∀ b t (φ : σ → P → Cl), (∀ i, IsFn ⊥ (φ i)) →
    (∀ᶠ i in σ.𝒰, ∀ z ∈ region P R', ‖φ i z‖₊ ≤ size b i) → ∃ f, IsMult f ∧ (∀ i, IsFn ⊥ (f i)) ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z - φ i z‖₊ ≤ size t i := by
  obtain ⟨⟨R₀, r⟩, _, k⟩ := And.intro (exists_region (Classical.arbitrary P)) (ample_iff.1 a).exists
  obtain ⟨s, -, pk, k⟩ := k R₀
  obtain ⟨θ, m, -⟩ := k _ r
  obtain ⟨τ, nef, low⟩ : ∃ τ : P → ℝ≥0, Nef ⊥ τ ∧ ∀ z, ℓ ≤ τ z * ω z := ⟨_, (Nef.ell 1).mul (pk θ m).inv.nef, fun z => by
    grw [← (pk θ m).le z]; simp [(pk θ m).ne_zero z]⟩
  obtain ⟨C, top⟩ := (nef.mul (a.nef ⊥)).semiample.exists_le R
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt inv_ell_pos C
  filter_upwards [exists_extension σ Unit a R p] with R' ext b t φ fn le
  obtain ⟨w, o, x, y⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop b).and (eventually_gt_atTop (-t)))).exists
  obtain ⟨f, times, -, near⟩ := ext 1 one_pos w o (fun _ => τ) nef.isNef.1 (fun _ => nef.semiample) (fun _ => φ) (.const _) (fun _ => fn) fun _ => by
    filter_upwards [le, size_le_ell x] with i le x z r; grw [le z r, x, low z]; simp
  refine ⟨f (), times.isMult (), (times.isFn · ()), ?_⟩
  filter_upwards [near (), inv_pow_exponent_le_size (neg_lt.1 y)] with i near y z r
  exact (near z r).trans (le_trans (pow_le_pow_left' (by simp only [pow_one, Pi.smul_apply, smul_eq_mul]; grw [top z r, mul_comm, lt.le]) _) y)

variable (net : IsNet μ w q) (o : 0 < w) (pos : ∀ g z, 0 < μ.ω g z)
include net o pos

theorem exists_bezout [Nonempty P] (a : Ample ω) {C} (c : IsCompact C) (R) : ∃ B, ∀ t, ∀ g ∈ C, ∃ f : Fin l → σ → P → Cl,
    (∀ c, IsMult (f c) ∧ (∀ i, IsFn ⊥ (f c i)) ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f c i z‖₊ ≤ size B i) ∧
      ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖1 - ∑ c, f c i z * q c i g z‖₊ ≤ size t i := by
  obtain ⟨R', ext, big⟩ := ((exists_isMult σ a R).and (eventually_ge_atTop R)).exists
  have met := μ.isMetric_ω (σ := σ) pos
  obtain ⟨b, low⟩ := (((IsWeight.const 1).div ((met.power (.expo 1)).mul ((met.power (.expo w)).pow l))).eventually_le R' c).exists
  obtain ⟨B, top⟩ := (eventually_all.2 fun S : Finset (Fin l) => (μ.isNef_term ((Line.const P Γ H 1).isNef (σ := σ) (b + 1)) 1 w #S).1.eventually_le R' c).exists
  refine ⟨B, fun t g m => ?_⟩
  have : ∀ᶠ i in σ.𝒰, ∃ φ : Fin l → {f : P → Cl // IsFn ⊥ f}, ∀ z ∈ region P R', (∀ c, ‖(φ c).1 z‖₊ ≤ size B i) ∧ ‖1 - ∑ c, (φ c).1 z * q c i g z‖₊ ≤ size t i := by
    filter_upwards [net.exact o one_pos (ρ := (Line.const P Γ H 1).weight (b + 1)) (((Line.const P Γ H 1).nef g).nefSeq R' _), low, eventually_all.2 top,
      size_le_ell (lt_add_one b), inv_pow_exponent_le_size (show -(B - t + 1) < t - B by linarith)] with i h low top le small
    obtain ⟨y, x, near⟩ := h (expo (B - t + 1) i) (fun S => if S = univ then 1 else 0) (fun S => by
      split_ifs with e; swap; exact zero_mem _
      exact ⟨isFn_one, fun z r => by
        simpa [e, Line.term_eq, Line.weight] using (div_le_iff₀ (by have := pos g z; positivity)).1 ((low g m z r).trans le)⟩) fun S => by
      rw [koszul, sum_eq_zero fun c _ => by simp [show S.erase c ≠ univ from fun e => S.notMem_erase c (e ▸ mem_univ c)]]; exact zero_mem _
    refine ⟨fun c => ⟨fun z => (-1) ^ #{d | d < c} * y (univ.erase c) z, (isFn_const (pow_mem (neg_mem (one_mem _)) _)).mul (x _).1⟩, fun z r =>
      ⟨fun c => le_trans (by simpa using (x (univ.erase c)).2 z r) (top (univ.erase c) g m z r), le_trans (le_of_eq ?_) (((near univ).2 z r).trans ?_)⟩⟩
    · simp [koszul, mul_right_comm]
    · dsimp only; grw [small, top _ g m z r, ← size_add, sub_add_cancel]
  obtain ⟨φ, h⟩ := this.choice
  obtain ⟨Q, le⟩ := (eventually_all.2 fun k => (net.power k).1.1.eventually_le R c).exists
  choose f mult fn near using fun c => ext B (B ⊓ (t - Q)) (φ · c) (φ · c |>.2) (h.mono fun i h z r => (h z r).1 c)
  refine ⟨f, fun c => ⟨mult c, fn c, ?_⟩, ?_⟩
  · filter_upwards [h, near c] with i h near z r
    simpa using ultra_add ((near z r).trans (size_mono inf_le_left)) ((h z (region_mono big r)).1 c)
  filter_upwards [h, eventually_all.2 near, eventually_all.2 (le · g m)] with i h near le z r
  rw [← sub_sub_sub_cancel_right _ _ (∑ c, (φ i c).1 z * q c i g z), ← sum_sub_distrib]
  exact ultra_sub (h z (region_mono big r)).2 (ultra_sum fun c _ => by grw [← sub_mul, nnnorm_mul, near c z r, le c z r, inf_le_right, ← size_add, sub_add_cancel])

theorem mem_of_net [Nonempty P] [OpensMeasurableSpace H] (a : Ample ω) {L : Cuts K P H} {I : L.Sub} (closed : IsClosed (I : Set L.Fun))
    (ideal : ∀ f, IsTimes f → ∀ Z, MeasurableSet Z → ∀ s ∈ I, L.only Z (L.times f s) ∈ I) {s} (h : ∀ c, L.times (q c) s ∈ I) : L.only .univ s ∈ I := by
  refine closed.closure_subset (mem_closure_of_nhds fun A n le => ?_)
  obtain ⟨⟨R, t⟩, -, ball⟩ := L.hasBasis_ball.mem_iff.1 n
  obtain ⟨⟨b, bdd⟩, B, bez⟩ := And.intro (s.exists_bdd (R + 1 + 1)) (exists_bezout net o pos a L.bounded (R + 1))
  have fn (c) := (net.power c).1.1
  obtain ⟨π, win, near⟩ := ((steps_mem L.isOpen_window.measurableSet).and (eventually_all.2 fun c => (fn c).times_sub_approx L (R + 1) b (t - B))).exists
  rw [← mix_const (π := π)]
  refine mix_mem fun g m => ?_
  obtain ⟨f, k, one⟩ := bez (t - b) _ (subset_closure ((win g).2 m))
  have y := π.measurableSet_fiber (π g)
  have prod (c) : IsMult fun i => f c i * q c i (π g) := (k c).1.mul ((fn c).isMult (π g))
  have this (c) : L.only (π ⁻¹' {π g}) (L.mul (fun i => f c i * q c i (π g)) s) ∈ A := by
    have x := ball (a := L.only (π ⁻¹' {π g}) _) (only_mem_ball _ (sub_add_cancel t B ▸
      Jets.Bdd.mul_of_le (near c s bdd) (k c).1 ((k c).2.2.mono fun i h z r => h z (region_mono R.le_succ r))))
    have z := le (ideal _ (.of_isMult (k c).1 (k c).2.1) _ y _ (h c))
    rw [times_const, Module.End.mul_apply, only_only y .univ, Set.inter_univ] at z
    simpa only [map_sub, sub_sub_cancel, only_mul _ (k c).1, approx, only_mix (π := π) y (a := π g) fun _ => id, Jets.mul_mul (k c).1 ((fn c).isMult (π g)),
      Module.End.mul_apply] using sub_mem z x
  have oper : IsOper fun i x => ∑ c, f c i * q c i (π g) * x := by convert IsOper.sum (s := univ) fun c _ => (prod c).isOper; exact Finset.sum_apply ..
  have mult : IsMult fun i z => 1 - ∑ c, f c i z * q c i (π g) z := by
    convert (IsTimes.one.sub (.sum (s := univ) fun c _ => (IsTimes.of_isMult (k c).1 (k c).2.1).mul (fn c))).isMult (π g); simp
  have x := (bdd.mono (R + 1).le_succ le_rfl).mul_of_le mult (one.mono fun i h z r => h z (region_mono R.le_succ r))
  rw [add_sub_cancel, show L.mul _ = 1 - ∑ c, L.mul fun i => f c i * q c i (π g) by
    simp only [Jets.mul]; rw [← Jets.app_sum fun c _ => (prod c).isOper, ← Jets.app_id, ← Jets.app_sub .id oper]; congr 1; ext; simp [sub_mul, sum_mul]] at x
  simpa using add_mem (ball (only_mem_ball (π ⁻¹' {π g}) x)) (sum_mem (t := univ) fun c _ => this c)

end

end SteinbergForms.Lam.Graphs
