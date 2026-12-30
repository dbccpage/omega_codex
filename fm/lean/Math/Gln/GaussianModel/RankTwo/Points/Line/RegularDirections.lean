import Gln.GaussianModel.RankTwo.Points.Line.LiouvilleInequality

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι κ α : Type} [Finite ι] [Finite κ] {A A' : Qbar → L.Sub ι} {E : Qbar → L.Sub κ}
  {w s n n' ε ε' δ δ' γ h : ℝ} {z : Qbar}

theorem exists_finset {P : α → Prop} {b : ℝ} (H : ∀ T : Finset α, (∀ z ∈ T, ¬P z) → #T ≤ b) : ∃ T : Finset α, #T ≤ b ∧ ∀ z ∉ T, P z := by
  have f : {z | ¬P z}.Finite := Set.not_infinite.1 fun i => by
    obtain ⟨n, l⟩ := exists_nat_gt b
    obtain ⟨T, s, rfl⟩ := i.exists_subset_card_eq n
    exact (H T s).not_gt l
  exact ⟨f.toFinset, H _ (by simp), by simp⟩

namespace Regular

theorem mono (r : Regular W A ε δ z) (p : 0 < ε') (l : ε' ≤ ε) (k : δ ≤ δ') : Regular W A ε' δ' z :=
  Eventually.mono r fun _ h => (distAt_smul_mono _ _ (meet_nonneg W) (by positivity) (by gcongr)).trans (h.trans k)

theorem dist_le (r : Regular W A ε δ z) (p : 0 < ε) : ∀ᶠ ζ : ℕ in atTop, dist (red ((2 * ε) • meet W z ζ) (A z)) (red _ (A ζ)) ≤ δ := by
  filter_upwards [r, posDiv_meet W z (mul_pos two_pos p)] with ζ h o using distAt_eq o (A z) _ ▸ h

theorem abs_rk_sub_le (r : Regular W A ε δ z) (p : 0 < ε) : ∀ᶠ ζ : ℕ in atTop, |rk (A z) - rk (A ζ)| ≤ δ :=
  (r.dist_le p).mono fun _ h => by simpa using (GaussianFoundations.abs_rk_sub_le ..).trans h

theorem nonneg (r : Regular W A ε δ z) (p : 0 < ε) : 0 ≤ δ := (abs_nonneg _).trans (r.abs_rk_sub_le p).exists.choose_spec

theorem abs_sub_le (r : Regular W A ε δ z) (p : 0 < ε) {t} (l : Tendsto (fun ζ : ℕ => rk (A ζ)) atTop (𝓝 t)) : |rk (A z) - t| ≤ δ :=
  le_of_tendsto (l.const_sub _).abs (r.abs_rk_sub_le p)

theorem rk_inf_le (r : Regular W A ε δ z) (p : 0 < ε) (K) (g : 0 < γ) : ∀ᶠ ζ : ℕ in atTop, rk (A ζ ⊓ K) ≤ rk (A z ⊓ K) + δ + γ := by
  filter_upwards [r.dist_le p, eventually_exc_le_exc_red W z (mul_pos two_pos p) (A z) K g] with ζ d e
  generalize (2 * ε) • meet W z ζ = V at d e
  have a := rk_mono ((red V).inf_le (A ζ) K)
  grw [rk_le_rk_add_excess (red V (A ζ) ⊓ _) (red V (A z) ⊓ red V K), excess_inf_right_le, excess_le_dist₂, dist_comm] at a
  simp only [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at a e; linarith

theorem const (p : 0 < ε) (K : L.Sub ι) : Regular W (fun _ => K) ε 0 z := (posDiv_meet W z (mul_pos two_pos p)).mono fun _ o => (distAt_self o K).le

theorem perm (r : Regular W A ε δ z) (g) : Regular W (fun z => perm g (A z)) ε δ z := by simpa only [Regular, distAt_perm]

theorem prod (r : Regular W A ε δ z) (r' : Regular W E ε δ' z) (p : 0 < ε) : Regular W (fun z => (A z).prod (E z)) ε (δ + δ') z := by
  filter_upwards [r, r', posDiv_meet W z (mul_pos two_pos p)] with ζ h h' o
  grw [distAt_prod o, h, h']

theorem sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, Qbar → L.Sub (ι a)} {δ : α → ℝ} (r : ∀ a, Regular W (A a) ε (δ a) z) (p : 0 < ε) :
    Regular W (fun z => .sigma fun a => A a z) ε (∑ a, δ a) z := by
  filter_upwards [eventually_all.2 r, posDiv_meet W z (mul_pos two_pos p)] with ζ h o
  exact (distAt_sigma o ..).trans_le (sum_le_sum fun a _ => h a)

end Regular

namespace IsRational

theorem mono (r : IsRational W w s n A) (l : n ≤ n') : IsRational W w s n' A :=
  have := r.pos
  have := this.trans_le r.le
  ⟨r.pos, r.le, r.nonneg.trans l, fun p o => (r.regular p o).imp fun _ h => ⟨h.1.trans (by gcongr), fun z m => (h.2 z m).mono (by positivity) le_rfl (by gcongr)⟩,
    fun p => (r.degree p).mono fun _ ⟨X, b, d, h⟩ => ⟨X, b, d, h.trans (by gcongr)⟩⟩

theorem const (p : 0 < w) (l : w ≤ s) (K : L.Sub ι) : IsRational W w s 0 fun _ => K := by
  refine ⟨p, l, le_rfl, fun q _ => ⟨∅, by simp, fun z _ => by simpa using Regular.const (mul_pos q p) K⟩, fun q => ?_⟩
  obtain ⟨X, b, d⟩ := Degrees.dense.exists_dist_lt K q
  exact (eventually_le_log (ht X) q).mono fun _ h => ⟨X, b, dist_comm K X ▸ d.le, by simpa⟩

theorem perm (r : IsRational W w s n A) (g) : IsRational W w s n fun z => perm g (A z) :=
  ⟨r.pos, r.le, r.nonneg, fun p o => (r.regular p o).imp fun _ h => ⟨h.1, fun z m => (h.2 z m).perm g⟩,
    fun p => (r.degree p).mono fun _ ⟨X, b, d, h⟩ => ⟨GaussianFoundations.perm g X, by simpa, by simpa, by rwa [ht_perm g b]⟩⟩

theorem prod (r : IsRational W w s n A) (r' : IsRational W w s n' E) : IsRational W w s (n + n') fun z => (A z).prod (E z) := by
  classical
  refine ⟨r.pos, r.le, add_nonneg r.nonneg r'.nonneg, fun p o => ?_, fun p => ?_⟩
  · obtain ⟨⟨T, c, k⟩, T', c', k'⟩ := And.intro (r.regular p o) (r'.regular p o)
    refine ⟨T ∪ T', by grw [card_union_le]; push_cast; linarith, fun z m => ?_⟩
    rw [notMem_union] at m; rw [add_mul]
    exact (k z m.1).prod (k' z m.2) (mul_pos p r.pos)
  · filter_upwards [r.degree (half_pos p), r'.degree (half_pos p)] with ζ ⟨X, b, d, h⟩ ⟨X', b', d', h'⟩
    refine ⟨X.prod X', Bdl.prod b b', ?_, by rw [ht_prod b b']; linarith⟩
    grw [Lin.Sub.prod, Lin.Sub.prod, dist_inf_inf, dist_comap_le, dist_comap_le]; linarith

theorem sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, Qbar → L.Sub (ι a)} {n : α → ℝ} (p : 0 < w) (l : w ≤ s)
    (r : ∀ a, IsRational W w s (n a) (A a)) : IsRational W w s (∑ a, n a) fun z => .sigma fun a => A a z := by
  classical
  refine ⟨p, l, sum_nonneg fun a _ => (r a).nonneg, fun q o => ?_, fun {η} q => ?_⟩
  · choose T c k using fun a => (r a).regular q o
    simp only [sum_mul]
    exact ⟨univ.biUnion T, by grw [card_biUnion_le]; push_cast; gcongr; apply c, fun z m => .sigma (fun a => k a z (by grind)) (mul_pos q p)⟩
  · obtain ⟨γ, g, k⟩ := exists_pos_mul_lt q (Fintype.card α)
    filter_upwards [eventually_all.2 fun a => (r a).degree g] with ζ h
    choose X b d h using h
    refine ⟨.sigma X, Bdl.sigma b, ?_, ?_⟩
    · grw [dist_sigma, d]; simpa using k.le
    · grw [ht_sigma b, h, ← k]; simp [← sum_mul, sum_add_distrib]

theorem exists_loss (r : IsRational W w s n A) (f : Mat ι κ) (p : 0 < h) (o : h ≤ 1) : ∃ T : Finset Qbar, #T ≤ (3 * n + 2) * (s / w / h ^ 2) ∧
    ∀ z ∉ T, ∀ᶠ ζ : ℕ in atTop, let V := (2 * (h * w)) • meet W z ζ; dist (red V (A z)) (red V (A ζ)) + loss V f (A z) + loss V f (A ζ) ≤ (3 * n + 2) * √h := by
  classical
  have ⟨q, l, n0, _, _⟩ := r
  have s0 := q.trans_le l
  obtain ⟨T, c, k⟩ := r.regular p o
  set t := fun z => rk ((A z).map f)
  set u := limsup (fun ζ : ℕ => t ζ) atTop
  obtain ⟨T', c', k'⟩ := exists_finset (P := fun z => z ∉ T → u ≤ t z + (n + 1) * √h) (b := (n + 1) * (s / w / h ^ 2)) fun S bad => by
    push Not at bad
    obtain ⟨γ, g, g'⟩ := exists_between (show 0 < min (√h / 6) (s / 2) by positivity)
    rw [lt_min_iff] at g'
    have often : ∃ᶠ ζ : ℕ in atTop, u - γ < t ζ := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le _ fun _ => rk_nonneg _) (sub_lt_self _ g)
    obtain ⟨ζ, a, ⟨X, b, d, e⟩, reg, sum, pos⟩ := (often.and_eventually ((r.degree g).and ((S.eventually_all.2 fun z m => (k z (bad z m).1).dist_le (by positivity)).and
      ((sum_loss W (Set.injOn_id (S : Set Qbar)) (θ := fun _ => 2 * (h * w)) (by intros; positivity) f g).and (tendsto_log.eventually_gt_atTop 0))))).exists
    have sum := le_of_mul_le_mul_right ((sum X b).trans (le_trans (by
      linarith [ht_nonneg (Bdl.map (f := f) b), ht_nonneg (Bdl.inf b (Bdl.comap (f := f) Bdl.bot))]) e)) pos
    have : #S * (h * w * √h) ≤ ∑ z ∈ S, 2 * (h * w) * loss ((2 * (h * w)) • meet W (id z) ζ) f X := by
      rw [← nsmul_eq_mul]; refine card_nsmul_le_sum _ _ _ fun z m => ?_
      have reg := reg z m
      rw [id]; generalize (2 * (h * w)) • meet W z ζ = V at reg
      have : √h / 2 ≤ loss V f X := by
        rw [dist_comm] at reg; unfold loss
        linarith [(bad z m).2, rk_map_le_dist f (A ζ) X, rk_map_le_dist f (red V X) (red V (A ζ)), rk_map_le_dist f (red V (A ζ)) (red V (A z)),
          (red V).dist_le X (A ζ), dist_comm X (A ζ), sub_nonneg.1 (loss_nonneg V f (A z))]
      grw [← this]; linarith
    have le : h ≤ √h := le_sqrt_of_sq_le (by nlinarith)
    grw [← le] at this
    field_simp; linarith
  refine ⟨T ∪ T', by grw [card_union_le]; push_cast; linarith [show 0 ≤ (n + 1) * (s / w / h ^ 2) by positivity], fun z m => ?_⟩
  rw [notMem_union] at m
  have g : 0 < √h / 3 := by positivity
  filter_upwards [(k z m.1).dist_le (by positivity), eventually_loss W z (θ := 2 * (h * w)) (by positivity) f (A z) g,
    eventually_lt_of_limsup_lt (lt_add_of_pos_right u g) (isBoundedUnder_of ⟨_, fun _ => rk_le_card _⟩)] with ζ d e a
  generalize (2 * (h * w)) • meet W z ζ = V at d e
  simp only [loss] at e ⊢
  linarith [k' z m.2 m.1, rk_map_le_dist f (red V (A z)) (red V (A ζ))]

theorem of_loss {μ : Type} [Finite μ] (r : IsRational W w s n A) (f : Mat ι κ) {Φ : L.Sub ι → L.Sub μ} {Ψ : ∀ V : L.Div, (Red V).Sub ι → (Red V).Sub μ}
    (b : ∀ X, Bdl X → Bdl (Φ X) ∧ ht (Φ X) ≤ ht X) (d : ∀ X X', dist (Φ X) (Φ X') ≤ dist X X') (d' : ∀ V X X', dist (Ψ V X) (Ψ V X') ≤ dist X X')
    (e : ∀ V X, loss V f X = dist (red V (Φ X)) (Ψ V (red V X))) : IsRational W w s (3 * n + 2) fun z => Φ (A z) := by
  have r' := r.mono (n' := 3 * n + 2) (by linarith [r.nonneg])
  refine ⟨r.pos, r.le, r'.nonneg, fun {h} p o => (r.exists_loss f p o).imp fun T k => ⟨k.1, fun z m => ?_⟩,
    fun p => (r'.degree p).mono fun _ ⟨X, x, k, l⟩ => ⟨Φ X, (b X x).1, (d ..).trans k, (b X x).2.trans l⟩⟩
  filter_upwards [k.2 z m, posDiv_meet W z (mul_pos two_pos (mul_pos p r.pos))] with ζ k o
  generalize (2 * (h * w)) • meet W z ζ = V at k o
  simp only [e, distAt_eq o] at k ⊢
  linarith [dist_triangle4_right (red V (Φ (A z))) (red V (Φ (A ζ))) (Ψ V (red V (A z))) (Ψ V (red V (A ζ))), d' V (red V (A z)) (red V (A ζ))]

theorem map (r : IsRational W w s n A) (f : Mat ι κ) : IsRational W w s (3 * n + 2) fun z => (A z).map f :=
  r.of_loss f (fun _ b => ⟨Bdl.map b, ht_map_le f b⟩) (dist_map_le f) (fun _ => dist_map_le f) fun _ _ => (loss_eq_map ..).trans (dist_comm ..)

theorem inf_ker (r : IsRational W w s n A) (f : Mat ι κ) : IsRational W w s (3 * n + 2) fun z => A z ⊓ .ker f :=
  r.of_loss f (Φ := (· ⊓ .ker f)) (Ψ := fun _ => (· ⊓ .ker f)) (fun _ b => ⟨by in_class, ht_inf_neutral b (by in_class)⟩)
    (fun _ _ => (dist_inf_inf ..).trans (by simp)) (fun _ _ _ => (dist_inf_inf ..).trans (by simp)) fun _ _ => loss_eq_ker ..

theorem relImage (r : IsRational W w s n A) (K : L.Sub (ι ⊕ κ)) : IsRational W w s (9 * n + 8) fun z => K.relImage (A z) := by
  convert (((const r.pos r.le K).prod r).inf_ker (Mat.fst.comp .fst + .snd)).map (Mat.snd.comp .fst) using 1
  · ring
  · simp only [← Lin.Sub.map_map, Lin.Sub.map_fst_fibre]; simp only [Lin.Sub.relImage, inf_comm]

theorem inf (r : IsRational W w s n A) (r' : IsRational W w s n' A') : IsRational W w s (9 * (n + n') + 8) fun z => A z ⊓ A' z := by
  convert ((r.prod r').inf_ker ((1 : Mat ι ι).comp .fst + .snd)).map .fst using 1
  · ring
  · simp [Lin.Sub.map_fst_fibre]

theorem inf_const (r : IsRational W w s n A) (K) : IsRational W w s (9 * n + 8) fun z => A z ⊓ K := by simpa using r.inf (const r.pos r.le K)

theorem sup (r : IsRational W w s n A) (r' : IsRational W w s n' A') : IsRational W w s (3 * (n + n') + 2) fun z => A z ⊔ A' z := by
  simpa only [Lin.Sub.sup_eq_map] using (r.prod r').map _

theorem tendsto (r : IsRational W w s n A) : Tendsto (fun ζ : ℕ => rk (A ζ)) atTop (𝓝 (limitRk A)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε p => ?_)
  obtain ⟨h, g, l⟩ := exists_pos_mul_lt (half_pos p) n
  obtain ⟨T, -, k⟩ := r.regular (h := min (h ^ 2) 1) (by positivity) inf_le_right
  obtain ⟨z, m⟩ := T.exists_notMem
  obtain ⟨N, k⟩ := eventually_atTop.1 ((k z m).abs_rk_sub_le (by have := r.pos; positivity))
  have : n * √(min (h ^ 2) 1) ≤ n * h := by have := r.nonneg; grw [min_le_left, sqrt_sq g.le]
  exact ⟨N, fun ζ l => by have := k N le_rfl; have := k ζ l; rw [Real.dist_eq]; grind⟩

theorem exists_regular (r : IsRational W w s n A) (p : 0 < h) (o : h ≤ 1) :
    ∃ T : Finset Qbar, #T ≤ n * (s / w / h ^ 2) ∧ ∀ z ∉ T, Regular W A (h * w) (n * √h) z ∧ |rk (A z) - limitRk A| ≤ n * √h :=
  (r.regular p o).imp fun _ h => ⟨h.1, fun z m => ⟨h.2 z m, (h.2 z m).abs_sub_le (mul_pos p r.pos) r.tendsto⟩⟩

end IsRational
end RankTwoForms.Points.Line
