import Gln.GaussianModel.SteinbergForms.Canonical.Separation.DeepToGaussVertices

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric IsLabel)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ P Γ : Type} [Finite ι] [Finite κ] [Group Γ] {T : Set Site} {c ε : ℝ}

theorem dep_le_image {f : K.Map ι κ} {A B M} (p : 0 ≤ c) (i : f.act (ball 0) ≤ ball 0) (l : f.act (sub A) ≤ sub B) (e : exc ⊤ A = exc ⊤ B) (j : M ≤ ball 0) :
    dep c M (sub A) ≤ dep c (f.act M) (sub B) + dep c (ball 0) (f.act (ball 0) ⊔ sub B) := by
  have k := dep_core p (act_le_iff.1 (l.trans (le_sup_right (a := ball c)))) le_rfl M
  rw [← dep_act i j, ← dep_act i le_rfl, e, ← dep_ball p, dep_split i i (sub B)] at k; linarith

theorem act_diag_ball (a : Bop K) : (diag ι (Bop.val a)).act (ball 0) = a.lattice.pow ι := by
  have p : (ball 0 : K.Mod ι) = .pow ι (ball 0) := by simp
  have e (x i) : (fun _ => sub.onMap (diag ι (Bop.val a)) x i) = sub.onMap (Bop.val a) fun _ => x i := by simp [Maass.Reduction.ValuationRanks.Valuations.diag_eq]
  refine le_antisymm (act_le_iff.2 fun x m => (mem_preact _).2 (mem_pow.2 fun i => (mem_act _).2 ⟨_, mem_pow.1 (p.le m) i, (e ..).symm⟩)) fun x m => ?_
  choose v m k using fun i => (mem_act _).1 (mem_pow.1 m i)
  exact (mem_act _).2 ⟨(v · ()), p.ge (mem_pow.2 m), funext fun i => congrFun ((e (v · ()) i).trans (k i)) ()⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {𝒯 : Y.Toric Γ} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {F : Framed Y V pt}
  {𝓐 : FunctionFieldWithConstants K Y.Pt} {A : Set Y.Pt} {e f : Y.Pt → Bop K} {b b' w : Fin 2 → ℝ} (h : IsLabel 𝒯 A e b c)
include h

theorem label_values : ∀ᶠ y in Y.gauss.mean.ae, (y ∈ A → (e y).lattice = ball 0) ∧ (y ∉ A → (e y).lattice ≤ ball c) := Cover.Points.ray_zero 𝒯 ▸ h.values le_rfl

theorem label_op {u} (l : u + b ≤ w) : ToricFrameIntegralForm Y (std n u) (std n w) e :=
  .mono ⟨h.form.acts _, std_toric u, add_mem (std_toric u) (std_toric b), Cover.Points.ray_zero 𝒯 ▸ h.le_ball le_rfl⟩ (std_toric w) (by simpa using std_le l)

theorem label_jet (E) : productValuationModule Y.gauss (std n w) (std n b) e c ≤ ((Y.gauss.onJets E e).comp (Y.gauss.jet _ E)).submodulePreimage (ball c) := by
  have t := add_mem (std_toric (n := n) w) (std_toric b)
  grw [← Y.gauss.jet_act E (h.form.acts _).1 h.form.2, preact_comp, productValuationModule, inf_le_right]
  exact preact_mono _ (act_le_iff.1 (by grw [above_gauss t, act_twist, lat_le_ball, jet_le_lat t, lat_le_ball]; simp))

variable (pure : Untrapped F 𝓐) (off : Off T e)
include pure off

theorem Slides.fibres {X X'} (σ : Side F w T) (s : Slides T F X X') (i : X ≤ ball 0) (j : X' ≤ lat (Y.frame _)) (lt : len X' (productValuationModule Y.gauss _ (std n b) e c) < ε) :
    ∀ᶠ ψ in G.thin, rk (Y.frame (std n 1)) * Y.gauss.mean (A.indicator fun y => dep c X (sub (kern F (std n w) ψ y))) ≤ ε * ν F ψ := by
  by_contra k
  have := frequently_iff_neBot.1 (not_eventually.1 k)
  obtain ⟨l, _, g, t⟩ := @Side.exists_good _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ pure _ this inf_le_left
  obtain ⟨v, small, k⟩ := (((s.le g c).3 _ (sub_pos.2 lt)).and (t (mem_inf_of_right (mem_principal_self _)))).exists
  have op := label_op h (u := 0) le_rfl
  have eq (x : Bop K) : Bop.toMap (Matrix.diagonal fun _ : Fin (Y.dim (std n w)) => x) = diag _ (Bop.val x) := by
    ext _ k; simp only [Bop.toMap, diag_apply]; simp; rw [Fintype.sum_eq_single k fun j h => by simp [h.symm]]; simp
  have val := Valued.toMap (Y := Y) (Matrix.diagonal fun _ : Fin (Y.dim (std n w)) => e) fun k j => by
    rw [Matrix.diagonal_apply]; split; exacts [⟨_, Fibre.integral_iff.1 op.integral, height_toric (sub_mem op.target op.source), op.off⟩, ⟨0, .zero, by simp⟩]
  simp only [Matrix.diagonal_map Y.gauss.value_zero, Matrix.diagonal_map (f := fun a : Y.Pt → Bop K => a _) rfl, eq] at val
  set d := diag (Fin (Y.dim (std n w))) (Bop.val (Y.gauss.value e))
  have int : (Y.gauss.value e).lattice ≤ ball 0 := by
    simpa only [height_toric (sub_mem op.target op.source), sub_self] using (Y.gauss.vanishes_iff_value op.mem op.off).1 op.integral.vanishes
  have low : twist c (lat (Y.frame (std n (w + 1)))) ≤ productValuationModule Y.gauss _ (std n b) e c := by rw [← above_gauss (std_toric _), ← Cover.Points.ray_zero 𝒯]; exact h.above_le le_rfl
  have b₁ : X' ≲ productValuationModule Y.gauss _ (std n b) e c := by within
  have o : Lies Tᶜ (productValuationModule Y.gauss (std n (w + 1)) (std n b) e c) := Class.inf _ (σ.lies (lies_sub.2 (Y.on_frame _))) <|
    lies_preact (On.mono ((h.form.acts _).on off) (by have := σ.apart; grind)) (σ.lies (by have := Y.gauss.lies_lattice (std n (w + 1) + std n b); unfold above; sites))
  have b₂ : v.times X' ≲ v.times (productValuationModule Y.gauss _ (std n b) e c) := by have := v.on; have := s.2; rw [v.times_eq o, v.times_eq s.2]; exact .product .rfl b₁
  have key : v.times (productValuationModule Y.gauss _ (std n b) e c) ⊔ σ.null c v.ψ ≤ upon Y (w + 1) (std n 1) (d.submodulePreimage (ball c ⊔ sub (value Y (σ.Z v.ψ)))) := by
    refine sup_le (fun x m => (mem_right_preact _).2 fun j => (mem_preact _).2 (SetLike.le_def.1 le_sup_left ?_)) (inf_le_left.trans ?_)
    · have p (ι) [Finite ι] : (ball c : K.Mod ι) = .pow ι (ball c) := by simp
      rw [p]; refine mem_pow.2 fun k => ?_
      simpa [d, Maass.Reduction.ValuationRanks.Valuations.diag_eq] using mem_pow.1 ((p _).le ((mem_preact _).1
        (label_jet h (std n 1) (mem_right.1 m.2 k)))) j
    unfold upon; gcongr
    rw [← act_le_iff, act_sup, act_sub]
    exact sup_le_sup (act_ball_le (by grw [act_diag_ball, int]; simp) c) (sub.mono ((val.graph.relImage (σ.reads _)).mono (σ.reads _) fun y =>
      Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Maass.Reduction.ValuationRanks.Valuations.diag_mem (On.indep_compl (σ.on_Z ..) (off y)) m)))
  refine k (le_trans (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono_ae ((label_values h).mono fun y values => ?_)) (rk_nonneg _))
    ((dep_thin (((Weighs.ball c).sup (σ.reads v.ψ).weighs).weighs_preact val.graph) h.pos σ.one_le (move_le_ball.2 i) (σ.lies_move s.1)).ge.trans ?_))
  · refine Set.indicator_apply_le' (fun m => ?_) fun _ => dep_nonneg ..
    have u : (diag (Fin (Y.dim (std n w))) (Bop.val (e y))).act (ball 0) = ball 0 := by rw [act_diag_ball, values.1 m]; simp
    have := dep_le_image h.pos.le u.le (diag_act_le (off y) (lies_sub.2 (σ.on_Z v.ψ y)) (values.1 m).le) rfl (move_le_ball (g := σ.g).2 i)
    rwa [u, dep_of_le (M := ball 0) (inf_le_left.trans (le_sup_of_le_right le_sup_left)), add_zero, dep_act u.le (move_le_ball.2 i), Side.Z, ← move_sub, dep_move, move_sub] at this
  beta_reduce at small
  have b₃ := (s.le g c).2 v
  refine (dep_eq (σ.copy_le i s.1) _).trans_le ((len_mono_right _ (le_sup_of_le_right (key.trans (by unfold upon; gcongr; exact le_sup_right))) (b₃.trans (b₂.sup_sup .rfl))).trans ?_)
  grw [len_triangle _ _ _ b₃ (b₂.sup_sup .rfl), small, len_sup_right _ _ _ b₂, v.len_times s.2 o b₁, v.rk_le]
  exacts [by linarith, len_nonneg ..]

set_option maxHeartbeats 400000 in
theorem vanish (k : IsLabel 𝒯 Aᶜ f b' c) (one : 1 ≤ c) (l : 1 + b' ≤ w) (side : ∀ w, (std n w).Ample → Nonempty (Side F w T)) (caught : ∀ ε > 0, Caught T F e b w c ε) :
    Small G.thin (ν F) fun ψ => Y.gauss.mean (A.indicator fun y => dep c (img Y (std n 1) _ f) (sub (kern F (std n w) ψ y))) := fun ε₀ _ => by
  obtain ⟨ε, p, rfl⟩ : ∃ ε > 0, 3 * ε = ε₀ := ⟨ε₀ / 3, by positivity, by ring⟩
  have u := Filling.Divisor.ample_std (n := n)
  have r := Y.rk_frame_pos u
  obtain ⟨η, q, gen⟩ := pure.generates u c one ε p
  obtain ⟨δ, z, δη, δε⟩ := ((eventually_le_nhds q).and (eventually_lt_nhds (mul_pos r p))).exists_gt
  obtain ⟨B, D, t, d, le, X, X', s, i, j, small⟩ := caught δ z
  have amp : (std n w).Ample := fun m => by have := l m; have := k.nonneg m; simp at *; linarith
  have amp' : D.Ample := by simpa [Filling.Divisor.Ample, d] using amp
  obtain ⟨σ⟩ := side B fun m => (amp' m).trans_le (Filling.Divisor.deg_le le m)
  obtain ⟨a, _, inv, oa, ob⟩ := Y.exists_unit (D := D - std n w) (by simp [d]) Y.countable
  have op : ToricFrameIntegralForm Y (std n w) D a := ⟨⟨inv.1.1, oa⟩, std_toric _, t, by
    simpa only [height_toric (sub_mem t (std_toric w)), sub_self] using (Y.gauss.vanishes_iff_ae inv.1.1).1 (Fibre.integral_iff.2 inv.1).vanishes⟩
  have opf := label_op k l
  have big := op.mono (std_toric B) le
  have all : img Y (std n w) (std n B) a = img Y D _ 1 := by
    rw [← one_mul a, ← act_img (.one le) op.1, img_eq op.1, img_eq (.one le), ← Y.gauss_lattice, inv.act_lattice _ (by simp [d]) oa ob, Y.gauss_lattice]
  let φ := (Y.act _ (std n B) a).comp (Y.act (std n 1) (std n w) f)
  have int : φ.act (ball 0) ≤ ball 0 := (act_comp ..).trans_le ((act_mono _ opf.le_ball).trans big.le_ball)
  have full : dep c (lat (Y.frame _)) (lat (Y.frame _) ⊓ φ.submodulePreimage (ball c ⊔ X)) ≤ η := by
    refine (dep_le_add _ _ (φ.submodulePreimage (ball c ⊔ X))).trans ?_
    rw [sup_eq_right.2 (act_le_iff.1 ((act_ball_le int c).trans le_sup_left)), dep_of_le (inf_le_left.trans le_sup_right), ← dep_act int (lat_le_ball _)]
    refine le_trans (add_le_add (dep_mono ?_ le_rfl) (len_nonneg ..)) (small.trans δη)
    rw [act_comp, ← one_mul a, (Frames.Acts.one le).act_mul op.1, act_comp]
    refine act_mono _ (le_inf ((act_mono _ (img_eq opf.1 ▸ opf.le_ball)).trans op.le_lat) (le_inf (op.1.act_le_sub _) (act_le_iff.1 ?_)))
    have m := (h.form.acts D).mul (op.1.mul opf.1)
    rw [← act_comp _ (Y.act _ D a), ← op.1.act_mul opf.1, ← act_comp, ← (h.form.acts D).act_mul (op.1.mul opf.1), above_gauss (add_mem t (std_toric b)), ← Y.gauss_lattice, ← Y.gauss_lattice]
    refine Y.gauss.act_le ((Y.gauss.vanishes_iff_ae m.1).2 ?_) m.2
    filter_upwards [label_values h, label_values k, op.ae, opf.ae] with y x z ia i
    rw [height_toric (sub_mem (add_mem t (std_toric b)) (std_toric 1)), sub_zero]
    by_cases m : y ∈ A
    exacts [lattice_mul (x.1 m).le (lattice_mul (u := c) ia (z.2 (not_not.2 m))), lattice_mul (x.2 m) (lattice_mul (u := 0) ia i)]
  filter_upwards [gen _ inf_le_left full, pure.spans t amp' le one ε p, eventually_excess_top_kernel_eq F amp, eventually_excess_top_kernel_eq F σ.ample,
    s.fibres h pure off σ i j (((le_add_of_nonneg_left (dep_nonneg ..)).trans small).trans_lt δε)] with ψ gen spans x z fib
  rw [mul_assoc, mul_le_mul_iff_right₀ r] at fib
  refine le_trans ?_ ((add_le_add (add_le_add gen fib) spans).trans_eq (by ring))
  rw [← Weight.map_add, ← Weight.map_add]
  refine Y.gauss.mean.mono fun y => Set.indicator_apply_le' (fun m => ?_) fun m => by simp [m, add_nonneg, dep_nonneg]
  have k := image_kern F big.1 amp σ.ample ψ y
  grw [Set.indicator_of_mem m, dep_le_image h.pos.le big.le_ball ((act_sub ..).trans_le (sub.mono k)) ((x y).trans (z y).symm) opf.le_ball, ← all,
    dep_le_sup i, ← dep_image_le int le_rfl, ← act_comp]
  gcongr ?_ + _ + _
  grw [act_sup, act_inf_preact, inf_le_right, act_sub, Lin.Map.image_comp, image_kern F opf.1 u amp, k, sup_assoc, dep_sup_ball]

end SteinbergForms.Canonical.Labels
