import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SkodaMonomials

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g r : Point} {W : Stage F} {a c : ι → Deg H}
  {N : W.Sub} {I J : W.Part} {𝒟 : Family W} {η : ℝ}

open Stage

theorem Frame.deg_smul (q : ℚ≥0) (g n) : F.deg (q • g) n = (q : ℝ) • F.deg g n := by simp [deg, Finset.smul_sum, smul_smul]

theorem Frame.Above.add_tiny (h : F.Above a) (t : F.Tiny (c - a)) : F.Above c :=
  let ⟨_, p, h⟩ := h; ⟨_, half_pos p, (h.and (t _ (half_pos p))).mono fun _ k => conv (Divisors.add_mem k.1 k.2.1)⟩

theorem Point.Pos.above (p : g.Pos) {t : ℝ} (z : 0 < t) (e : ∀ n, a n = t • F.deg g n) : F.Above a :=
  let ⟨_, q, h⟩ := (F.near_deg g).above p; ⟨_, mul_pos z q, h.mono fun n k => conv (Divisors.smul_mem z.le k) (by simp [e n]; module)⟩

namespace Stage.Sub

def after (N : W.Sub) (c : ι → Deg H) : W.Sub := fun n => GradedSubmodules.gen ((N n).1 (c n))

theorem push_le_after (N : W.Sub) (x : W.Scalar e) (h : F.Above (c - F.deg r)) (k : F.Above (F.deg (r + e) - c)) (near : F.Near (r + e) a) :
    ∀ᶠ n in F.𝒰, (x.endo.push N n).1 (a n) ≤ (N.after c n).1 (a n) := by
  have u : F.Above (c - (a - F.deg e)) := h.add_tiny near.neg.congr
  have v : F.Above (a - c) := k.add_tiny near.congr
  have ⟨μ, p, up⟩ := u
  obtain ⟨m, q, l⟩ := Point.Pos.exists_part (g := 1) (fun _ => one_pos) e (d / μ)
  filter_upwards [up, u.isConvex, v.isConvex] with n up u v
  have z : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  obtain ⟨_, _, dv⟩ := Lat.exists_dividing (ι := Unit) (m := m) (u := fun _ => (c n - (a n - F.deg e n)).1) (fun _ => Divisors.smul_mem z v)
    (fun _ => conv (Divisors.add_mem (Divisors.add_mem up (Divisors.smul_mem p.le (F.convex_sub l n))) (Divisors.smul_mem (mul_nonneg d.cast_nonneg z) u))
      (by simp only [F.deg_smul, Pi.sub_apply]; push_cast; match_scalars <;> field_simp <;> ring)) fun _ => W.Y n
  obtain ⟨z, dv⟩ := dv ()
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)] at dv
  rintro _ ⟨w, m, rfl⟩
  exact (dv.gen (c := c n) (V := (N n).1 (a n - F.deg e n)) (conv (convex P).Convex.zero_mem) (add_sub_cancel ..)).trans
    (iSup_le fun _ => Submodule.map_le_iff_le_comap.2 ((gen_le le_rfl _).trans ((le_gen _).trans ((N.after c n).2 ..)))) (act_mem_gen m _ _)

theorem sits_after (N : W.Sub) (h : F.Above (c - F.deg r)) (k : F.Above (F.deg (r + e) - c)) : Sits (r + e) (span e (.principal N)) (.principal (N.after c)) :=
  .iSup_le fun x => x.endo.map_principal N ▸ le_of_tendsto (tendsto_excess₂ ..)
    ((N.push_le_after x h k (F.near_deg _)).mono fun _ l => by rw [term_eq, relLength_eq_zero_of_le l, zero_div])

theorem IsTame.exists_between (tame : N.IsTame r) (p : r.Pos) {b} (low : F.Above (F.deg r - b)) (h : F.Above (c - F.deg r)) (k : F.Above (F.deg (r + e) - c)) :
    ∃ A ∈ span e (.principal N), IsTame A (r + e) ∧ ∀ ⦃a⦄, F.Near (r + e) a → ∀ᶠ n in F.𝒰, term a A ⊥ n ∈ Set.Icc (term a (N.after b) ⊥ n) (term a (N.after c) ⊥ n) := by
  obtain ⟨μ, q, low⟩ := low
  obtain ⟨m, l⟩ := exists_nat_one_div_lt q
  obtain ⟨_, _, z, dv⟩ := W.exists_dividing e (δ := (1 / (m + 1) : ℚ≥0) • 1) fun _ => by simp
  refine ⟨⨆ j, (z j).endo.push N, ?_, .iSup (fun _ => tame.push _ p) (p.add e), fun a near => ?_⟩
  · rw [← Finset.sup_univ_eq_iSup, Order.Ideal.finsetSup_mem_iff]; exact fun j _ => map_le_span (z j) _ (mem_image _ (le_refl N))
  filter_upwards [low, near _ (sub_pos.2 l), eventually_all.2 fun j => N.push_le_after (z j) h k near] with n u v w
  refine ⟨?_, ?_⟩ <;> refine div_le_div_of_nonneg_right (relLength_mono₂ ?_ le_rfl) (W.pos n).le <;> rw [iSup_apply]
  · exact ((dv n).gen (conv (Divisors.add_mem u v.1) (by simp [F.deg_smul, F.deg_add]; module)) (sub_add_cancel (a n) _)).trans
      (iSup_mono fun _ => Submodule.map_mono (gen_le le_rfl _))
  · exact iSup_le w

end Stage.Sub

namespace Family

theorem isFine_plain (W : Stage F) : W.plain.IsFine :=
  ⟨fun _ => trivial, fun {_ u} _ => u.gc_push.l_bot.le, id, fun _ h => h.add _, fun _ _ => excess_eq_zero_of_le (by simp [bot]) _⟩

theorem Def.gap_slow (h : W.plain.Def g I) (e t) : gap (g + (Dir.slow.by t + e)) (Stage.span (Dir.slow.by t + e) I) (Stage.span e I) = 0 :=
  gap_eq_zero.2 ⟨(h.sits_span_span ..).mono le_rfl (Stage.span_mono _ (span_le ..)), add_assoc g _ e ▸ ((h.sits_slow t).span e).mono le_rfl (Stage.span_span ..)⟩

theorem _root_.FormsAsCovers.Summit.Products.Lat.Point.split (e : Point) : Dir.slow.by (e .slow) + Function.update e .slow 0 = e := funext fun i => by cases i <;> simp

theorem Formula.exists_after {u v : ℚ≥0} (h : 𝒟.Formula (u • g) N) (fine : 𝒟.IsFine) (p : g.Pos) (l : u < v) : ∃ t ∈ Set.Ioo (u : ℝ) v, ∃ J ≤ .principal N,
    𝒟.Def (v • g) J ∧ (N.after (t • F.deg g)).Spans (v • g) J ∧ ∀ e, (N.after (t • F.deg g)).IsTame (v • g + e) ∧
      Sits (v • g + e) (Stage.span ((v - u) • g + e) (.principal N)) (.principal (N.after (t • F.deg g))) := by
  let G (t : ℝ) := N.after (t • F.deg g)
  have sum {q} (l : q ≤ v) (e) : q • g + ((v - q) • g + e) = v • g + e := by rw [← add_assoc, ← add_smul, add_tsub_cancel_of_le l]
  have form {q} (l : u ≤ q) : 𝒟.Formula (q • g) N := by simpa only [← add_smul, add_tsub_cancel_of_le l] using h.add ((q - u) • g)
  have low {q : ℚ≥0} {t : ℝ} (l : q < t) : F.Above (t • F.deg g - F.deg (q • g)) := p.above (sub_pos.2 l) fun _ => by simp [F.deg_smul]; module
  have high {t : ℝ} (l : t < v) (e) : F.Above (F.deg (v • g + e) - t • F.deg g) := (p.above (F := F) (sub_pos.2 l) fun _ => rfl).imp fun _ k =>
    ⟨k.1, k.2.mono fun n c => conv (Divisors.add_mem c (F.convex_deg e n)) (by simp [F.deg_smul, F.deg_add]; module)⟩
  have sits {q : ℚ≥0} {t : ℝ} (a : q < t) (b : t < v) (e) : Sits (v • g + e) (Stage.span ((v - q) • g + e) (.principal N)) (.principal (G t)) :=
    have k := sum (q := q) (mod_cast (a.trans b).le) e; k ▸ N.sits_after (low a) (k.symm ▸ high b e)
  have mid {s t : ℝ} (a : u < s) (b : s < t) (c : t < v) (e) : ∃ q : ℚ≥0, (u ≤ q ∧ q < t) ∧ ∃ A ∈ Stage.span ((v - q) • g + e) (.principal N), Sub.IsTame A (v • g + e) ∧
      Sub.size A (v • g + e) ∈ Set.Icc ((G s).size (v • g + e)) ((G t).size (v • g + e)) ∧
      ∀ ⦃a⦄, F.Near (v • g + e) a → ∀ᶠ n in F.𝒰, term a A ⊥ n ∈ Set.Icc (term a (G s) ⊥ n) (term a (G t) ⊥ n) := by
    obtain ⟨q, x, y⟩ := exists_rat_btwn b
    lift q to ℚ≥0 using Rat.cast_nonneg.1 ((u.cast_nonneg (α := ℝ)).trans (a.trans x).le)
    rw [Rat.cast_nnratCast] at x y
    have z : u ≤ q := mod_cast (a.trans x).le
    have k := sum (q := q) (mod_cast (y.trans c).le) e
    have tame := (fine.plain (form z).isDef).tame
    rw [Part.IsTame, large_principal, frequently_pure] at tame
    obtain ⟨A, m, tame, h⟩ := tame.exists_between (e := (v - q) • g + e) (b := s • F.deg g) (form z).isDef.has.pos
      (p.above (sub_pos.2 x) fun _ => by simp [F.deg_smul]; module) (low y) (k.symm ▸ high c e)
    rw [k] at tame h
    exact ⟨q, ⟨z, y⟩, A, m, tame, ⟨le_of_tendsto_of_tendsto (Sub.tendsto_size ..) (Sub.tendsto_size ..) ((h (F.near_deg _)).mono fun _ => And.left),
      le_of_tendsto_of_tendsto (Sub.tendsto_size ..) (Sub.tendsto_size ..) ((h (F.near_deg _)).mono fun _ => And.right)⟩, h⟩
  have mono e : MonotoneOn (fun t => (G t).size (v • g + e)) (.Ioo u v) :=
    monotoneOn_iff_forall_lt.2 fun _ a _ b l => let ⟨_, _, _, _, _, h, _⟩ := mid a.1 l b.2 e; h.1.trans h.2
  obtain ⟨t, good, i⟩ := ((Set.countable_iUnion fun e => (mono e).countable_not_continuousWithinAt).dense_compl ℝ).exists_between (NNRat.cast_lt.2 l)
  have cont e : ContinuousAt (fun t => (G t).size (v • g + e)) t :=
    (not_not.1 fun h => good (Set.mem_iUnion.2 ⟨e, i, h⟩)).continuousAt (Ioo_mem_nhds i.1 i.2)
  have left e {x} (l : x < (G t).size (v • g + e)) := (((cont e).eventually_const_lt l).and (eventually_gt_nhds i.1)).exists_lt
  let Q := {q : ℚ≥0 // u ≤ q ∧ q < t}
  have : Nonempty Q := ⟨u, le_rfl, i.1⟩
  have le (q : Q) : q.1 ≤ v := mod_cast (q.2.2.trans i.2).le
  let S (q : Q) := Stage.span (Function.update ((v - q.1) • g) .slow 0) (.principal N)
  have flat (q : Q) : Sits (v • g) (Stage.span ((v - q.1) • g) (.principal N)) (S q) ∧ Sits (v • g) (S q) (Stage.span ((v - q.1) • g) (.principal N)) := by
    have := (fine.plain (form q.2.1).isDef).gap_slow (Function.update ((v - q.1) • g) .slow 0) (((v - q.1) • g) .slow)
    rwa [Point.split, ← add_smul, add_tsub_cancel_of_le (le q), gap_eq_zero] at this
  refine ⟨t, i, ⨆ q, S q ⊔ 𝒟.bot, iSup_le fun _ => sup_le (span_le ..) (h.isDef.bot_le fine), .iSup fun q => ?_, fun e => ?_,
    fun e => ⟨fun a near => tendsto_order.2 ⟨fun x l => ?_, fun x l => ?_⟩, sits i.1 i.2 e⟩⟩
  · have := ((form q.2.1).add (Dir.slow.by (((v - q.1) • g) .slow))).isDef.span (e := Function.update ((v - q.1) • g) .slow 0) fine (by simp)
    rwa [add_assoc, Point.split, ← add_smul, add_tsub_cancel_of_le (le q)] at this
  · have inside : Sits (v • g + e) (Stage.span e (⨆ q, S q ⊔ 𝒟.bot)) (.principal (G t)) := by
      simp only [span_iSup, Stage.span_sup]
      exact .iSup_le fun q => .sup_le (((flat q).2.span e).trans ((sits q.2.2 i.2 e).mono (Stage.span_span ..) le_rfl))
        ((Sits.mono (sum l.le e ▸ (fine.gen _ h.isDef.has).le) (span_le ..) (Stage.span_mono _ (h.isDef.bot_le fine))).trans (sits i.1 i.2 e))
    have : (G t).size (v • g + e) ≤ (Stage.span e (⨆ q, S q ⊔ 𝒟.bot)).size (v • g + e) := le_of_forall_lt fun x l => by
      obtain ⟨s, a, b, c⟩ := left e l
      obtain ⟨q, k, A, m, -, z, -⟩ := mid c a i.2 e
      refine b.trans_le (z.1.trans ((le_value (Sub.size_mono _) m).trans (Sits.size_le (.trans (sum (le ⟨q, k⟩) e ▸ (fine.plain (form k.1).isDef).sits_span_span _ e) ?_))))
      exact ((flat ⟨q, k⟩).1.mono le_rfl (le_iSup_of_le (f := fun q => S q ⊔ 𝒟.bot) ⟨q, k⟩ le_sup_left)).span e
    rw [gap]; linarith [size_sub (v • g + e) (Stage.span e (⨆ q, S q ⊔ 𝒟.bot)) (.principal (G t)), inside.eq, (G t).size_principal (v • g + e), inside.size_le]
  · obtain ⟨s, a, b, c⟩ := left e l
    obtain ⟨-, -, A, -, tame, z, k⟩ := mid c a i.2 e
    exact (((tame near).eventually_const_lt (b.trans_le z.1)).and (k near)).mono fun _ h => h.1.trans_le h.2.2
  · obtain ⟨s, a, b, c⟩ := (((cont e).eventually_lt_const l).and (eventually_lt_nhds i.2)).exists_gt
    obtain ⟨-, -, A, -, tame, z, k⟩ := mid i.1 a c e
    exact (((tame near).eventually_lt_const (z.2.trans_lt b)).and (k near)).mono fun _ h => h.2.1.trans_lt h.1

theorem eventually_span (g e) (I : W.Part) (p : 0 < η) : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ J, exc g I J ≤ θ → exc (g + e) (Stage.span e I) (Stage.span e J) ≤ η := by
  obtain ⟨k, h⟩ := exists_excess_span_le g e I (half_pos p)
  exact (((continuous_const_mul (k : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const (half_pos p)).mono fun _ l J m =>
    (h J).trans (by nlinarith [k.cast_nonneg (α := ℝ)])

theorem Def.exists_module (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (plain : 𝒟.Atom = ⊥) (s : Finset Point) (p : 0 < η) :
    ∃ (g₀ δ : Point) (J : W.Part) (N : W.Sub), g₀ + δ = g ∧ (∀ i, 0 < δ i) ∧ 𝒟.Def g₀ J ∧ N.Spans g₀ J ∧ Stage.span δ J ≤ I ∧
      (∀ e ∈ s, exc (g + e) (Stage.span e I) (.principal N) ≤ η) ∧ (∀ e, N.IsTame (g₀ + e)) ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ i, (𝒟.low i : ℝ) < t * g₀ i) ∧ ∀ n, GradedSubmodules.gen ((N n).1 (t • F.deg g₀ n)) = N n := by
  obtain ⟨θ, p, small⟩ := (s.eventually_all.2 fun e _ => eventually_span g e I p).exists_gt
  obtain ⟨N, ⟨m, near⟩, f⟩ := (((eventually_mem I).and (eventually_excess_lt₂ g I (half_pos p))).and_frequently (h.frequently plain)).exists
  have tame := (fine.plain f.isDef).tame
  rw [Part.IsTame, large_principal, frequently_pure] at tame
  obtain ⟨e, q, z, onto⟩ := tame.exists_small h.has.pos (half_pos p)
  obtain ⟨μ, r, move⟩ := f.eventually.exists_gt
  obtain ⟨w, pos, one, l⟩ : ∃ w : ℚ≥0, 0 < w ∧ w < 1 ∧ ∀ i, (w : ℝ) * g i < min (min μ (e i)) (g .slow - 𝒟.low .slow) := by
    obtain ⟨j, a, b⟩ := ((eventually_gt_atTop 1).and (eventually_all.2 fun i => (tendsto_const_div_atTop_nhds_zero_nat (g i : ℝ)).eventually_lt_const
      (lt_min (lt_min r (NNRat.cast_pos.2 (q i))) (sub_pos.2 (NNRat.cast_lt.2 (h.has .slow)))))).exists
    exact ⟨(j : ℚ≥0)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (mod_cast a), fun i => by simpa only [NNRat.cast_inv, NNRat.cast_natCast, inv_mul_eq_div] using b i⟩
  simp only [lt_min_iff] at l
  obtain ⟨u, sum⟩ := exists_add_of_le one.le
  have real : (u : ℝ) = 1 - w := eq_sub_of_add_eq' (mod_cast sum.symm)
  replace f := move (u • g) (fun i _ => by simp [real]; linarith [l i]) (NNRat.cast_lt (K := ℝ) |>.1 (by simp [real]; linarith [l .slow]))
  obtain ⟨t, i, J, le, isDef, spans, k⟩ := f.exists_after fine h.has.pos (lt_add_of_pos_right u (half_pos pos))
  have whole : (u + w / 2) • g + (w / 2) • g = g := by rw [← add_smul, add_assoc, add_halves, add_comm, ← sum, one_smul]
  have big : (0 : ℝ) < (u + w / 2 : ℚ≥0) := by positivity
  refine ⟨_, _, J, _, whole, fun i => mul_pos (half_pos pos) (h.has.pos i), isDef, spans, (span_le ..).trans (le.trans (Order.Ideal.principal_le_iff.2 m)),
    fun x m => ?_, (k · |>.1), t / (u + w / 2 : ℚ≥0), ⟨div_pos (u.cast_nonneg.trans_lt i.1) big, (div_lt_one big).2 i.2⟩, fun j => ?_, fun n => ?_⟩
  · have a := (k ((w / 2) • g + x)).2
    rw [← add_assoc, whole, add_tsub_cancel_left, ← add_assoc, ← add_smul, add_halves] at a
    refine ((Sits.of_le le_rfl).excess_le_excess₂ (a.mono (Stage.span_span ..) le_rfl)).trans (small x m _ ?_)
    have b : .principal (z.endo.push N) ≤ Stage.span (w • g) (.principal N) := by
      obtain ⟨δ, rfl⟩ := exists_add_of_le (a := w • g) (b := e) fun i => show w * g i ≤ _ from mod_cast (l i).1.2.le
      obtain ⟨_, _, y, dv⟩ := W.exists_dividing (w • g) (δ := δ) fun i => by simpa using (l i).1.2
      refine Order.Ideal.principal_le_iff.2 (Order.Ideal.lower _ (a := Finset.univ.sup fun j => (y j).endo.push N) (fun n b => ?_)
        ((Order.Ideal.finsetSup_mem_iff _).2 fun j _ => map_le_span (y j) _ (mem_image _ (le_refl N))))
      rw [Finset.sup_univ_eq_iSup, Sub.iSup_apply]; rintro _ ⟨v, m, rfl⟩
      exact ((dv n).gen (V := (N n).1 (b - F.deg (w • g + δ) n)) (conv (convex P).Convex.zero_mem (by simp [F.deg_add])) (sub_add_cancel b _)).trans
        (iSup_mono fun _ => Submodule.map_mono (gen_le le_rfl _)) (act_mem_gen m _ _)
    linarith [excess_triangle₃ g I (.principal N) (Stage.span (w • g) (.principal N)), excess_mono₂ (le_refl (.principal N)) b g]
  · rw [Pi.smul_apply, smul_eq_mul, NNRat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ big.ne']
    exact lt_of_lt_of_le (b := (u * g j : ℝ)) (mod_cast f.isDef.has j) (mul_le_mul_of_nonneg_right i.1.le (NNRat.cast_nonneg _))
  · rw [F.deg_smul, smul_smul, div_mul_cancel₀ _ big.ne']
    exact (gen_le le_rfl).antisymm (gen_le ((le_gen _).trans (le_gen _)))

end Family

end FormsAsCovers.Summit.Products.Lat
