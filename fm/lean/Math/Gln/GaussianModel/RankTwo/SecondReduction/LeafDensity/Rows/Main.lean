import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.ProportionComparison
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.RandomMarkedPoint
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.DensityForPieces

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Finset ValuedField Lin.Sub MeasureTheory Rows
open Lattices hiding move
open Congruence.Rows (marked integrable_marked)

theorem Rows.eventually_constant {δ : ℝ} (p : 0 < δ) : ∀ᶠ R in atTop, ∀ (f : G → ℝ) (φ : Lattices.Lat → ℝ) η, Measurable f → Bdd f → Measurable φ → (∀ l, |φ l| ≤ 1) →
    (∀ g, ∃ c, ∫ θ in Adele.cell 1, |f (g * slide θ) - c| ≤ δ) → (Congruence.Rows.Small R η fun g => |f g - φ g|) → ∫ g, |f g - ∫ l, φ l| ∂marked R ≤ η + 3 * δ := by
  obtain ⟨q, h⟩ := (Congruence.Rows.eventually_columns p).exists
  filter_upwards [h] with R h f φ η mf bf mφ one leaf small
  have small := small.add (h φ 1 mφ one)
  have bφ : Bdd φ := ⟨1, one⟩
  have key := integral_le_of_leaves (c := 2 * δ) R ((mf.sub_const (∫ l, φ l)).abs.fun_sub small.measurable) ((bf.sub (.const _)).abs.sub small.bdd) (by positivity) fun g => ?_
  · rw [integral_sub (integrable_marked R fun g => |f g - ∫ l, φ l|) small.integrable] at key; linarith [small.le]
  obtain ⟨c, leaf⟩ := leaf g
  let w := Weight.ofMeasure (volume.restrict (Adele.cell 1))
  have e (u : Adele → ℝ) (m : Measurable u) (b : Bdd u) : ∫ θ in Adele.cell 1, u θ = w u := (Weight.ofMeasure_apply (b.integrable m.aestronglyMeasurable)).symm
  have shift (t : Adele) : (w fun θ => φ (g * slide θ * slide t : G)) = w fun θ => φ (g * slide θ : G) := by
    rw [← e _ (by fun_prop) (bφ.comp _), ← e _ (by fun_prop) (bφ.comp _), ← horoMean_mark, ← mark_mul_slide g t, horoMean_mark]
    simp only [mul_assoc, ← slide_add, add_comm]
  rw [e _ (by fun_prop) (by fun_prop)] at leaf ⊢
  have a := w.abs_sub_le (f := fun θ => f (g * slide θ)) (g := fun _ => c)
  have b := w.abs_sub_le (f := fun θ => f (g * slide θ)) (g := fun θ => φ (g * slide θ : G))
  have d := w.abs_sub_le (f := fun θ => (∑ b ∈ range q, φ (g * slide θ * slide (b * q.inv) : G)) / q) (g := fun _ => ∫ l, φ l)
  have t := w.mono fun θ => abs_sub_le (f (g * slide θ)) c (∫ l, φ l)
  simp only [Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.div_const, Weight.map_sum, shift, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q.2.ne_zero : (q.1 : ℝ) ≠ 0)] at a d t ⊢
  rw [abs_le] at a b d
  obtain k | k := abs_choice (c - ∫ l, φ l) <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {P : F.Polys} {Λ : Levels W}
  {A : F.Pt → F.K.Sub Unit} {σ d ε : ℝ} (dis : Disjoint P.low.sites Λ.sites) (h : IsPlain (P.low.sites ∪ Λ.sites) A σ) (mixed : Mixed Λ A σ)

omit [Countable F.I] in
theorem Rows.gaussLen_leaf (Y Z g) (j : F.I → ℕ) : (gaussLen A Y Z fun i => g * slide ((F.p i).angle (j i)).lift * fricke) = gaussLen A Y Z fun _ => g * fricke := by
  unfold gaussLen; simp only [Far.gaussPt_eq, farLine_leaf, farLine_quarter _ g]

theorem Rows.relations_eq (x : Orbits.Row ℕ P.low) {κ : Type} [Finite κ] {n m : ℕ} {k : Fin m → Int F} {B} (p : 0 < n) (q : 0 < m)
    (h : ∀ a : Fin m, ∀ᶠ j in F.scale.𝒰, x.pt a j = -(intEmb (F.p j.1).gen * (k a).val j.1)) : x.relations κ B (Frames.evenly n m) = relations (n / m) κ k (B ·) P := by
  have : (Frames.evenly n m).support = univ.image (Fin.val (n := m)) := by ext; simp [Frames.evenly, p.ne', q.ne', Fin.exists_iff]
  rw [Orbits.Row.relations, this, inf_image]
  exact inf_congr rfl fun a _ => congrArg (Lin.Map.preimage · _) (P.low.oper_congr (isMonic_root (by positivity) _).rem
    ((h a).mono fun j e _ => by simp [Orbits.Row.root, Frames.evenly, root, e])).symm

include dis h mixed

theorem Rows.eventually_gauss (pd : 0 < d) (p : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ K in atTop, ∀ᶠ m in atTop, ∀ᶠ R in atTop,
    ∀ (x : Pair F d (P.low.sites ∪ Λ.sites)) (k : Fin m → Rows.Int F), Rows.Apart k →
      Congruence.Rows.Small R ε fun g => |(x.share A n (Fin K) k fun _ => g * fricke) - randomLaw F (gaussLen A x.M x.Y) / x.θ| := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (lt_min p one_pos) 25
  rw [lt_min_iff] at small
  filter_upwards [eventually_share dis h pd (half_pos p), eventually_gt_atTop 0] with n near hn
  filter_upwards [near, eventually_ge_atTop (2 * n)] with K near fit
  filter_upwards [near, eventually_gt_atTop 0] with m near hm
  have := NeZero.of_pos hn; have := NeZero.of_pos hm
  filter_upwards [eventually_constant p, eventually_small (m := m) (n := n) (κ := Fin K) dis h mixed pd p (by linarith) (by simpa)] with R const lines x k a
  have mem {k : Fin m → _} (a : Rows.Apart k) := x.share_mem (n := n) (κ := Fin K) h a (by simp; omega)
  have steady := h.steady (.of_mem (mem a)) x.follows
  have bg := Bdd.of_mem (gaussLen_mem (A := A) x.pos.le x.kill); have bs := steady.bdd
  have : Nonempty {k : Fin m → Rows.Int F // Rows.Apart k} := ⟨k, a⟩
  obtain ⟨E, e⟩ := h.exists_error (δ := δ) (fun (j : {k : Fin m → _ // Rows.Apart k}) b => |x.share A n (Fin K) j.1 b - x.share A n (Fin K) k b|) (2 * (m * Nat.card (Fin K) / n)) 1
    (fun j b => ⟨abs_nonneg _, abs_sub_le_of_nonneg_of_le (mem j.2 b).1 (mem j.2 b).2 (mem a b).1 (mem a b).2⟩) (fun j b b' η e l => by
      have (k : Fin m → _) := And.intro (x.follows (n := n) (κ := Fin K) (k := k) b b' η e l) (x.follows (n := n) (κ := Fin K) (k := k) b' b η e (dist_comm _ _ |>.trans_le <| l ·))
      grind [this k, this j.1]) fun w l j => by
    have := Bdd.of_mem fun b => mem (j b).2 b
    refine (w.mono fun b => dist_triangle_right (x.share A n (Fin K) (j b).1 b) (x.share A n (Fin K) k b) (gaussLen A x.M x.Y b / x.θ) |> (show |_| ≤ |_| + |_| from ·)).trans ?_
    simpa using add_le_add (near x w l _ (j · |>.2)) (near x w l _ fun _ => a)
  have key := const _ _ _ steady.continuous.measurable (bs.comp _) steady.measurable_line
    (fun _ => F.slope.abs_le_const fun _ => (abs_of_nonneg (mem a _).1).trans_le (mem a _).2)
    (fun g => ⟨gaussLen A x.M x.Y (fun _ => g * fricke) / x.θ, ((steady.abs_sub _).leaf g).ge.trans <| by
      simpa only [leafLaw, Weight.map_apply, gaussLen_leaf] using (near x _ (isLaw_leaf g) _ fun _ => a).trans (half_le_self p.le)⟩)
    (lines x E _ steady (mem a) fun k b a => e ⟨k, a⟩ b)
  have mean := ((randomLaw F).abs_sub_le bs (bg.div_const x.θ)).trans (near x _ isLaw_random _ fun _ => a)
  rw [← steady.random] at key; rw [Weight.div_const] at mean
  have c := steady.continuous.measurable
  exact (((Congruence.Rows.Small.mk (c.sub_const _).abs ((steady.abs_sub _).bdd.comp _) (fun _ => abs_nonneg _) key).add (.const R (abs_nonneg _))).of_le
    (fun _ => abs_nonneg _) (fun _ => abs_sub_le ..) (c.sub_const _).abs).mono (by linarith)

theorem mirrors (c unit) (d : ℝ) (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ᶠ K in atTop, ∀ᶠ m in atTop, ∀ᶠ R in atTop,
    Frames.Mirrors P.low.sitesᶜ n d ε ⊤ (.ofMeasure (marked (max R 1))) (fun g => (P.row c unit).relations (Fin K) (A <| F.fixed g ·) (Frames.evenly n m)) F.gauss A := by
  filter_upwards [eventually_gauss (d := max d 1) dis h mixed (by positivity) p, eventually_gt_atTop 0] with n main hn
  filter_upwards [main] with K main
  filter_upwards [main, eventually_gt_atTop 0] with m main hm
  filter_upwards [main, eventually_ge_atTop 1] with R main hR θ pos M Y oM oY deep le int kill
  wlog off : Lies (P.low.sites ∪ Λ.sites)ᶜ M ∧ Lies (P.low.sites ∪ Λ.sites)ᶜ Y generalizing M Y with H
  · obtain ⟨⟨U, cU, u, o⟩, ⟨T, t, cT, a⟩, T', t', cT', a'⟩ := And.intro h.exists_on (And.intro oM oY)
    obtain ⟨g, fix, off⟩ := exists_perm_disjoint (P.low.countable.union cU) (cT.union cT') Λ.finite.countable (dis.symm.union_right (u.mono_left Set.subset_union_right))
    have off : Disjoint (P.low.sites ∪ Λ.sites) (g '' (T ∪ T')) := .union_left (Site.image_of_fix (fun s m => fix s (.inl m)) ▸
      Set.disjoint_image_of_injective g.injective (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset t t'))) off
    have e {κ : Type} [Finite κ] {J : F.K.Sub κ} (h : On (P.low.sites ∪ U) J) :
        len ((move g M).pow κ) ((move g Y).pow κ ⊔ sub J) = len (M.pow κ) (Y.pow κ ⊔ sub J) := by rw [← len_move g (M.pow κ)]; simp [On.fixed h fix]
    have e' (z) := e (On.inr (o z))
    simp only [pow_unit] at e'
    simpa only [e', fun g => e ((P.row c unit).on_relations (κ := Fin K) (fun k => o (F.fixed g k)) (Frames.evenly_nonneg n m))] using
      (fun x y => H _ _ (Lies.mono x (by simp)) (Lies.mono y (by simp)) (by simpa using deep) ((move g).mono le) (by simpa using int) (by simpa using (move g).mono kill) ⟨x, y⟩)
        (Lies.compl (Lies.image ⟨T, Set.subset_union_left, cT, a⟩ g) off) (Lies.compl (Lies.image ⟨T', Set.subset_union_right, cT', a'⟩ g) off)
  simp only [lat_top, twist_ball, add_zero] at deep int
  let x : Pair F (max d 1) _ := ⟨M, Y, min θ (max d 1), by positivity, inf_le_right, off, (ball_le_ball le_sup_left).trans deep, le, int,
    min_rec' (twist · M ≤ Y) kill (by grw [← deep, int]; simp [ball_le_ball])⟩
  have small := (main x _ apart_nat).const_mul x.pos.le
  rw [max_eq_left hR]
  refine le_trans (le_of_eq (.trans (Weight.congr _ fun g => ?_) (Weight.ofMeasure_apply small.integrable))) (small.le.trans (by grw [mul_comm, show x.θ ≤ θ from inf_le_left]))
  have u : ∀ᶠ i in F.𝒰, IsUnit (c i : Grid.LocalRingAtPrime (F.p i)) := unit.mono fun _ h => Grid.LocalRingAtPrime.isUnit_int (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd, F.coe_q] using h)
  beta_reduce
  rw [← abs_of_pos x.pos, ← abs_mul, abs_of_pos x.pos, Pair.share, x.colen_affine dis (by positivity) (fun _ => On.mono (h.off _) (by simp))
    (fun i => -Ring.inverse (c i : Grid.LocalRingAtPrime _)) 0 (by simpa using u) fun _ => .of_forall fun _ => rfl, Pair.colen,
    relations_eq (P.row c unit) hn hm fun a => (Component.JetRanks.along u).mono fun j u => ?_]
  · have := x.pos
    have e (a : ℕ) : F.fixed g a = onRow (fun _ => g * fricke) a := funext fun i => by simp [Far.dir, Int.val, mul_comm]
    simp only [e]; congr 1; field_simp; rfl
  simp [P.row_pt, Int.val, Component.JetRanks.toQbar_inverse u]; ring

end RankTwoForms.Integers.Dense
