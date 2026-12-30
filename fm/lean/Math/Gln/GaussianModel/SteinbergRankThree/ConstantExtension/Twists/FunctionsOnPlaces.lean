import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Sheaves
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.LatticeFunctionApproximation
import Gln.GaussianModel.Foundations.CodesAndCurves.Divisors.Length
import Gln.GaussianModel.MaassForms.RichFields.Complement

namespace SteinbergRankThree.Constants.Twists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub GaussianFoundations.Sheaf Filter Topology MeasureTheory GaussianFoundations.Places GaussianFoundations.Parts
open GaussianFoundations.Integers (constants)
variable {L K : Lin} [World L] [Sheaves L] [Places L] [World K] [Sheaves K] [Places K] {M : SubField L} {j : PartialFieldEmb M K} {k : KeepsHeights j}
  {ι κ T T' : Type} [Finite ι] [Finite κ] {l : Filter T} {U V : T → L.Place → ℝ} {U' V' : T → K.Place → ℝ} {J E : L.Place → ℝ} {J' E' : K.Place → ℝ}

theorem exists_lattices (packs : (M ⊓ constants L).HasPackings) (swaps : (M ⊓ constants L).Swaps M) :
    Regular M J → ∃ I : ℕ → _, (∀ n, images M.toClass (I n)) ∧ Near atTop I fun _ => J := by
  rintro ⟨I, m, h⟩
  have rich : (M ⊓ constants L).Rich := ⟨packs, swaps.mono le_rfl inf_le_left⟩
  choose C mem e using fun n => rich.exists_isCompl (rich.swaps_iff_le_exchangeable.1 swaps (sat_of_images (m n)))
  have c (n) : Neutral (C n) := (mem n).2
  have r (n) : rk (C n) = sheafCorank (I n) := by
    have := rk_sup_add_inf (sat (I n)) (C n)
    rw [(e n).sup_eq_top, (e n).inf_eq_bot, rk_top, rk_bot] at this
    rw [sheafCorank]; linarith
  refine ⟨fun n => I n ⊔ sheaf (C n), fun n => Class.sup _ (m n) (images_sheaf (mem n).1), .of_le (fun _ => h.integrable) (fun n => ?_)
    (squeeze_zero (by simp) (fun n => lenMod_sup_le h.integrable _ _) ?_) (tendsto_sub_nhds_zero_iff.2 h.height) fun n => ?_⟩
  · rw [Hom.map_sup, sat_sheaf (c n).1, (e n).sup_eq_top]
  · simpa [lenMod_sheaf h.nonneg (c _).1, r] using h.lenMod.add (h.cork.mul_const (∫ v, J v))
  · linarith [height_sup_le (I n) (sheaf (C n)), height_neutral (c n)]

variable (k l U U') in
def Match : Prop := ∃ I I', (∀ n, Same k (I n) (I' n)) ∧ Near l I U ∧ Near l I' U'

theorem exists_match (k : KeepsHeights j) {I} (m : ∀ n, images M.toClass (I n)) (h : Near l I U) : ∃ U', Match k l U U' := by
  choose I' s using fun n => exists_same k (m n)
  refine ⟨_, I, I', s, h, near_locLen (fun n => (s n).full (h.2 n)) fun g => ?_⟩
  simpa [(s _).height_eq, fun n => ((s n).sup ((s n).move (g n))).height_eq] using h.4.sub (h.sup_inf (h.move g)).1.4

namespace Match

theorem comp {l' : Filter T'} {f : T' → T} (t : Tendsto f l' l) : Match k l U U' → Match k l' (fun n => U (f n)) fun n => U' (f n) :=
  fun ⟨_, _, s, h, h'⟩ => ⟨_, _, fun _ => s _, h.comp t, h'.comp t⟩

theorem integrable (n) : Match k l U U' → Integrable (U n) ∧ Integrable (U' n) := fun ⟨_, _, _, h, h'⟩ => ⟨h.1 n, h'.1 n⟩

theorem add : Match k l U U' → Match k l V V' → Match k l (fun n => U n + V n) fun n => U' n + V' n
  | ⟨_, _, s, a, a'⟩, ⟨_, _, t, b, b'⟩ => by
    choose g p q r using fun n => (s n).exists_mul (t n)
    exact ⟨_, _, r, a.mul (b.move g) p, a'.mul (b'.move g) q⟩

theorem integral : Match k l U U' → Tendsto (fun n => (∫ v, U' n v) - ∫ v, U n v) l (𝓝 0) :=
  fun ⟨_, _, s, a, a'⟩ => by simpa [(s _).height_eq] using a.4.sub a'.4

theorem dist : Match k l U U' → Match k l V V' → Tendsto (fun n => (∫ v, |U' n v - V' n v|) - ∫ v, |U n v - V n v|) l (𝓝 0)
  | ⟨_, _, s, a, a'⟩, ⟨_, _, t, b, b'⟩ => by
    simpa [fun n => ((s n).sup (t n)).height_eq, fun n => ((s n).inf (t n)).height_eq] using (near_dist a b).sub (near_dist a' b')

end Match

variable (k J J') in
def Goes : Prop := ∃ (U : ℕ → _) (U' : _), Match k atTop U U' ∧ Match k atTop (fun n => U n - J) fun n => U' n - J'

theorem exists_goes (k : KeepsHeights j) (packs : (M ⊓ constants L).HasPackings) (swaps : (M ⊓ constants L).Swaps M) (h : Signed M J) : ∃ J', Goes k J J' := by
  choose U V u v e using fun n : ℕ => h.near _ (Nat.one_div_pos_of_nat (n := n))
  have near {U : ℕ → _} (u : ∀ n, Regular M (U n)) : ∃ U', Match k atTop U U' := by
    choose I m a using fun n => exists_lattices packs swaps (u n)
    obtain ⟨N, d⟩ := Near.diagonal a
    exact exists_match k (fun _ => m _ _) (d N le_rfl)
  obtain ⟨U', a⟩ := near u
  obtain ⟨V', b⟩ := near v
  have t : Tendsto (fun n => ∫ v, |U n v - V n v - J v|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => (e n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have i (n) := (a.integrable n).1.sub (b.integrable n).1
  have c := cauchySeq_iff_tendsto_dist_atTop_0.1 (Tendsto.cauchySeq (f := fun n => (i n).toL1 _) (x := h.integrable.toL1 _)
    (tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_toL1, Pi.sub_apply] using t)))
  have f : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst
  have g : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd
  obtain ⟨J', i', t'⟩ := exists_limit (fun n => (a.integrable n).2.sub (b.integrable n).2) <| by
    simpa only [dist_toL1, Pi.sub_apply, Pi.add_apply, sub_sub_sub_eq, sub_add_cancel, add_zero] using
      (((a.comp f).add (b.comp g)).dist ((b.comp f).add (a.comp g))).add c
  obtain ⟨I, I', s, b, b'⟩ := b
  have r (x y z : ℝ) : |y - (x - z)| = |x - y - z| := by rw [abs_sub_comm, sub_right_comm]
  exact ⟨J', U, U', a, I, I', s, b.perturb (fun n => (a.integrable n).1.sub h.integrable) (by simpa only [Pi.sub_apply, r] using t),
    b'.perturb (fun n => (a.integrable n).2.sub i') (by simpa only [Pi.sub_apply, r] using t')⟩

namespace Goes

theorem good : Goes k J J' → Good J ∧ Good J' := fun ⟨_, _, ⟨_, _, _, a, a'⟩, _, _, _, b, b'⟩ => ⟨⟨_, ⟨_, a⟩, _, b⟩, _, ⟨_, a'⟩, _, b'⟩

theorem congr (e : ∀ᵐ v, J' v = E' v) : Goes k J J' → Goes k J E' :=
  fun ⟨_, _, a, _, _, s, b, b'⟩ => ⟨_, _, a, _, _, s, b, b'.congr fun _ => e.mono (by simp)⟩

theorem neg : Goes k J J' → Goes k (-J) (-J') := fun ⟨_, _, a, b⟩ => ⟨_, _, b, by simpa using a⟩

theorem add : Goes k J J' → Goes k E E' → Goes k (J + E) (J' + E') :=
  fun ⟨_, _, a, b⟩ ⟨_, _, a', b'⟩ => ⟨_, _, a.add a', by simpa only [add_sub_add_comm] using b.add b'⟩

theorem integral : Goes k J J' → ∫ v, J' v = ∫ v, J v := fun h => by
  have ⟨_, _, a, b⟩ := h
  refine sub_eq_zero.1 (tendsto_const_nhds_iff.1 ((sub_zero (0 : ℝ) ▸ a.integral.sub b.integral).congr fun n => ?_))
  rw [integral_sub' (a.integrable n).1 h.good.1.integrable, integral_sub' (a.integrable n).2 h.good.2.integrable]; ring

theorem norm : Goes k J J' → ∫ v, |J' v| = ∫ v, |J v| := fun ⟨_, _, a, b⟩ => by simpa [sub_eq_zero] using a.dist b

theorem dist (h : Goes k J J') (h' : Goes k E E') : ∫ v, |J' v - E' v| = ∫ v, |J v - E v| := (h.add h'.neg).norm

theorem nonneg (h : Goes k J J') (p : 0 ≤ J) : ∀ᵐ v, J' v = |J' v| :=
  (integral_eq_iff_of_ae_le h.good.2.integrable h.good.2.integrable.abs (.of_forall fun _ => le_abs_self _)).1 <| by
    simp only [h.norm, h.integral, abs_of_nonneg (p _)]

theorem disjoint (h : Goes k J J') (h' : Goes k E E') (p : 0 ≤ J') (q : 0 ≤ E') (d : ∀ᵐ v, J v = 0 ∨ E v = 0) : ∀ᵐ v, J' v = 0 ∨ E' v = 0 := by
  have p v : 0 ≤ J' v := p v
  have q v : 0 ≤ E' v := q v
  have e : ∫ v, |J' v - E' v| = ∫ v, |J' v + E' v| :=
    (h.dist h').trans ((integral_congr_ae (d.mono fun v z => by obtain z | z := z <;> simp [z])).trans (h.add h').norm.symm)
  filter_upwards [(integral_eq_iff_of_ae_le (h.good.2.sub h'.good.2).integrable.abs (h.add h').good.2.integrable.abs
    (.of_forall fun v => show |J' v - E' v| ≤ |J' v + E' v| from abs_le_abs (by linarith [q v]) (by linarith [p v]))).1 e] with v (z : |J' v - E' v| = |J' v + E' v|)
  obtain z | z := abs_eq_abs.1 z
  exacts [.inr (by linarith), .inl (by linarith)]

theorem lenMod_eq (h : Goes k J J') (p : 0 ≤ J) (q : 0 ≤ J') (f : Mat ι κ) {X : L.Sub ι} (m : M X) (x : Bdl X) :
    lenMod J' ((sheaf (j X)).map f) = lenMod J ((sheaf X).map f) := by
  obtain ⟨U, U', a, H, H', t, b, b'⟩ := h.neg
  have ⟨I, I', s, c, c'⟩ := a
  have F : Parts.Frame atTop (Sum.elim (fun _ : ι => 0) fun _ : κ => -J) U fun n => Sum.elim (fun _ => I n) fun _ => H n :=
    ⟨⟨I, c⟩, Sum.rec (fun _ => c.of_eq (by simp)) fun _ => b⟩
  have F' : Parts.Frame atTop (Sum.elim (fun _ : ι => 0) fun _ : κ => -J') U' fun n => Sum.elim (fun _ => I' n) fun _ => H' n :=
    ⟨⟨I', c'⟩, Sum.rec (fun _ => c'.of_eq (by simp)) fun _ => b'⟩
  let Y := X.map (.pair (1 : Mat ι ι) f)
  have y : Bdl Y := Bdl.map x
  have m' : M Y := M.map m
  have := F'.eq (k m' y).1 ((F.tendsto y).add (a.integral.const_mul (rk Y))) fun n => by
    have e : Same k (box (Sum.elim (fun _ : ι => I n) fun _ : κ => H n)) (box (Sum.elim (fun _ => I' n) fun _ => H' n)) :=
      .box (Sum.rec (fun _ => s n) fun _ => t n)
    rw [boxDeg, boxDeg, ((Same.sheaf m' y).inf e).height_eq, j.rk_eq m']; ring
  rw [j.map_map _ m, twistDeg_graph f h.good.1 p x, twistDeg_graph f h.good.2 q (k m x).1, (k m x).2] at this
  linarith

end Goes

theorem exists_multiples (k : KeepsHeights j) (packs : (M ⊓ constants L).HasPackings) (swaps : (M ⊓ constants L).Swaps M) (p : 0 ≤ J) (h : ∀ t : ℝ, Signed M (t • J)) :
    ∃ J' ≥ 0, ∀ t : ℝ, Goes k (t • J) (t • J') := by
  choose f g using fun t => exists_goes k packs swaps (h t)
  have i (t) := (g t).good.2.integrable
  let F : ℝ →+ Lp ℝ 1 (volume : Measure K.Place) := .mk' (fun t => (i t).toL1 _) fun s t => by
    rw [← Integrable.toL1_add, ← dist_eq_zero, dist_toL1, (g _).dist ((g s).add (g t))]; simp [add_mul]
  have c : Continuous F := (LipschitzWith.of_dist_le' (K := ∫ v, |J v|) fun s t => le_of_eq <| (dist_toL1 (i s) (i t)).trans <| by
    simp only [(g s).dist (g t), Pi.smul_apply, smul_eq_mul, ← sub_mul, abs_mul, integral_const_mul, Real.dist_eq]; ring).continuous
  refine ⟨fun v => |f 1 v|, fun _ => abs_nonneg _, fun t => (g t).congr ?_⟩
  have e : (i t).toL1 _ = ((i 1).smul t).toL1 _ := (congrArg F (mul_one t).symm).trans (map_real_smul F c t 1)
  filter_upwards [(Integrable.toL1_eq_toL1_iff ..).1 e, (g 1).nonneg (by simpa using p)] with v a b
  simp only [a, Pi.smul_apply, ← b]

end SteinbergRankThree.Constants.Twists
