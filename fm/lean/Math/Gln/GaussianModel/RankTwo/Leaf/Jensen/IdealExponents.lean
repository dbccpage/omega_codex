import Gln.GaussianModel.RankTwo.Leaf.Jensen.LatticeDegreeSums
import Gln.GaussianModel.RankTwo.Leaf.Jensen.ThinJets

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {α : Type*} {𝒜 : Line τ F} {𝓕 : Functions 𝒜}
  {v : ℕ} {a b ε η : ℝ}

def Place.clamp (V : Place 𝓕 K) (a b : ℝ) (x : Qbar) : ℝ := max a (min b (V.valuation x))

namespace Jensen

theorem product_sup_sub {J : K.Mod κ} {L : K.Mod ι} {Z A} (j : span J = ⊤) (l : span L = ⊤) (h : Apart (J.prod (sub Z)) (L.prod (sub A))) :
    J ⊡ L ⊔ sub (Z.left ι ⊔ A.right κ) = (J ⊔ sub Z) ⊡ (L ⊔ sub A) := by
  rw [sup_product, product_sup (Y := J), sub_product, product_sub]; simp [j, l, tens, -Lax.map_left, -Lax.map_right]; ac_rfl

theorem abs_vol_product_le {J : K.Mod κ} {L L' : K.Mod ι} {Z : K.Sub κ} {A : K.Sub ι} {P P' g} (j : J ≋ ball 0) (l : L ≋ ball 0) (l' : L' ≋ ball 0) (p : 0 ≤ η)
    (x : P ∈ Set.Icc (twist (g + η) (J ⊡ L ⊔ sub (Z.left ι ⊔ A.right κ))) (twist (g - η) (J ⊡ L ⊔ sub (Z.left ι ⊔ A.right κ))))
    (y : P' ∈ Set.Icc (twist (g + η) (J ⊡ L' ⊔ sub (Z.left ι ⊔ A.right κ))) (twist (g - η) (J ⊡ L' ⊔ sub (Z.left ι ⊔ A.right κ))))
    (h : Apart (J.prod (sub Z)) (L.prod (L'.prod (sub A)))) : |vol P P' - exc ⊤ Z * vol (L ⊔ sub A) (L' ⊔ sub A)| ≤ exc ⊤ Z * (2 * Nat.card ι * η) := by
  rw [product_sup_sub (by simp [j.span_eq]) (by simp [l.span_eq, l'.span_eq]) (by sites)] at x y
  have e : exc ⊤ Z = frk (J ⊔ sub Z) := by rw [freeRk_sup_sub _ _, j.span_eq, span_ball]
  have w : (J ⊔ sub Z) ⊡ (L ⊔ sub A) ≋ (J ⊔ sub Z) ⊡ (L' ⊔ sub A) := ⟨.product .rfl (by within), .product .rfl (by within)⟩
  have r : frk ((J ⊔ sub Z) ⊡ (L ⊔ sub A)) ≤ exc ⊤ Z * Nat.card ι := by rw [fibreRank_product _ _, e]; gcongr; exacts [by simp, (freeRk_le _).trans (by simp [l.span_eq])]
  rw [show exc ⊤ Z * vol (L ⊔ sub A) (L' ⊔ sub A) = vol ((J ⊔ sub Z) ⊡ (L ⊔ sub A)) ((J ⊔ sub Z) ⊡ (L' ⊔ sub A)) by
    rw [ValuedField.vol, ValuedField.vol, len_product_right _ _ _, len_product_right _ _ _, e, mul_sub]]
  generalize (J ⊔ sub Z) ⊡ (L ⊔ sub A) = R, (J ⊔ sub Z) ⊡ (L' ⊔ sub A) = R' at *
  have a := vol_mono x.1 y.2
  have b := vol_mono x.2 y.1
  rw [vol_twist_left _ _ _, vol_twist_right _ _ _] at a b
  rw [abs_le]; constructor <;> nlinarith

variable (V : Place 𝓕 K)

theorem ActsAs.sup {H H' J : K.Mod (Fin v)} {Z s t} (h : ActsAs H J Z s η) (h' : ActsAs H' J Z t η) : ActsAs (H ⊔ H') J Z (min s t) η :=
  ⟨sup_le (h.1.trans (by gcongr; simp)) (h'.1.trans (by gcongr; simp)),
    min_rec' (fun t => twist (t + η) J ≤ _) (h.2.trans (by gcongr; simp)) (h'.2.trans (by gcongr; simp))⟩

theorem exists_monomials {l} (t : V.Tame l) (v0 : 0 < v) (ab : a ≤ b) (p : 0 < η) : ∃ ε ∈ Set.Ioc (0 : ℝ) v, ∃ (J : K.Mod (Fin v)) (g : Pt → ℝ),
    J ≋ ball 0 ∧ Lies 𝒜.sites J ∧ ∀ o ∈ Set.Icc (0 : ℝ) v, ∃ N, N ≋ ball 0 ∧ Lies 𝒜.sites N ∧
      ∀ᶠ z in l, ActsAs N J (V.emb (𝒜.zeros v z.2 ε)) (g z + o * V.clamp a b z.2) η := by
  obtain ⟨T, T0, t⟩ := ((eventually_gt_atTop 0).and (t 0)).exists
  obtain ⟨ε, ⟨e, le⟩, lt⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT (Nat.cast_pos (α := ℝ).2 v0))).and (nhdsWithin_le_nhds
    (((continuous_mul_const (5 * (T + 1))).tendsto' 0 0 (by simp)).eventually_le_const p))).exists
  obtain ⟨J, w, lies, h⟩ := exists_jets V Unit e le (T := T + 1) (by linarith)
  replace h (o) (m : o ∈ Set.Icc (0 : ℝ) v) : ∃ H ≤ ball 0, Lies 𝒜.sites H ∧
      ∀ᶠ z in l, ActsAs H J (V.emb (𝒜.zeros v z.2 ε)) (o * V.valuation z.2) η := by
    obtain ⟨H, lies, b, -, h⟩ := h {()} 0 (min o (v - ε)) (by grind) (by simp; grind)
    refine ⟨H, b rfl, lies, t.mono fun z t => ?_⟩
    rw [sub_zero] at t
    have e' := V.radius_valuation (V.abs.pos_iff.1 ((V.radius_pos T).trans_le t.1))
    simp only [← e', Set.mem_Icc, V.radius_le_radius] at t
    specialize h z.2 (by simp [← e']; linarith) (by simp [← e']; linarith)
    have : |(o - min o (v - ε)) * V.valuation z.2| ≤ ε * T := by rw [abs_mul]; gcongr <;> grind
    simp only [sum_singleton, Pi.zero_apply, sub_zero, abs_le] at h this
    exact ⟨h.1.trans (sup_le_sup_right (twist_le_twist (by linarith) le_rfl) _), h.2.trans' (twist_le_twist (by linarith) le_rfl)⟩
  choose! H le' on acts using h
  have tw {H Z t} (h : ActsAs H J Z t η) (s) : ActsAs (twist s H) J Z (s + t) η :=
    ⟨by simpa [twist_twist, add_sub_assoc] using (twist s).mono h.1, by simpa [twist_twist, add_assoc] using (twist s).mono h.2⟩
  refine ⟨ε, ⟨e, le⟩, J, fun z => v * min 0 (V.valuation z.2 - a), w, lies, fun o m => ?_⟩
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) v := by simp
  have mv : (v : ℝ) ∈ Set.Icc (0 : ℝ) v := by simp
  refine ⟨twist (o * b) J ⊔ H o ⊔ twist ((o - v) * a) (H v), by within [le' o m, le' v mv], by sites [on o m, on v mv], ?_⟩
  filter_upwards [acts o m, acts v mv] with z x y
  convert ((tw (H := J) (t := 0) ⟨le_sup_of_le_left (le_twist _ (by linarith)), le_sup_of_le_left (twist_le _ (by linarith))⟩ (o * b)).sup x).sup
    (tw y ((o - v) * a)) using 1
  have ⟨o0, ov⟩ := m
  rw [add_zero, ← mul_min_of_nonneg _ _ o0, Place.clamp]
  obtain l | l := le_total a (V.valuation z.2)
  · rw [min_eq_left (sub_nonneg.2 l), max_eq_right (le_min ab l), min_eq_left (a := o * _) (by nlinarith [min_le_right b (V.valuation z.2)])]; ring
  · rw [min_eq_right (sub_nonpos.2 l), min_eq_right (l.trans ab), max_eq_left l, min_eq_right (by nlinarith)]; ring

theorem ActsAs.product {N N' J : K.Mod (Fin v)} {Z g t} {Y L : K.Mod ι} (h : ActsAs N J Z g η) (h' : ActsAs N' J Z (g + t) η) (A : K.Sub ι)
    (d : Apart (N.prod (N'.prod (J.prod (sub Z)))) (Y.prod L)) : N ⊡ Y ⊔ N' ⊡ L ⊔ sub (Z.left ι ⊔ A.right _) ∈
      Set.Icc (twist (g + η) (J ⊡ (Y ⊔ twist t L) ⊔ sub (Z.left ι ⊔ A.right _))) (twist (g - η) (J ⊡ (Y ⊔ twist t L) ⊔ sub (Z.left ι ⊔ A.right _))) := by
  have k {N J : K.Mod (Fin v)} (l : N ≤ J ⊔ sub Z) (Y : K.Mod ι) (d : Apart (N.prod (J.prod (sub Z))) Y) : N ⊡ Y ≤ J ⊡ Y ⊔ sub (Z.left ι ⊔ A.right _) := by
    grw [product_mono_left (Z := Y) l, sup_product, product_le_left_span (sub Z)]; gcongr; simp
  have := k h.1 Y (by sites); have := k h.2 Y (by sites); have := k h'.1 L (by sites); have := k h'.2 L (by sites)
  rw [product_sup]
  generalize Z.left ι ⊔ A.right _ = X at *
  simp only [Hom.map_sup, twist_sub, twist_product, product_twist, twist_twist, add_sub_right_comm, add_right_comm g t] at *
  constructor <;> order

end Jensen

namespace Place
open Leaf.Jensen
variable (V : Place 𝓕 K) {A : Pt → F.Sub ι}

@[fun_prop] theorem regular_clamp (a b : ℝ) : Regular fun z => V.clamp a b z.2 :=
  ⟨⟨|a| + |b|, .of_forall (by grind [clamp])⟩, fun _ p => ⟨1, by simp [p.le]⟩⟩

theorem regular_ideal (f : 𝓕.Fn A) {Y L : K.Mod ι} (y : Y ≲ ball 0) (w : L ≋ ball 0) (a b o : ℝ) :
    Regular fun z => V.expAt A (Y ⊔ twist (o * V.clamp a b z.2) L) (ball 0) z := by
  obtain ⟨d, p, h⟩ : ∃ d > 0, ∀ x, twist d (ball 0) ≤ Y ⊔ twist (o * V.clamp a b x) L ∧ twist d (Y ⊔ twist (o * V.clamp a b x) L) ≤ ball 0 := by
    obtain ⟨C, c⟩ := (Bdd.const o).mul (Bdd.of_mem (f := V.clamp a b) (a := a) (b := max a b) (by grind [clamp]))
    obtain ⟨d, p, l, l'⟩ := ((eventually_gt_atTop 0).and ((show ball 0 ≲ Y ⊔ twist C L by within).eventually.and
      (show Y ⊔ twist (-C) L ≲ ball 0 by within).eventually)).exists
    exact ⟨d, p, fun x => have ⟨_, _⟩ := abs_le.1 (c x); ⟨l.trans (by gcongr), l'.trans' (by gcongr)⟩⟩
  have k (x) := abs_vol_sup_sub_le p.le (h x).1 (h x).2
  refine ⟨⟨d * Nat.card ι, .of_forall fun z => ?_⟩, fun η e => f.elim fun _ f => (𝓕.continuous f (η / d) (by positivity)).imp fun _ c =>
    ⟨c.1, c.2.mono fun z c θ m => ?_⟩⟩
  · simpa [expAt] using (k z.2 (V.emb (A z)) ⊤).trans (c := d * Nat.card ι) (by gcongr; simp [dist_of_le])
  · simp only [Prod.snd_add, add_zero]; exact (k ..).trans ((le_div_iff₀' p).1 (by simpa using c θ m))

variable {V} {H : Heights 𝓕} [Complete F] [IsRich F]

theorem Degree.ideal (f : 𝓕.Fn A) {Y L : α → K.Mod ι} {o : α → ℝ} (y : ∀ i, Y i ≲ ball 0) (w : ∀ i, L i ≋ ball 0) (v0 : 0 < v) (ab : a ≤ b)
    (m : ∀ i, o i ∈ Set.Icc (0 : ℝ) v) :
    V.Degree H (H.ht A + v * target A) fun i z => V.expAt A (Y i ⊔ twist (o i * V.clamp a b z.2) (L i)) (ball 0) z := by
  refine ⟨fun i j => (V.regular_ideal f (y i) (w i) ..).sub (V.regular_ideal f (y j) (w j) ..), fun e l η t p => ?_⟩
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p (2 * Nat.card ι : ℝ)
  obtain ⟨ε, ⟨ε0, le⟩, J, g, j, lies, h⟩ := exists_monomials V t v0 ab d
  obtain ⟨N₀, n₀, lies₀, acts₀⟩ := h 0 (by simp)
  choose N n on acts using fun i => h _ (m (e i))
  obtain ⟨⟨S, s, onA⟩, T, s', onL⟩ := And.intro f.exists_on (exists_lies_family fun i => (Y (e i)).prod (L (e i)))
  obtain ⟨π, -, off⟩ := exists_perm_disjoint Set.countable_empty 𝒜.countable (s.union s') (by simp)
  have onZ (x) := 𝒜.on_zeros v x ε
  have fZ := (Functions.Fn.zeros (𝓕 := 𝓕) v ε0).perm π
  have full := full (M := fun i => move π N₀ ⊡ Y (e i) ⊔ move π (N i) ⊡ L (e i)) fun i => by
    have := on i; have := onL i
    have x := (n₀.1.move π).product (y (e i)); have y := ((n i).1.move π).product (w (e i)).1; have z := ((n i).2.move π).product (w (e i)).2
    simp only [move_ball, ball_product, twist_zero, ball_right] at x y z; exact ⟨x.sup y, z.trans_le le_sup_right⟩
  refine approx_of_span V H (Y := ⊤) (fZ.left.sup f.right) (fun i => (full.span i).trans (by simp)) full.core full.comm (inv_pos.2 ε0).le ?_ fun i k => ?_
  · have : 0 ≤ target A := sub_nonneg.2 f.rank_le_card
    grw [H.mul fZ f (fun z => On.image (onZ z.2) π) fun z => by sites [onA z], H.perm π (.zeros v ε0), H.poly v ε0,
      show (target fun z => perm π (𝒜.zeros v z.2 ε)) = ε by simp [target, rank, 𝒜.rk_zeros ε0.le le, tendsto_const_nhds.limUnder_eq]]
    field_simp; linarith
  filter_upwards [acts₀, acts i, acts k] with z acts₀ x x'
  let X (i) := Y (e i) ⊔ twist (o (e i) * V.clamp a b z.2) (L (e i))
  have wX (i) : X i ≋ ball 0 := by simp only [X]; within [y (e i), w (e i)]
  have mv {N t} (h : ActsAs N J (V.emb (𝒜.zeros v z.2 ε)) t δ) : ActsAs (move π N) (move π J) (perm π (V.emb (𝒜.zeros v z.2 ε))) t δ :=
    ⟨by simpa [move_sub] using (move π).mono h.1, by simpa [move_sub] using (move π).mono h.2⟩
  have := V.emb.on (onZ z.2); have := V.emb.on (onA z)
  rw [zero_mul, add_zero] at acts₀
  have := onL i; have := onL k
  have := abs_vol_product_le (J := move π J) (by within) (wX k) (wX i) d.le ((mv acts₀).product (mv x') (V.emb (A z)) (by sites [on k]))
    ((mv acts₀).product (mv x) (V.emb (A z)) (by sites [on i])) (by simp only [X]; sites)
  rw [show exc ⊤ (perm π (V.emb (𝒜.zeros v z.2 ε))) = ε by simp [exc, 𝒜.rk_zeros ε0.le le]] at this
  rw [← V.expAt_add A (X i) (X k) (ball 0) z ((wX i).trans (wX k).symm) (wX k), add_sub_cancel_right, ← inv_mul_cancel_left₀ ε0.ne' (V.expAt A ..),
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ε0), inv_mul_le_iff₀ ε0]
  grw [← lt]; simpa [expAt] using this

end Place
end RankTwoForms.Leaf
