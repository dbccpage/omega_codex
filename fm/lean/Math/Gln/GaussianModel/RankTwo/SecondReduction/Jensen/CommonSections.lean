import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Nondegeneration
import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Jensen.Basic
import Gln.GaussianModel.RankTwo.Leaf.Tube.DiscIntegralPolynomials
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Leaf MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι α β : Type} [Finite ι] {S R U : Set Site} {θ : ℝ}

theorem rk_inf_redMod (pos : 0 < θ) (V : (K.Red θ).Sub ι) (X : K.Sub ι) : rk (V ⊓ redMod θ X) = len (raiseMod V ⊓ sub X) (ball θ) / θ := by
  rw [rk_eq_len _ pos, raiseMod_inf, raiseMod_redMod _ pos, ← inf_sup_assoc_of_le _ (ball_le_raiseMod V pos), len_sup, lat, ← inf_assoc,
    inf_eq_left.2 (inf_le_of_left_le (raiseMod_le_ball V))]

theorem rk_redMod_sup_pow {Q : (K.Red θ).Sub Unit} {X : K.Sub ι} (pos : 0 < θ) (o : On S Q) (x : On Sᶜ X) :
    rk (redMod θ X ⊔ Q.pow ι) = rk (redMod θ X) + rk Q * exc ⊤ (redMod θ X) := by
  have l := (lies_raiseMod Q).2 o
  have e := len_smul_left (raiseMod Q) (ball θ) (lat X) (within_ball (raiseMod_le_ball Q) _)
  rw [smul_lat, ball_smul, twist_lat, inf_comm _ (ball θ), len_inf_of_le inf_le_left, fibreRank_lat, inf_comm] at e
  have := rk_sup_add_inf (redMod θ X) (Q.pow ι)
  rw [inf_comm, rk_inf_redMod pos, show raiseMod (Q.pow ι) = (raiseMod Q).pow ι by
    conv_lhs => rw [← fibMod_raiseMod Q, ← Lax.map_pow, raiseMod_fibMod _ pos, ← ball_pow 0, ← ball_pow θ]
    rw [inf_eq_left.2 (by gcongr; simp), sup_eq_left.2 (by gcongr; exact ball_le_raiseMod Q pos)], e, mul_div_right_comm, ← rk_eq_len _ pos] at this
  simp [exc] at this ⊢; linarith [(redMod θ).rk_eq X, congr(rk Q * $((redMod θ).rk_eq X))]

theorem redMod_sup_pow {Q : K.Sub Unit} {X : K.Sub ι} (pos : 0 < θ) (i : Indep X Q) : redMod θ (X ⊔ Q.pow ι) = redMod θ X ⊔ (redMod θ Q).pow ι := by
  obtain ⟨S, o, x⟩ := i.symm
  have le := (redMod θ).toLax.sup_le X (Q.pow ι); rw [Lax.map_pow] at le
  refine le_antisymm (excess_eq_zero₂.1 ?_) le
  rw [excess_of_ge₂ le, rk_redMod_sup_pow pos ((redMod θ).on o) x]; simp [exc, rk_sup_pow i]; ring

theorem sum_mul_excess_le {A : K.Sub Unit} {X : α → (K.Red θ).Sub Unit} {B : α → K.Sub ι} (pos : 0 < θ) (s : Finset α) (o : On S A) (x : ∀ i, On S (X i))
    (t : ∀ i, On Sᶜ (B i)) : let a := redMod θ A; let T i := redMod θ (B i)
    ∑ i ∈ s, exc a (X i) * exc ⊤ (T i) - (∑ i ∈ s, exc ⊤ (T i) - exc ⊤ (s.inf T)) ≤ exc (a.pow ι) (s.inf fun i => T i ⊔ (X i).pow ι) := by
  intro a T
  have eq (i) : exc (a.pow ι) (T i ⊔ (X i).pow ι) = exc a (X i) * exc ⊤ (T i) := by
    rw [exc, sup_left_comm, ← Lin.Sub.pow_sup, rk_redMod_sup_pow pos (x i) (t i), rk_redMod_sup_pow pos (Class.sup _ ((redMod θ).on o) (x i)) (t i)]
    simp only [exc, T, a]; ring
  have eq' {V : (K.Red θ).Sub ι} (v : On Sᶜ V) : exc (a.pow ι) V = rk a * exc ⊤ V := by
    have := (lies_raiseMod V).2 v
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← Lax.map_pow, rk_inf_redMod pos, sub.map_pow, Hall.len_inf_pow _ _ (within_ball (raiseMod_le_ball V) _), mul_div_assoc, ← rk_eq_len _ pos]
    simp [a, exc]; ring
  replace t (i) : On Sᶜ (T i) := (redMod θ).on (t i)
  have := sum_excess_sub_anti (a.pow ι) s (b := T) (c := fun i => T i ⊔ (X i).pow ι) fun _ => le_sup_left
  simp only [eq, eq' (t _), eq' (Class.finsetInf _ (s := s) fun i _ => t i), ← mul_sum] at this
  nlinarith [excess_finsetInf_le_sum₅ ⊤ s T, rk_le_one a]

theorem le_excess_sections_subquotient {a b : K.Sub Unit} {A T : α → β → K.Sub Unit} {Z : α → K.Sub ι} {s : Finset α} {u : Finset β} {ε c q δ : ℝ} (pos : 0 < θ) (oa : On S a) (ob : On S b)
    (oA : ∀ x i, On S (A x i)) (oT : ∀ x i, On R (T x i)) (oZ : ∀ x, On (S ∪ R)ᶜ (Z x)) (d : Disjoint S R) (z : ∀ x, exc ⊤ (redMod θ (Z x)) = ε) (one : #u * q = 1)
    (h : ∀ x ∈ s, (∀ i, |exc ⊤ (redMod θ (T x i)) - q| ≤ δ) ∧ rk (u.inf fun i => redMod θ (T x i)) ≤ 2 * δ ∧
      c ≤ q * ∑ i ∈ u, exc (redMod θ a) (redMod θ b ⊔ redMod θ (A x i))) :
    #s * ε * (c - (#u + 2) * δ - 1) + exc ⊤ (s.inf fun x => redMod θ (Z x)) ≤
      exc ((redMod θ a).pow ι) ((redMod θ b).pow ι ⊔ s.inf fun x => redMod θ (Z x) ⊔ (u.inf fun i => redMod θ (A x i) ⊔ redMod θ (T x i)).pow ι) := by
  replace oA (x i) := Class.sup _ ((redMod θ).on ob) ((redMod θ).on (oA x i))
  have first (x) := sum_mul_excess_le pos u oa (oA x) fun i => On.compl (oT x i) d
  have last := sum_mul_excess_le pos s (On.inl oa)
    (fun x => Class.finsetInf _ (s := u) fun i _ => Class.sup _ (On.inr ((redMod θ).on (oT x i))) (On.inl (oA x i))) oZ
  dsimp only at first last; clear oa ob oA oT oZ
  generalize redMod θ a = a, redMod θ b = b at *
  have each (x) (m : x ∈ s) : c - (#u + 2) * δ ≤ exc a (u.inf fun i => redMod θ (T x i) ⊔ (b ⊔ redMod θ (A x i))) := by
    obtain ⟨near, small, le⟩ := h x m
    have term {t} (X) (h : |t - q| ≤ δ) : q * exc a X - q - δ ≤ exc a X * t - t := by nlinarith only [abs_le.1 h, exc_nonneg a X, (excess_le_rk₂ a X).trans (rk_le_one a)]
    have := sum_le_sum (s := u) fun i _ => term (b ⊔ redMod θ (A x i)) (near i)
    specialize first x
    simp [← mul_sum] at this; simp [excess_of_ge₂ (le_top (a := u.inf fun i => redMod θ (T x i)))] at first; linarith
  simp only [z, sum_const, nsmul_eq_mul] at last
  have sum := card_nsmul_le_sum s _ _ fun x m => mul_le_mul_of_nonneg_right (each x m) (z x ▸ exc_nonneg ⊤ (redMod θ (Z x)))
  rw [nsmul_eq_mul] at sum
  refine le_trans (by linarith) (last.trans (excess_mono₃ le_rfl (Finset.le_inf fun x m => ?_)))
  grw [Finset.inf_le m, sup_left_comm, ← Lin.Sub.pow_sup]; gcongr
  exact Finset.le_inf fun i m => by grw [Finset.inf_le m]; order

variable {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K) (t : ℚ) {ε η : ℝ}

theorem exists_orbits {q : Qbar → Prop} (h : ∃ᶠ x in V.gauss 0 t, q x) {v n : ℕ} (pos : 0 ≤ ε) (fit : n * ε ≤ v) :
    ∃ s : Finset Qbar, #s = n ∧ (∀ x ∈ s, q x ∧ V.abs x ≤ V.radius t) ∧ ∀ θ > 0,
      n * (ε - (len (ball 0) (V.polyLat v t) + len (V.polyLat v t) (ball 0)) / θ) ≤ exc ⊤ (s.inf fun x => redMod θ (V.emb (𝒜.zeros v x ε))) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    push_cast at fit
    obtain ⟨s, rfl, mem, le⟩ := ih (by linarith)
    have far (y) : ∀ᶠ x in V.gauss 0 t, V.abs (x - y) = max (V.radius t) (V.abs (0 - y)) := mem_iInf_of_mem y (mem_principal_self _)
    obtain ⟨x, good, inside, far⟩ := (h.and_eventually ((far 0).and (s.eventually_all.2 fun y _ => far y))).exists
    replace inside : V.abs x ≤ V.radius t := by simpa [(V.radius_pos t).le] using inside.le
    replace far (y) (m : y ∈ s) : V.abs (x - y) = V.radius t := by simpa [(mem y m).2] using far y m
    refine ⟨insert x s, card_insert_of_notMem fun m => (V.radius_pos t).ne (by simpa using far x m), by simpa [good, inside] using mem, fun θ θ0 => ?_⟩
    have crt := V.polyLat_le_inf_sup s inside far pos (v := v) (by linarith)
    obtain ⟨w, w'⟩ := V.polyLat_within v t
    have rank : rk (V.emb (𝒜.zeros v x ε)) = v - ε := by rw [Emb.rk_eq, Tube.rk_zeros 𝒜 x ⟨pos, by nlinarith [(#s).cast_nonneg (α := ℝ)]⟩]
    have lax : redMod θ (s.inf fun x => V.emb (𝒜.zeros v x ε)) ≤ s.inf fun x => redMod θ (V.emb (𝒜.zeros v x ε)) := Finset.le_inf fun _ m => Lax.mono _ (Finset.inf_le m)
    grw [inf_insert, inf_comm, excess_inf_eq_add, top_inf_eq, ← le θ θ0, ← lax, ← excMod_eq_excess _ _ θ0, Nat.cast_succ, add_mul, one_mul, add_le_add_iff_left,
      excMod, sub_le_iff_le_add, ← add_div, le_div_iff₀ θ0]
    generalize (s.inf fun x => V.emb (𝒜.zeros v x ε)) = I, V.emb (𝒜.zeros v x ε) = Z, V.polyLat v t = J at crt w w' rank
    have a := mul_excMod ⊤ Z θ0
    simp only [excMod_eq_excess _ _ θ0, lat_top, Lax.map_top, excess_of_ge₂ le_top, rk_top, Spec.rk_eq, rank, Nat.card_fin] at a
    have b := (len_mono_left crt (sub Z ⊔ ball θ)).trans (len_sup_of_le le_sup_left).le
    have c := len_inf_right J (ball 0) (sub I)
    rw [inf_comm (ball 0), ← lat] at c
    linarith [len_triangle (ball 0) J (sub Z ⊔ ball θ), len_triangle (J ⊓ sub I) (lat I) (sub Z ⊔ ball θ)]

theorem exists_rk_inf_le {T : Pt → α → F.Sub ι} (f : ∀ i, 𝓕.Fn (T · i)) (s : Finset α) (pos : 0 < η) :
    ∃ θ₀, ∀ᶠ z : Pt in (V.gauss 0 t).comap Prod.snd, ∀ θ ≥ θ₀, rk (s.inf fun i => redMod θ (V.emb (T z i))) ≤ rk (s.inf (T z)) + η := by
  induction s using Finset.cons_induction generalizing η with
  | empty => simp [pos.le]
  | cons i s _ ih =>
    obtain ⟨a, ih⟩ := ih (half_pos pos)
    obtain ⟨b, tight, b0, ab⟩ := ((V.eventually_excess_le_excMod_add (.finsetInf (s := s) f) (f i) 0 t (half_pos pos)).and ((eventually_gt_atTop 0).and (eventually_ge_atTop a))).exists
    refine ⟨b, (ih.and tight).mono fun z ⟨ih, tight⟩ θ le => ?_⟩
    have lax : redMod θ (V.emb (s.inf (T z))) ≤ s.inf fun i => redMod θ (V.emb (T z i)) := Finset.le_inf fun _ m => Lax.mono _ (Lax.mono _ (Finset.inf_le m))
    grw [excMod_mono _ _ le b0, excMod_eq_excess _ _ (b0.trans_le le), lax, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at tight
    rw [inf_cons, inf_cons, inf_comm, inf_comm (T z i)]; linarith [ih θ (ab.trans le)]

variable [BaseClaim] [Complete F] [IsRich F] {t} {A : Pt → F.Sub Unit} {Y : K.Sub Unit}

set_option maxHeartbeats 400000 in
theorem eventually_sum_loss_le (f : 𝓕.Fn A) (cS : S.Countable) (off : Disjoint 𝒜.sites S) (oA : ∀ z, On S (A z)) (oY : On S Y) {P : Ultrafilter Qbar}
    (le : ↑P ≤ V.gauss 0 t) (gen : Tendsto (fun x => ((0, x) : Pt)) P generic) (pos : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ θ in atTop, ∀ᶠ x in P, 1 / d * ∑ i ∈ range d, loss θ Y (V.emb (A ((0, x) + arc d i))) ≤ 6 * η := by
  classical
  obtain ⟨H, counts⟩ := BaseClaim.heights 𝓕
  obtain ⟨v, large, v1⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop ((H.ht A + 4 + η) / η)).and (eventually_ge_atTop 1))).exists
  filter_upwards [counts f v (2 * v) 1 one_pos, eventually_gt_atTop 0] with d ⟨δ, δ0, counts⟩ d0
  obtain ⟨T, label, R, -, dR, oT⟩ := exists_label 𝓕 d0 (δ := min δ (η / (d + 2))) (by positivity) ((V.models.sites ▸ V.polys.countable).union cS)
  obtain ⟨dR, dS⟩ := Set.disjoint_union_left.1 dR
  obtain ⟨ε, ⟨E, counts⟩, ε0, ε1⟩ := ((counts T (label.mono (min_le_left ..)) ⟨S, R, dS, off.union_right dR, oA, oT⟩).and (Ioc_mem_nhdsGT one_pos)).exists
  replace label := label.mono (min_le_right ..)
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, v < (n + 1) * ε ∧ n * ε ≤ v := ⟨⌊v / ε⌋₊, (div_lt_iff₀ ε0).1 (Nat.lt_floor_add_one _), (le_div_iff₀ ε0).1 (Nat.floor_le (by positivity))⟩
  obtain ⟨θ₀, tight⟩ := exists_rk_inf_le V t (T := fun z (i : ℕ) => T (z + arc d i)) (fun i => label.fn.add _) (range d) (η := η / (d + 2)) (by positivity)
  obtain ⟨g, lim⟩ : ∃ g, Tendsto (fun x => 1 / d * ∑ i ∈ range d, exc Y (V.emb (A ((0, x) + arc d i)))) P (𝓝 g) := ⟨_, tendsto_ultrafilterLimitMean P _⟩
  have good : ∀ᶠ x in P, x ∉ E ∧ (∀ i : ℕ, |1 - rk (T ((0, x) + arc d i)) - 1 / d| ≤ η / (d + 2)) ∧
      ∀ θ ≥ θ₀, rk ((range d).inf fun i => redMod θ (V.emb (T ((0, x) + arc d i)))) ≤ 2 * (η / (d + 2)) := by
    filter_upwards [gen.eventually (E.eventually_cofinite_notMem.comap _), gen.eventually (eventually_rotate label.rk_near), gen.eventually label.exhausts,
      le (eventually_comap.1 tight)] with x a b c e using ⟨a, fun _ => b _ rfl, fun θ l => by linarith [e (0, x) rfl θ l]⟩
  obtain ⟨s, card, mem, free⟩ := exists_orbits V t ((good.and (lim.eventually_const_lt (sub_lt_self g pos))).frequently.filter_mono le) ε0.le hi
  filter_upwards [s.eventually_all.2 fun x m => ((tendsto_finsetSum (range d) fun i _ => tendsto_excMod_atTop Y _).const_mul _).eventually_const_le (mem x m).1.2,
    eventually_gt_atTop 0, eventually_ge_atTop θ₀, ((tendsto_id.const_div_atTop (len (ball 0) (V.polyLat v t) + len (V.polyLat v t) (ball 0))).const_mul
      (n : ℝ)).eventually_le_const (u := 1) (by simp)] with θ near θ0 big small
  by_contra no
  obtain ⟨s', card', mem', free'⟩ := exists_orbits V t (((not_eventually.1 no).and_eventually (good.and ((lim.eventually_le_const (lt_add_of_pos_right g pos)).and
    (gen.eventually (eventually_rotate (f.near pos)))))).filter_mono le) ε0.le hi
  specialize counts (s ∪ s') (disjoint_right.2 fun x m => (mem_union.1 m).elim (mem x · |>.1.1.1) (mem' x · |>.1.2.1.1))
    (by grw [card_union_le, card, card']; push_cast; linarith)
  have step {a b : K.Sub Unit} {u c} (oa : On S a) (ob : On S b) (sub : u ⊆ s ∪ s') h := (le_excess_sections_subquotient (s := u) (u := range d) (ε := ε) (c := c) (q := 1 / d)
    (δ := η / (d + 2)) θ0 oa ob (fun x (i : ℕ) => V.emb.on (oA ((0, x) + arc d i))) (fun x (i : ℕ) => V.emb.on (oT ((0, x) + arc d i)))
    (fun x => V.emb.on (On.compl (Tube.on_zeros 𝒜 v x ε) (off.union_right dR).symm)) dS
    (fun x => by simp [exc, Tube.rk_zeros 𝒜 x ⟨ε0.le, ε1.trans v1⟩]) (by simp [d0.ne']) h).trans <|
    excess_mono₃ le_rfl <| sup_le_sup_left (a := redMod θ (V.emb (𝒜.relations v ε (s ∪ s') fun x => direct d T A (0, x)))) (Finset.le_inf fun x m => by
      have i : Indep (V.emb (𝒜.zeros v x ε)) (V.emb (direct d T A (0, x))) :=
        On.indep (V.emb.on (Tube.on_zeros ..)) (V.emb.on (on_direct (fun z => On.inl (oA z)) (fun z => On.inr (oT z)) _)) (off.union_right dR)
      grw [Line.relations, Finset.inf_le (sub m), Hom.map_sup, Lax.map_pow, redMod_sup_pow θ0 i]; gcongr
      refine Finset.le_inf fun i _ => ?_
      grw [direct_le d0 _ i, Hom.map_sup, Lax.map_pow, redMod_sup_pow θ0 (On.indep (V.emb.on (oA _)) (V.emb.on (oT _)) dS)]; simp) _
  have a := step (c := g - η) oY (Class.bot _) subset_union_left fun x m => by
    obtain ⟨⟨⟨-, a, b⟩, -⟩, -⟩ := mem x m
    exact ⟨by simpa [exc] using a, b θ big, by simpa [excMod_eq_excess _ _ θ0] using near x m⟩
  have b := step (c := corank A - g + 4 * η) (Class.top _) oY subset_union_right fun x m => by
    obtain ⟨⟨bad, ⟨-, a, b⟩, c, e⟩, -⟩ := mem' x m
    refine ⟨by simpa [exc] using a, b θ big, ?_⟩
    grw [← sum_le_sum (f := fun i : ℕ => corank A - η - exc Y (V.emb (A ((0, x) + arc d i))) + loss θ Y (V.emb (A ((0, x) + arc d i)))) fun i _ => ?_]
    · rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_add, mul_sub, ← mul_assoc, one_div_mul_cancel (by positivity)]; linarith
    · simp [loss, excMod_eq_excess _ _ θ0, exc, corank]; linarith [abs_le.1 (e (arc d i) rfl)]
  rw [excess_of_ge₂ le_top, rk_top, ← V.emb.rk_eq (𝒜.relations ..), ← (redMod θ).rk_eq] at counts
  generalize redMod θ (V.emb (𝒜.relations ..)) = Γ at a b counts
  grw [← free θ θ0, card] at a; grw [← free' θ θ0, card'] at b
  rw [card_range, mul_div_cancel₀ _ (by positivity)] at a b
  rw [div_lt_iff₀ pos] at large
  simp [exc] at a b counts small
  have : (v - 1 : ℝ) ≤ n * ε := by linarith
  linarith [mul_le_mul_of_nonneg_right this (add_nonneg f.corank_nonneg pos.le), f.corank_le_one]

theorem tendsto_loss (f : 𝓕.Fn A) (cS : S.Countable) (off : Disjoint 𝒜.sites S) (oA : ∀ z, On S (A z)) {P : Ultrafilter Pt} (o : V.Over P 0 t)
    (gen : (P : Filter Pt) ≤ generic) (Y) : Tendsto (fun θ => ultrafilterLimitMean P fun z => loss θ Y (V.emb (A z))) atTop (𝓝 0) := by
  obtain ⟨σ, R, fix, cR, -, dR, oY⟩ := exists_perm_fresh cS (V.models.sites ▸ V.polys.countable) Y
  have eq (θ z) : loss θ Y (V.emb (A z)) = loss θ (perm σ Y) (V.emb (A z)) := by
    conv_rhs => rw [← On.fixed (V.emb.on (oA z)) fix, loss, excMod_perm, Emb.excess_hom_eq, ← loss]
  simp only [eq]; clear eq; generalize perm σ Y = Y at oY
  have nonneg {θ} (pos : 0 < θ) (X) : 0 ≤ loss θ Y X := sub_nonneg.2 (reducedExcess_le_excess _ _ pos)
  refine tendsto_order.2 ⟨fun a l => (eventually_gt_atTop 0).mono fun θ pos => l.trans_le (Weight.nonneg _ (fun _ => nonneg pos _) (bdd_loss' pos ..)), fun η pos => ?_⟩
  obtain ⟨δ, δ0, near⟩ := 𝓕.continuous f.choose_spec (η / 2) (by positivity)
  have c0 : 0 < volume.real (Metric.ball (0 : Angle) (δ / 2)) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (half_pos δ0)).ne' (by finiteness)
  obtain ⟨d, small, d0, fine⟩ := ((eventually_sum_loss_le V f (cS.union cR) (off.union_right dR) (fun z => On.inl (oA z)) oY (P := P.map Prod.snd) o
    (tendsto_comap_iff.2 (tendsto_id'.2 (map_le_iff_le_comap.2 gen))) (mul_pos c0 (show 0 < η / 24 by positivity))).and
    ((eventually_gt_atTop 0).and (Angle.tendsto_mesh.eventually_le_const (half_pos δ0)))).exists
  filter_upwards [small, eventually_gt_atTop 0] with θ small θ0
  refine lt_of_le_of_lt (b := 3 * η / 4) (le_of_tendsto (tendsto_ultrafilterLimitMean P _ (bdd_loss' θ0 ..)) ?_) (by linarith)
  filter_upwards [Filter.eventually_map.1 small, gen near] with z small near
  have lip (X X' : K.Sub Unit) : loss θ Y X ≤ loss θ Y X' + dist X' X := by
    unfold loss; linarith [excess_triangle₄ Y X' X, excMod_triangle Y X X' θ0, reducedExcess_le_excess X X' θ0, dist_eq_excess_add_excess X' X]
  set g := fun i : ℕ => loss θ Y (V.emb (A ((0, z.2) + arc d i)))
  have i : Integrable fun φ => g (Angle.index d φ) :=
    .of_bound ((Measurable.of_discrete (f := g)).comp Angle.measurable_index).aestronglyMeasurable _ (.of_forall fun _ => (bdd_loss' θ0 Y id).choose_spec _)
  grw [one_div, ← smul_eq_mul, ← Angle.integral_index d0 g, ← setIntegral_le_integral (s := Metric.ball z.1 (δ / 2)) i (.of_forall fun _ => nonneg θ0 _),
    ← setIntegral_ge_of_const_le_real (c := loss θ Y (V.emb (A z)) - η / 2) measurableSet_ball (by finiteness) (fun φ m => ?_) i.integrableOn,
    Measure.addHaar_real_ball_center] at small
  · nlinarith
  have := near (Angle.spot d (Angle.index d φ) - z.1) (by
    grw [norm_sub_le_norm_sub_add_norm_sub _ φ, norm_sub_rev, Angle.norm_sub_spot d0, mem_ball_iff_norm.1 m]; linarith)
  rw [← V.emb.dist_eq, show z + _ = (0, z.2) + arc d (Angle.index d φ) by ext1 <;> simp [arc]] at this
  linarith [lip (V.emb (A z)) (V.emb (A ((0, z.2) + arc d (Angle.index d φ))))]

end RankTwoForms.Integers.Jensen
