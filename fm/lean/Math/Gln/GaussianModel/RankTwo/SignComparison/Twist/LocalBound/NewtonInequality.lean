import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.ThinLayer
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {S T : Set Site} {N C C' : K.Sub Unit} {A E : P → K.Sub Unit} {v : Weight P} {M V : Samp K P}
  {Λ Λ' x ρ t ε : ℝ}

namespace LayerData₂
variable (D : LayerData₂ K P)

theorem step (t : T.Countable) (c : On T C) (a : ∀ z, On T (A z)) (e : ∀ z, On (D.sites ∪ T)ᶜ (E z)) (r : ∀ z, exc ⊤ (E z) = ρ) (i : C' ≤ C) (p : 0 ≤ Λ)
    (p' : 0 ≤ Λ') (q : 0 ≤ ρ) (h : v.lenShare (fun z => D.B z ⊔ sub (A z ⊔ E z)) (D.Y ⊓ sub C') ≤ ε * (D.θ * D.r)) :
    D.part v C' A Λ + D.part v C (fun z => A z ⊔ E z) Λ' ≤ D.part v C A (Λ + ρ * Λ') + Λ' * ε := by
  have ⟨_, _, _⟩ := D.pos
  have := D.layer.within
  have l := D.layer.mul t c a
  have o := v.lies_lenMinimiser ((Λ + ρ * Λ') * D.κ) l.1 l.2 l.3
  obtain ⟨j, w, eq⟩ := v.isLenMinimiser ((Λ + ρ * Λ') * D.κ) (D.Y ⊓ sub C) fun z => D.B z ⊔ sub (A z)
  generalize v.lenMinimiser _ (D.Y ⊓ sub C) _ = J at o j w eq
  replace i := inf_le_inf_left D.Y (sub.mono i)
  have h₁ := v.lenHull_le_inf (Λ * D.κ) (D.Y ⊓ sub C') (fun z => D.B z ⊔ sub (A z)) J
  have h₂ := v.lenHull_le (Λ' * D.κ) (fun z => D.B z ⊔ sub (A z ⊔ E z)) (sup_le i j)
  have s : v.lenShare (fun z => D.B z ⊔ sub (A z ⊔ E z)) J = ρ * v.lenShare (fun z => D.B z ⊔ sub (A z)) J := by
    rw [Weight.lenShare, Weight.lenShare, ← v.const_mul]
    refine congrArg v (funext fun z => ?_)
    rw [← r z, ← len_inf_sub le_top J _ (Class.top _) (e z) (by have := l.within.within z; within) o (l.3 z), Hom.map_sup, sup_assoc]; simp
  grw [v.lenShare_le_lenShare _ (inf_le_right (a := D.Y ⊓ sub C') (b := J))] at h₁
  grw [v.lenShare_sup_le _ (D.Y ⊓ sub C') J, s, h] at h₂
  have k := len_add le_sup_right (sup_le i j) w
  rw [len_sup] at k
  unfold part
  grw [h₁, h₂, ← eq, ← k]
  exact le_of_eq (by field_simp; ring)

theorem hull_spectator (Q : K.Sub Unit) (p : 0 ≤ Λ) : D.hull v (M * sampledSystem₂ Q fun _ => ⊥) Λ ≤ rk Q * D.hull v M Λ := by
  have ⟨_, _, _⟩ := D.pos
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := D.layer.exists_copy M
  rw [hull, hull, ← mul_div_assoc, mul_comm (sampledSystem₂ N A), D.layer.hull_mul t d n a l, e D.layer]
  gcongr
  have h := D.layer.mul t n a
  generalize D.Y ⊓ sub N = Y, (fun z => D.B z ⊔ sub (A z)) = B, D.sites ∪ T = S at h
  obtain ⟨U, u, o, -⟩ := exists_common_sites Q fun _ : P => ⊥
  obtain ⟨g, k⟩ := Site.exists_disjoint u h.countable
  replace o := On.compl (On.image o g) k
  have s : (sampledSystem₂ Q fun _ : P => ⊥) = sampledSystem₂ (perm g Q) fun _ => ⊥ := sample_eq_iff.2 ⟨g, rfl, by simp⟩
  have ⟨c, y, b, _, w⟩ := h
  rw [s, h.eq (by simp) o, show rk Q = rk (span (lat (perm g Q))) by simp, ← v.lenHull_smul c (Λ * D.κ) (lat (perm g Q)) Y B y b]
  exact v.lenHull_mono le_rfl (by rw [smul_eq_mul, lat_mul, inf_comm]) (fun z => by have := b z; rw [smul_eq_mul, lat_mul]; order)
    (w.smul (lat (perm g Q)) (by sites) fun z => by have := b z; sites)

theorem hull_concave (v M) {a : ℝ} (p : 0 ≤ Λ) (p' : 0 ≤ Λ') (q : 0 ≤ a) (o : a ≤ 1) :
    (1 - a) * D.hull v M Λ + a * D.hull v M (Λ + Λ') ≤ D.hull v M (Λ + a * Λ') := by
  have ⟨_, _, _⟩ := D.pos
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := D.layer.exists_copy M
  simp only [hull, e D.layer, ← mul_div_assoc, ← add_div]
  gcongr
  refine ((v.concaveOn_lenHull _ _ (D.layer.mul t n a).within).2 (show 0 ≤ Λ * D.κ by positivity) (show 0 ≤ (Λ + Λ') * D.κ by positivity)
    (sub_nonneg.2 o) q (by ring)).trans_eq ?_
  dsimp only; congr 1; simp only [smul_eq_mul]; ring

theorem mul_hull_le (r : ∀ z, M.rank z = x) (p : 0 ≤ Λ) (q : 0 ≤ x) : x * D.hull v 1 Λ ≤ D.hull v M Λ := by
  have ⟨_, _, _⟩ := D.pos
  grw [hull, ← mul_div_assoc, D.layer.mul_hull_le r v 1 (Λ * D.κ), mul_one, hull]

end LayerData₂

theorem excess_inf_left₃ (X Y : K.Res.Sub Unit) : exc X (X ⊓ Y) = exc X Y := by
  rw [exc, exc, sup_inf_self]; linarith [rk_sup_add_inf X Y]

theorem lift_cuts [HasLim A] {n e F G} (h : Samp.Cuts (V.map red) n e F G) (s : (sampledSystem₂ N A).Steady v) (s' : (sampledSystem₂ N A * V).Steady v) (l : ∀ z, A z ≤ N)
    (r : ∀ z, exc N (A z) = x) (r' : ∀ z, V.rank z = ρ) (size : V.size = 1) (x0 : 0 ≤ x) (ρ0 : 0 < ρ) (p' : 0 ≤ Λ')
    (f : (sampledSystem₂ (red N) fun z => red (A z)) = F) (ε0 : 0 < ε) : ∃ C ≤ N, (sampledSystem₂ (red C) fun z => red (A z)) = G ∧ ∀ Λ ≥ 0, ∀ᶠ D in thin K v,
      D.part v C A Λ + n * (x * D.hull v V Λ' - Λ' * ρ * (x * v.mass - v.share (fun z => red (A z)) (red C))) ≤
        D.part v N A (Λ + n * ρ * Λ') + Λ' * (v e + ε) := by
  have copy {S : Set Site} (c : S.Countable) : ∃ (E : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ (∀ z, On T (E z)) ∧ sampledSystem₂ ⊤ E = V := by
    obtain ⟨N, E, T, t, d, -, a, -, rfl⟩ := V.exists_off c
    have := HasLim.of_on t a
    exact ⟨E, T, t, d, a, by rw [eq_of_le_of_rk_le (le_top (a := N)) (by simpa using size.ge)]⟩
  induction h generalizing ε with
  | zero j d q =>
    subst f
    obtain ⟨J, j', rfl⟩ := Samp.isSub_iff.1 j
    obtain ⟨C, i, rfl⟩ := exists_red_le j'
    refine ⟨C, i, rfl, fun Λ p => .of_forall fun D => ?_⟩
    have ⟨_, _, _⟩ := D.pos
    have := D.layer.within; have := v.nonneg q d
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (v.lenHull_mono le_rfl (by gcongr) fun _ => le_rfl) (by positivity)) (by positivity)
  | @succ n e₁ e₂ e X Y Z h st d le ind =>
    obtain ⟨C, i, rfl, ih⟩ := ind (ε := ε / 3) f (by positivity)
    obtain ⟨δ, δ0, R, cR, gen⟩ := thin_generates (c := x * v.mass - v.share (fun z => red (A z)) (red C) + ε / 3 / ρ) s l r i
      (by linarith [show 0 < ε / 3 / ρ by positivity]) Λ'
    obtain ⟨S, cS, oN, oC, a⟩ := exists_common_sites₂ N C A
    obtain ⟨E, T, cT, dT, oE, eV⟩ := copy (cS.union cR)
    obtain ⟨dT, dR⟩ := Set.disjoint_union_left.1 dT
    have := HasLim.of_on cT oE; have := h.bdd; have := st.bdd
    rw [← eV, Samp.map_sampled_of_le _ fun _ => le_top] at st
    obtain ⟨J, j, -, k, rfl⟩ := st.exists_off (S := S) (by sites) (fun z => by have := a z; sites) (by sites) (fun z => by have := oE z; sites)
      Set.countable_empty (by simp) (by simp) (by simp) (by simp)
    obtain ⟨C', i', rfl⟩ := exists_red_le (j.trans inf_le_left)
    refine ⟨C', i'.trans i, rfl, fun Λ p => ?_⟩
    rw [← eV, sampled_mul_of_disjoint dT oN a (Class.top _) oE] at s'
    have small : v.limShare (fun z => A z ⊔ E z) C' ≤ v e₂ := (s'.limShare_le C').trans <| v.mono fun z => le_trans (by
      have := oE z
      have m : red N ⊓ (red (A z) ⊔ red (E z)) ≤ red (N ⊓ ⊤ ⊓ (A z ⊔ E z)) := by
        rw [inf_comm, sup_inf_assoc_of_le _ (red.mono (l z)), ← red.map_inf_of_indep (by sites)]
        exact sup_le (red.mono (by simp [l z])) (red.mono (by order))
      dsimp only; grw [← m, ← excess_inf_left₃ (red C'), ← inf_assoc, inf_of_le_left (red.mono (i'.trans i)), excess_inf_left₃]) (k z)
    have gen : ∀ᶠ D in thin K v, x * D.hull v V Λ' ≤
        D.part v C (fun z => A z ⊔ E z) Λ' + Λ' * (ρ * (x * v.mass - v.share (fun z => red (A z)) (red C)) + ε / 3) := by
      refine ⟨δ, δ0, _, cR.union cT, fun D t d => ?_⟩
      rw [Set.disjoint_union_left] at d
      obtain ⟨D', t, e₁, e₂, e₃⟩ := D.exists_mul cT d.2.symm (Class.top _) oE (fun _ => le_top) (eV ▸ r') ρ0 t
      have := mul_le_mul_of_nonneg_left (gen D' t (by simp [e₁, d.1, dR])) ρ0.le
      simp only [e₂, e₃, one_mul, eV, top_inf_eq, sup_comm (E _)] at this
      exact (le_of_eq (by field_simp)).trans (this.trans_eq (by field_simp))
    filter_upwards [ih (Λ + ρ * Λ') (by positivity), thin_small (c := v e₂ + ε / 3) (small.trans_lt (by linarith)), gen,
      thin_off ⊤ E] with D ih small gen ⟨_, o⟩
    have step := D.step cS oC a (fun z => by have := o z; have := oE z; sites) (fun z => by rw [← r' z, ← eV, Samp.rank_sampledSystem]) i' p p' ρ0.le small
    have m : v.share (fun z => red (A z)) (red C') ≤ v.share (fun z => red (A z)) (red C) := v.mono fun z => excess_mono₃ (red.mono i') le_rfl
    have b := v.mono le
    simp only [Samp.size_map, size, one_mul, v.map_add] at b
    push_cast
    rw [show Λ + (n + 1) * ρ * Λ' = Λ + ρ * Λ' + n * ρ * Λ' by ring]
    linear_combination ih + step + gen + Λ' * b + (n + 1) * Λ' * ρ * m

theorem newton {e w} (h : (M.map red).HasCut w (V.map red) t x e) (le : v ≤ w) (s : M.Steady v) (s' : (M * V).Steady v) (r : ∀ z, M.rank z = x) (r' : ∀ z, V.rank z = ρ)
    (size : V.size = 1) (ρ0 : 0 < ρ) (t0 : 0 < t) (p : 0 ≤ Λ) (p' : 0 ≤ Λ') (ε0 : 0 < ε) : ∀ᶠ D in thin K v,
      D.hull v 1 Λ + t * D.hull v V Λ' ≤ D.hull v M (Λ + t * ρ * Λ') / x + (e * w.mass + ε) * (Λ + 2 * t * ρ * Λ') := by
  have x0 := h.generates.pos
  have e0 : 0 ≤ (e * w.mass + ε) * Λ := by have := h.generates.nonneg; have := w.mass_nonneg; positivity
  obtain ⟨-, G, _, ⟨-, -, Q, n, f, sp, q, c, rfl, time, err⟩, g⟩ := h
  obtain ⟨Q', eQ⟩ := red_surjective Q.source
  have rQ : rk Q' = Q.size := by simp [Samp.size, ← eQ]
  have sub (M : Samp K P) : (M * sampledSystem₂ Q' fun _ => ⊥).IsSub M := by
    simpa [← Samp.one_def] using (Samp.IsSub.refl M).mul (Samp.isSub_sampled_of_le (A := fun _ : P => ⊥) (le_top (a := Q')))
  obtain ⟨N, A, T, cT, -, -, a, l, eM⟩ := (M * sampledSystem₂ Q' fun _ => ⊥).exists_off Set.countable_empty
  have := HasLim.of_on cT a
  replace s := eM ▸ s.isSub (sub M)
  have rN (z) : exc N (A z) = Q.size * x := by rw [← Samp.rank_sampledSystem, eM]; simp [r, rQ, mul_comm]
  replace g := g.le_mean
  simp only [Samp.size_map, size, one_pow, mul_one, one_mul, Samp.rank_map, funext r', w.const] at time err g
  replace err := (le f c.bdd c.nonneg).trans err
  replace g : Q.size * x * (v.mass - e * w.mass) ≤ v G.rank := by
    have := le (fun z => Q.size * x - G.rank z) (by fun_prop) fun z => by simpa [size, r, sp z, mul_comm] using c.rank_le z
    rw [v.map_sub, w.map_sub, v.const, w.const] at this; linarith
  have n0 := t0.trans_le time
  obtain ⟨C, i, rfl, k⟩ := lift_cuts (ε := n * ρ * (Q.size * x * ε)) c s (by rw [eM, mul_right_comm]; exact s'.isSub (sub _)) l rN r' size (by positivity) ρ0 p'
    (by rw [← Samp.map_sampled_of_le _ l, eM, Samp.map_mul, Samp.map_sampled_of_le _ fun _ => bot_le, eQ]; simpa using congrArg (_ * ·) sp.eq_sampled_source_bot.symm) (by positivity)
  replace g : _ ≤ v.share (fun z => red (A z)) (red C) := g.trans_eq (congrArg v (funext fun _ => Samp.rank_sampledSystem ..))
  filter_upwards [k Λ p, thin_generates (c := Q.size * x * (e * w.mass + ε)) s l rN i (by linarith [show 0 < Q.size * x * ε by positivity]) Λ, thin_eq l]
    with D k gen eq
  grw [← eq, eM, D.hull_spectator Q' (by positivity), rQ] at k
  have far : D.hull v 1 Λ + n * D.hull v V Λ' ≤ D.hull v M (Λ + n * ρ * Λ') / x + (e * w.mass + ε) * (Λ + 2 * n * ρ * Λ') := by
    rw [← sub_le_iff_le_add, le_div_iff₀ x0]
    refine le_of_mul_le_mul_left ?_ q
    have : 0 ≤ Q.size * x * ε * (n * ρ * Λ') := by positivity
    linear_combination k + gen + n * Λ' * ρ * g + Λ' * err + this
  have near := (le_div_iff₀' x0).2 (D.mul_hull_le (v := v) r p x0.le)
  obtain ⟨a, a0, a1, rfl⟩ : ∃ a ≥ 0, 0 ≤ 1 - a ∧ a * n = t := ⟨t / n, by positivity, sub_nonneg.2 ((div_le_one n0).2 time), by field_simp⟩
  have := div_le_div_of_nonneg_right (D.hull_concave (Λ' := n * ρ * Λ') v M p (by positivity) a0 (by linarith)) x0.le
  simp only [← mul_assoc] at this
  linear_combination this + a * far + (1 - a) * (near + e0)

end RankTwoForms.Same.Twist
