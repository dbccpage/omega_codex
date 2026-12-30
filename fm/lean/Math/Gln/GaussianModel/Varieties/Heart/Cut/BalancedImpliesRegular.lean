import Gln.GaussianModel.Varieties.Heart.Cut.Imbalance

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked
open Fintype (card)
open FormsAsCovers.Hall.Angles (RankFn)
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R M M' N : Type} [OpField R] [Algebra Qbar R] [Fintype N] {n m l k : ℕ} [NeZero n] {s : Scale S.width}
  {θ δ : ℝ} {a c : ℤ} {A E Y : FiniteComplexes X R} {L : Layers X} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

theorem exists_step_le {f : ℕ → ℝ} {N : ℕ} (h : f (N + 1) - f 0 ≤ (N + 1) * δ) : ∃ i < N + 1, f (i + 1) - f i ≤ δ := by
  simpa using Finset.exists_le_of_sum_le (g := fun _ => δ) (s := .range (N + 1)) (by simp) ((Finset.sum_range_sub f _).trans_le (by simpa using h))

theorem three_le {f : ℤ → ℝ} (h : ∀ a, 0 ≤ f a) {i} (le : i + 2 ≤ l) : f (a + i) + f (a + i + 1) + f (a + i + 1 + 1) ≤ ∑ i : Fin (l + 1), f (a + i.1) :=
  by simpa [add_assoc, Finset.sum_insert, Fin.ext_iff] using Finset.sum_le_univ_sum_of_nonneg (s := ({⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩} : Finset (Fin (l + 1)))) fun i => h (a + i.1)

theorem last_le {N ζ v ε p q p' q' P Q P' Q' x y x' y' C K M : ℝ} (pos : 0 ≤ N) (w : N * (ζ * v) = δ) (_ : 0 ≤ δ) (small : (2 * l + 70) * ζ * v ≤ ε * v)
    (_ : P + Q + (P' + Q') / 10 - (p + q + (p' + q') / 10) ≤ δ) (_ : N * x - x' ≤ 2 * δ) (_ : N * y - y' ≤ 2 * δ) (c : 0 ≤ C) (k : 0 ≤ K) :
    (l + 1 : ℕ) * (2 * δ) + N * M - y' - x' + (N * C + 2 * (δ + (δ + (δ + (P - p)))) + 16 * δ) + (N * K + 2 * (δ + (δ + (δ + (Q - q)))) + 16 * δ) +
      (N * C + 2 * (δ + (δ + (δ + (P' - p')))) + 16 * δ + (N * K + 2 * (δ + (δ + (δ + (Q' - q')))) + 16 * δ)) / 10 + 6 * δ ≤ N * (ε * v + 2 * (C + K + |M - x - y|)) := by
  push_cast
  linarith [congr(l * $w), mul_le_mul_of_nonneg_left small pos, mul_nonneg pos c, mul_nonneg pos k, mul_nonneg pos (abs_nonneg (M - x - y)),
    mul_le_mul_of_nonneg_left (le_abs_self (M - x - y)) pos]

set_option maxHeartbeats 1600000 in
variable (X R) in
theorem eventually_regular : ∀ᶠ m : ℕ in .atTop, ∀ {s l} (P : ThreeBundles (S := S) R m s l) (a : ℤ), a = 2 * S.width + 7 → ∀ (b : ℕ) (t), ∀ ε > 0, ∃ s', ∃ η > 0, ∀ᶠ n : ℕ in .atTop,
    ∀ [NeZero n] (_ : Setup X R n m s) (z : Place X R n) (U V : Marked.Formula S.Spot R Unit) (g g' : Fin 2 → _), Bounded U t (b + 1) → Bounded V t (b + 1) →
      letI x := P.src.marked z (a + P.c)
      letI y := P.tgt.marked z (a + P.c)
      letI M (a : ℤ) := P.mid.marked z (a + P.c)
      (∀ k, Local x y s' (η * z.vol n) (g k) ∧ Local x y s' (η * z.vol n) (g' k)) → ∀ i : ℕ, i + 2 ≤ l →
        kosHom (axis X Unit n _) (M · |>.val U) (M · |>.val V) (a + i) ≤ card (Finset (Fin (S.width + 1))) * (ε * z.vol n + 2 * (
          cokernel (x.val U) (y.val U) (y.val V) (g · |>.compLeft Unit) + kernel (x.val U) (x.val V) (y.val V) (g' · |>.compLeft Unit) +
          |∑ i ∈ Finset.range (l + 1), exc ((M (a + i)).val U) ((M (a + i)).val V) - exc (x.val U) (x.val V) - exc (y.val U) (y.val V)|)) := by
  filter_upwards [eventually_exists_spread_robust X R, eventually_close X R] with m robust close s l P a ha b t ε ε0
  have high := P.high; have wide := P.wide
  have c : (m : ℤ) ≤ P.c := by omega
  obtain ⟨C, defines⟩ := eventually_defines X R s c (b + 1)
  obtain ⟨B, s₁, s₂, bB, CB⟩ := (P.src.small.and <| P.tgt.small.and <| (Filter.eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C))).exists
  obtain ⟨ζ, ζ0, hζ⟩ := exists_pos_mul_lt ε0 (2 * l + 70)
  obtain ⟨D, D0, size⟩ := exists_testObject_le X P.tgt.K (a + P.c)
  obtain ⟨N, long⟩ := exists_nat_ge (5 * D / ζ)
  replace close {θ l} (G : Rig R s θ l) := (Finset.Icc (0 : ℤ) s.v).eventually_all.2 fun a h => close G.K (a + P.c) (by have := G.le 1; simp at h; omega) t (b + 1) ζ ζ0
  obtain ⟨s', η, η0, robust⟩ := robust s P.c c B (N + 1) ζ ζ0 (slight_le.and <| (close P.src).and <| (close P.tgt).and (close P.mid))
  obtain ⟨η', η1, small⟩ := exists_pos_mul_lt ζ0 ((b + 1 : ℕ) + (b + 1 : ℕ))
  clear close
  classical
  refine ⟨s' ∪ t, min η η', by positivity, ?_⟩
  filter_upwards [robust] with n ⟨L, k, j, d, top, ⟨(room : top ≤ n), f₁, f₂, f₃⟩, ht, hj, ne, robust⟩ _ Z z U V g g' hU hV loc i hi
  have v0 := z.vol_nonneg (n := n); have := pi_gt_three; have := Z.small
  obtain ⟨E, -, f, -, -, dU, -, mU⟩ := defines Z U hU
  obtain ⟨E', Y, f', u, tri, dV, low, mV⟩ := defines Z V hV
  obtain ⟨core, A, A', _, p, q, v, tq, bounds, error⟩ := P.exists_cuts Z f u ⟨low, (Z.narrow_free c).2.mono⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, card L.N * (ζ * z.vol n) = δ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ by positivity
  have ht' (o) (h : o ≤ N + 1) (i) : k + o * d + L.ht i ≤ top := by grw [h, ht]
  have value {A} (f : A ⟶ sheaf R Unit ((P.c : ℤ) • (polar X n).deg)) (low : Z.σ.below (3 * π) A) {θ} (G : Rig R s θ l) (o) (h : o ≤ N + 1) : ∃ B, (G.view z L (k + o * d)).Yields a f B :=
    ⟨_, ((nonempty_model (l := S.width + 3) (b := m) Z.good f le_rfl (mod_cast P.far) (Z.vanish low)).some.yields Z G z (ht' o h · |>.trans room)).1⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → _, ∀ o, P.tgt.rank z L (k + o * d) a = r o := ⟨_, fun _ => rfl⟩
  obtain ⟨o, lt, step⟩ := exists_step_le (N := N) (δ := δ) (f := fun o => (r o).r (p false ≫ f) + (r o).r (q false) + ((r o).r (p true ≫ f) + (r o).r (q true)) / 10) <| by
    have le {A} (f : A ⟶ sheaf R Unit ((P.c : ℤ) • (polar X n).deg)) (low : Z.σ.below (3 * π) A) : (r (N + 1)).r f - (r 0).r f ≤ (N + 1) * δ / 5 := by
      obtain ⟨_, y⟩ := value f low P.tgt _ le_rfl
      grw [← RankFn.nonneg (r 0), ← hr, show (P.tgt.rank ..).r f = _ from y.rank, realModuleDim_mono y.le, rdim_pi_univ_eq_sum,
        size z L _ _ _ (by dsimp only [View.degree]; module) le_rfl (ht' _ le_rfl · |>.trans room), ← long, ← hδ]
      simp; field_simp; nlinarith [mul_nonneg (card L.N).cast_nonneg v0]
    linarith [mul_nonneg N.cast_nonneg δ0, le (p false ≫ f) (bounds _).1, le (p true ≫ f) (bounds _).1, le (q false) (bounds _).2.1, le (q true) (bounds _).2.1]
  obtain ⟨σ, robust⟩ := robust o lt
  have near i := (ht' o lt.le i).trans room
  have x : Faithful δ a P.c σ P.src z t (b + 1) := fun _ h => hδ ▸ f₁ a (by simp; omega) z σ h (ht' o lt.le) hj
  have y : Faithful δ a P.c σ P.tgt z t (b + 1) := fun _ h => hδ ▸ f₂ a (by simp; omega) z σ h (ht' o lt.le) hj
  have w (i) (h : a ≤ i ∧ i ≤ s.v) : Faithful δ i P.c σ P.mid z t (b + 1) := fun _ h => hδ ▸ f₃ i (by simp; omega) z σ h (ht' o lt.le) hj
  let Loc := Local (P.src.marked z (a + P.c)) (P.tgt.marked z (a + P.c)) (s' ∪ t) (min η η' * z.vol n)
  have keep {g} (loc : Loc g) {T} (h : Bounded T t (b + 1)) :
      exc ((rows L.N ((P.src.marked z (a + P.c)).val T)).map ((g.compLeft Unit).compLeft _)) (rows L.N ((P.tgt.marked z (a + P.c)).val T)) ≤ δ := by
    grw [map_rows, excess_pi₂, (Local.mono loc Finset.subset_union_right le_rfl).val h, min_le_right, ← hδ, ← small.le, mul_assoc]
  have cut {A} (f : A ⟶ _) (low : Z.σ.below (3 * π) A) (mass : Z.σ.mass A ≤ 4 * C * vol S n) : ∃ Q Q', Sees (c := P.c) σ P.src z a δ f Q ∧ Sees σ P.tgt z a δ f Q' ∧
      ∀ g, Loc g → exc (Q.map ((g.compLeft Unit).compLeft _)) Q' ≤ δ + (δ + ((r (o + 1)).r f - (r o).r f)) := by
    obtain ⟨_, y₁⟩ := value f low P.src o lt.le
    obtain ⟨_, y₂⟩ := value f low P.tgt o lt.le
    obtain ⟨_, y₃⟩ := value f low P.tgt (o + 1) lt
    refine ⟨_, _, x.cut y₁, y.cut y₂, fun g loc => excess_inf_le₃.trans (add_le_add ?_ ?_)⟩
    · exact (excess_mono₄ (map_mono (inf_le_of_left_le (by simp [sol]))) (by simp [sol])).trans (keep loc (T := whole Set.finite_empty) ⟨⟨Set.finite_empty, nofun⟩, by simp [whole]⟩)
    have := one_le_vol (S := S) (NeZero.pos n)
    rw [← excess_map_eq_excess_comap, ← map_comp, ← hr, ← hr, ← hδ, show (P.tgt.rank ..).r f = _ from y₃.rank, show (P.tgt.rank ..).r f = _ from y₂.rank]
    exact robust Z P.src P.tgt z s₁ s₂ (by omega) bB (by grw [mass, CB]) low (Local.mono loc Finset.subset_union_left (by grw [min_le_left])) y₁ y₂
      (by convert y₃ using 2; ring)
  have mY := Z.σ.isNorm.le_add tri.isExt.rot
  rw [Z.σ.mass_shift] at mY
  have := Z.σ.mass_nonneg E; have := Z.σ.mass_nonneg (sheaf R Unit ((P.c : ℤ) • (polar X n).deg))
  choose _ _ p₁ p₂ p₃ using fun i => cut (p i ≫ f) (bounds i).1 (by linarith [(bounds i).2.2.1])
  choose _ _ q₁ q₂ q₃ using fun i => cut (q i) (bounds i).2.1 (by linarith [(bounds i).2.2.2])
  have quot i := Sees.quot_le tri (x.sees hU dU) (x.sees hV dV) (y.sees hU dU) (y.sees hV dV) (p₁ i) (p₂ i) _ fun k => add_le_add (keep (loc k).1 hV) (p₃ i _ (loc k).1)
  have sub i := Sees.sub_le tri (x.sees hU dU) (x.sees hV dV) (y.sees hU dU) (y.sees hV dV) (tq i) (q₁ i) (q₂ i) _ fun k => add_le_add (keep (loc k).2 hU) (q₃ i _ (loc k).2)
  have rank {θ l a} {G : Rig R s θ l} (x : Faithful δ a P.c σ G z t (b + 1)) (le) := abs_sub_le_iff.1 ((x.sees hU dU le).exc (x.sees hV dV le) tri)
  simp only [excess_pi₂] at rank
  replace error := error z L _ a near (by omega)
  beta_reduce at error
  grw [quot, quot, sub, sub, cokernel_rows, kernel_rows, Finset.sum_le_sum fun (i : Fin (l + 1)) _ => sub_le_iff_le_add.1 (rank (w (a + i.1) (by omega)) (by omega)).2] at error
  have main := Z.kosHom_le (a := a + i) P.mid z near core (·.isExact tri) (by omega) fun i _ _ => ⟨dU _ z L _ i (by omega), dV _ z L _ i (by omega)⟩
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := L.N)))
  rw [← kosHom_rows, ← σ.kosHom_eq]
  refine ((kosHom_close _ fun i _ _ => ⟨w i (by omega) U hU, w i (by omega) V hV⟩).trans (add_le_add_left main _)).trans ?_
  rw [mul_left_comm (card L.N : ℝ), mul_comm 6, mul_assoc _ 6, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((add_le_add_left ((three_le (f := fun a => core.error (P.mid.rank z L (k + o * d) a)) (fun _ =>
    (add_nonneg (RankFn.dim_nonneg ..) (RankFn.dim_nonneg ..)).trans (core.le_error _)) hi).trans error) _).trans ?_) (Nat.cast_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_range]
  refine last_le (Nat.cast_nonneg _) hδ δ0 (mul_le_mul_of_nonneg_right hζ.le v0) step (rank x (by omega)).1 (rank y (by omega)).1 ?_ ?_
  exacts [excess_nonneg₅, excess_nonneg₅]

end GaussianVarieties.Heart
