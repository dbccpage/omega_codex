import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.Additivity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.ApproximateGeneration
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.FiniteDegree

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {W : ℕ → Sys Ω} {a γ η ρ σ : ℝ} {i : ℕ}

variable (𝓕) in
structure EventuallyHasRoof (N : ℕ → Sys Ω) (A i : ℕ) (γ : ℝ) : Prop where
  rational : 𝓕.Rational N
  vol : 𝓕.vol N = 1
  late : ∀ᶠ L in 𝓕.pads (A * 𝓕.unit ·), Good 𝓕 N (fun n => (L n).1) A ∧ ∃ R Y σ, 𝓕.Rational R ∧ 𝓕.Over Y ∧ Factor 𝓕 (fun n => (L n).1) R ∧
    𝓕.HasShare (Y * N ^ i) R σ ∧ 1 - γ ≤ σ ∧ 𝓕.inter N R ≤ A * (1 + γ)

theorem Pencil.slow_has (w : Pencil 𝓕 W) (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ L in 𝓕.pads (a * j * 𝓕.unit ·), Has 𝓕 W 1 (i * j) (fun n => (L n).1) σ) :
    ∀ᶠ k in 𝓕.slow, ∀ᶠ L in (𝓕.scale k).pads fun n => a * k n * 𝓕.unit n, (𝓕.Over fun n => (L n).1) → Has (𝓕.scale k) W k i (fun n => (L n).1) σ := by
  let P (δ w : ℝ) (j n : ℕ) (X : Sys Ω) (S : Sys Ω × Sys Ω) := V.Narrow S.1 (δ * w) δ ∧
    Long V.const (W n) (i * j) (δ / j * (S.1 * X).rank) (S.1 * X) S.2 ∧ σ - δ ≤ S.2.rank / ((W n).rank ^ (i * j) * (S.1 * X).rank)
  have mono {δ ε w w' j n X S} (d : 0 < δ) (l : δ ≤ ε) (z : 0 ≤ w') (l' : w ≤ w') (h : P δ w j n X S) : P ε w' j n X S :=
    ⟨h.1.mono (by grw [l', l]) l, h.2.1.mono (by have := (S.1 * X).rank_nonneg; gcongr), by linarith [h.2.2]⟩
  have : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ z in V.pads (a * j * 𝓕.unit n), ∃ S, P (1 / j) (𝓕.unit n) j n z.1 S := by
    filter_upwards [h, eventually_gt_atTop 0] with j h p
    have d : (0 : ℝ) < 1 / j := by positivity
    refine eventually_of_pads (h.mono fun L ⟨O, S, τ, o, c, l⟩ => ?_)
    filter_upwards [o _ d, c.long (1 / j / j) (by positivity), c.share.eventually_const_le ((sub_lt_self σ d).trans_le l)] with n x y z
    exact ⟨(O n, S n), x, by simpa using y, by simpa using z⟩
  filter_upwards [slow_of_eventually this, slow_tendsto, slow_pos] with k h t p
  filter_upwards [pads_of_eventually (𝓕 := 𝓕.scale k) h] with L h x
  obtain ⟨S, s⟩ := exists_diagonal_pos (l := 𝓕.𝒰) (p := fun δ n => P δ ((𝓕.scale k).unit n) (k n) n (L n).1) (fun δ d => by
    filter_upwards [h, ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t).eventually_le_const d] with n h (l : 1 / _ ≤ _)
    exact h.imp fun _ => mono (by have := p n; positivity) l (unit_pos ..).le (𝓕.unit_le_scale k n)) fun d l => mono d l (unit_pos ..).le le_rfl
  simp only [P, eventually_and] at s
  have o : (𝓕.scale k).Null fun n => (S n).1 := fun δ d => (s δ d).1
  obtain ⟨T, τ, c, e⟩ := Pencil.exists_cuts (𝓕 := 𝓕.scale k) (i := i) (k := k) (P := fun n T => T = (S n).2) ⟨w.over, w.size⟩ (o.over.mul x)
    fun δ d => (s δ d).2.1.mono fun _ h => ⟨_, h, rfl⟩
  exact ⟨_, T, τ, o, c, le_of_forall_sub_le fun δ d => ge_of_tendsto c.share (by filter_upwards [e, (s δ d).2.2] with n e h; rwa [e])⟩

theorem exists_blocks (p : 0 < γ) : ∃ i I : ℕ, 1 ≤ γ * I ∧ i ≤ I ∧ (1 - γ) * I ≤ i ∧ (2 * I + 2) / (I - i + 1) ^ 2 ≤ γ := by
  obtain ⟨l, a⟩ := exists_nat_ge (1 / γ)
  obtain ⟨g, b⟩ := exists_nat_gt (2 * (l + 1) / γ)
  have g1 : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (Nat.cast_pos.1 (b.trans_le' (by positivity)))
  rw [div_le_iff₀ p] at a
  rw [div_lt_iff₀ p] at b
  refine ⟨l * g, l * g + g, ?_, by omega, ?_, ?_⟩ <;> push_cast
  · linear_combination (g : ℝ) * (a + p) + g1
  · linear_combination (g : ℝ) * (a + p)
  · rw [add_sub_cancel_left, div_le_iff₀ (by positivity)]
    linear_combination (g + 1 : ℝ) * (b + p) + 2 * l.cast_nonneg (α := ℝ)

theorem exists_roofed {T : ℕ → Sys Ω → Prop} (add : V.IsAdditive) (ρ0 : 0 < ρ) (γ0 : 0 < γ) (γ1 : γ < 1) (η0 : 0 < η) (t : ∀ n, ∀ᶠ q in V.pads ρ, T n q.1) :
    ∃ (q : ℕ → Sys Ω) (𝓕 : Family V) (u : ℕ → ℕ) (A i : ℕ), (∀ n, T n (q n) ∧ V.Finite (q n)) ∧ (∀ n, 𝓕.unit n = ρ * u n) ∧
      (𝓕.Rational fun n => q n ^ u n) ∧ 1 ≤ γ * A ∧ (1 - γ) * A ≤ i ∧ ∀ᶠ k in 𝓕.slow, EventuallyHasRoof (𝓕.scale k) (fun n => (q n ^ u n) ^ k n) A i γ ∧
        ∀ᶠ p in (𝓕.scale k).pads (η * A * (𝓕.scale k).unit ·), Good (𝓕.scale k) (fun n => (q n ^ u n) ^ k n) (fun n => (p n).1) (η * A) := by
  obtain ⟨i, I, big, le, near, loss⟩ := exists_blocks γ0
  have i0 := pos_of_mul_pos_right (one_pos.trans_le big) γ0.le
  obtain ⟨θ, θ0, has, θ1⟩ := ((eventually_has (V := V) le).and (eventually_le_nhds (by positivity : 0 < I * γ / (2 * i + 1)))).exists_gt
  obtain ⟨C, sharp⟩ := exists_sharp add ρ0
  obtain ⟨q, t, late⟩ : ∃ q : ℕ → Sys Ω, (∀ n, T n (q n)) ∧ ∀ n m : ℕ, m ∈ Finset.Ioc 0 ((n + 1) ^ 3) → ∀ a ∈ ({1, η} : Finset ℝ),
      ∀ᶠ z in V.pads (a * (ρ * m)), Sharp V C ρ ((n + 1) ^ 3) (q n) z.1 (a * (ρ * m)) := by
    have := V.pads_neBot ρ0
    choose q t h using fun n : ℕ => ((t n).and ((eventually_all_finset (Finset.Ioc (0 : ℕ) ((n + 1) ^ 3))).2 fun (m : ℕ) h => (eventually_all_finset {1, η}).2 fun a x =>
      sharp ((n + 1) ^ 3) (a * (ρ * m)) (mul_pos (by grind) (mul_pos ρ0 (Nat.cast_pos.2 (Finset.mem_Ioc.1 h).1))))).exists
    exact ⟨_, t, h⟩
  choose z first using fun n => @Eventually.exists _ _ _ (V.pads_neBot (by positivity))
    (late n (n + 1) (Finset.mem_Ioc.2 ⟨n.succ_pos, Nat.le_self_pow three_ne_zero _⟩) 1 (by simp))
  obtain ⟨𝓕, u, unit, small, W, G, B, b, two, inverse⟩ : ∃ (𝓕 : Family V) (u : ℕ → ℕ), (∀ n, 𝓕.unit n = ρ * u n) ∧ (∀ᶠ n in 𝓕.𝒰, u n ≤ (n + 1) ^ 2) ∧
      Inverts 𝓕 (fun n => q n ^ u n) θ := by
    let 𝓕 := ofUnit V (fun n => ρ * (n + 1 : ℕ)) (fun _ => by positivity) ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop ρ0)
    have v := (good_of_sharp (𝓕 := 𝓕) (u := (· + 1)) (fun _ => rfl) one_pos (.of_forall fun n => ⟨Nat.le_self_pow three_ne_zero (n + 1), first n⟩)).2.1
    obtain ⟨k, h, p, l⟩ := ((frequently_inverts (w := C) (.of_forall fun n => V.width_mono (width_pow (first n).left _) (show _ ≤ C * (ρ * _) by linarith)) v θ0).and_eventually
      (slow_pos.and (slow_le ((tendsto_add_atTop_nat 1).mono_left 𝓕.le_atTop)))).exists
    exact ⟨𝓕.scale k, fun n => (n + 1) * k n, fun n => by rw [𝓕.unit_scale p, Nat.cast_mul]; exact mul_assoc ..,
      l.mono fun n l => (Nat.mul_le_mul_left _ l).trans_eq (sq _).symm, by simpa only [pow_mul]⟩
  have b0 : 0 < B := Nat.pos_of_ne_zero fun z => by simpa [z] using one_pos.trans_le b.long
  let P (a : ℝ) (j n : ℕ) (z : Sys Ω × ℝ) := u n * j ≤ (n + 1) ^ 3 ∧ Sharp V C ρ ((n + 1) ^ 3) (q n) z.1 (a * j * 𝓕.unit n)
  replace late (a) (m : a ∈ ({1, η} : Finset ℝ)) : ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, ∀ᶠ z in V.pads (a * (I * B) * j * 𝓕.unit n), P (a * (I * B)) j n z := by
    filter_upwards [eventually_gt_atTop 0] with j p
    filter_upwards [small, 𝓕.le_atTop (eventually_ge_atTop (j * (I * B)))] with n x (y : _ ≤ _)
    have u0 := Nat.cast_pos.1 (pos_of_mul_pos_right (unit n ▸ 𝓕.unit_pos n) ρ0.le)
    have := Nat.cast_pos.1 i0
    have l : u n * j * (I * B) ≤ (n + 1) ^ 3 := by rw [mul_assoc]; exact Nat.mul_le_mul x (y.trans n.le_succ)
    have e : a * (I * B) * j * 𝓕.unit n = a * (ρ * (u n * j * (I * B) : ℕ)) := by push_cast [unit]; ring
    simp only [P, e]
    exact (late n _ (Finset.mem_Ioc.2 ⟨by positivity, l⟩) a m).mono fun _ h => ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans l, h⟩
  have scale {k} (p : ∀ n, 0 < k n) (a n) : a * (𝓕.scale k).unit n = a * k n * 𝓕.unit n := by rw [𝓕.unit_scale p]; ring
  have good {k a} {L : ℕ → Sys Ω × ℝ} (p : ∀ n, 0 < k n) (a0 : 0 < a) (h : ∀ᶠ n in 𝓕.𝒰, P a (k n) n (L n)) :
      Good (𝓕.scale k) (fun n => (q n ^ u n) ^ k n) (fun n => (L n).1) a := by
    simp only [← pow_mul, P, ← scale p] at h ⊢
    exact (good_of_sharp (𝓕 := 𝓕.scale k) (fun n => by simp only [𝓕.unit_scale p, unit, Nat.cast_mul, mul_assoc]) a0 h).2.2
  have own := late 1 (by simp)
  rw [one_mul] at own
  have divides : ∀ᶠ k in 𝓕.slow, Divides (𝓕.scale k) (fun n => (q n ^ u n) ^ k n) W (fun n => G n ^ k n) k B θ := by
    filter_upwards [b.slow, Has.diagonal inverse, slow_tendsto] with k b h t using ⟨b, t, by convert h using 2; simp [mul_pow, pow_right_comm _ B]⟩
  replace has : ∀ᶠ j : ℕ in atTop, ∀ᶠ L in 𝓕.pads (I * B * j * 𝓕.unit ·), Has 𝓕 W 1 (i * B * j) (fun n => (L n).1) (1 - γ) := by
    have {α : Type} {f : Filter α} {P : α → Prop} (Q : α → Prop) (_ : f.NeBot) (h : ∀ᶠ z in f, P z) : ∃ z, P z ∧ (Q z → ∀ᶠ z in f, Q z) := by_contra fun n =>
      n ⟨_, h.exists.choose_spec, fun _ => h.mono fun _ h => by_contra fun q => n ⟨_, h, q.elim⟩⟩
    obtain ⟨L, h⟩ := skolem.1 ((own.and (eventually_gt_atTop 0)).mono fun j ⟨h, _⟩ => this (fun L => Has 𝓕 W 1 (i * B * j) (fun n => Prod.fst (L n)) (1 - γ))
      (𝓕.neBot_pads fun n => by have := 𝓕.unit_pos n; positivity) (pads_of_eventually (w := (I * B * j * 𝓕.unit ·)) (P := P (I * B) j) h))
    obtain ⟨h, worst⟩ := eventually_and.1 h
    exact ((has 𝓕 _ W G B (fun j n => (L j n).1) b two ((h.and (eventually_gt_atTop 0)).mono fun j ⟨h, p⟩ =>
      (good_of_sharp (a := I * B * j) unit (by positivity) (h.mono fun _ h => ⟨(Nat.le_mul_of_pos_right _ p).trans h.1, h.2⟩)).2.2)
      (divides.and ((slow_pos.and (slow_of_eventually h)).mono fun k h => good h.1 (by positivity) h.2))).and worst).mono
        fun _ h => h.2 (h.1.mono (by linarith))
  refine ⟨q, 𝓕, u, I * B, i * B, fun n => ⟨t n, .of_width (first n).left⟩, unit, b.left, ?_, ?_, ?_⟩ <;> push_cast
  · grw [← Nat.one_le_cast.2 b0, mul_one, ← big]
  · linear_combination (B : ℝ) * near
  rw [le_div_iff₀ (by positivity)] at θ1
  filter_upwards [two.slow_has has, divides, slow_pos, slow_of_eventually own, slow_of_eventually (late η (by simp))] with k has d p x y
  refine ⟨⟨d.left, d.vol, ?_⟩, ?_⟩ <;> simp only [scale p, Nat.cast_mul]
  · filter_upwards [has, pads_of_eventually (𝓕 := 𝓕.scale k) x] with L has x
    have g := good p (by positivity) x
    obtain ⟨O, S, σ, o, s, l⟩ := has g.rational.over
    obtain ⟨R, Y, r, y, f, sub, degree⟩ := d.exists_rational_roof_inter_le g o s
    exact ⟨g, R, _, σ, r, (s.over (by linarith)).mul y.over, f, sub, l, by linear_combination degree + (B : ℝ) * θ1⟩
  · exact (pads_of_eventually (𝓕 := 𝓕.scale k) y).mono fun _ => good p (by positivity)

end SteinbergRankThree.Hodge.Pads
