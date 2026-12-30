import Gln.GaussianModel.RankTwo.MainComponent.Basic.Lattice
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Cancellation
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication
import Gln.GaussianModel.RankTwo.MainComponent.Basic.SeparatingLattice
import Gln.GaussianModel.RankTwo.MainComponent.Local.RowBoundLattices
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P}

namespace Spectator
variable {G : Grids K w} {X X' M : Samp K P} {N E : K.Sub Unit} {A : P → K.Sub Unit} {Y Y' : K.Mod Unit} {S R : Set Site} {a b c η : ℝ}

def times (X : Samp K P) (E : K.Sub Unit) : Samp K P := X * sampledSystem₂ E fun _ => ⊥

theorem rank_times : (times X E).rank = fun z => rk E * X.rank z := by ext; simp [times, mul_comm]

theorem exists_times (X : Samp K P) (E : K.Sub Unit) : ∃ (S : Set Site) (F : _), S.Countable ∧ On S X.source ∧ (∀ z, On S (X.kernel z)) ∧ On Sᶜ F ∧ rk F = rk E ∧
    times X E = sampledSystem₂ (X.source ⊓ F) X.kernel := by
  obtain ⟨S, s, n, a⟩ := exists_common_sites X.source X.kernel
  obtain ⟨g, -, o⟩ := exists_perm_off (X := (⊤ : K.Sub Unit)) s (Class.top _) E
  refine ⟨S, _, s, n, a, o, by simp, ?_⟩
  rw [times, ← sampled_perm g E]
  simpa using sampledSystem_mul (A' := fun _ => ⊥) n a o fun _ => Class.bot _

variable (X X' Y Y' c) in
structure Like : Prop where
  point (k z) : len Y' (twist k (lat X'.source) ⊔ sub (X'.kernel z)) = c * len Y (twist k (lat X.source) ⊔ sub (X.kernel z))
  grid {w : Weight P} (G : Grids K w) (k) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len Y' (twist k (lat X'.source) ⊔ C.van X'.kernel ω s t Θ) = c * len Y (twist k (lat X.source) ⊔ C.van X.kernel ω s t Θ)

theorem len_target {Z Z' : K.Mod Unit} (l : Y' ≤ sub E) (n : Indep E N) (z : Apart (sub E) Z) (h : sub E ⊓ Z' = sub E ⊓ Z) (k) :
    len Y' (twist k (lat (N ⊓ E)) ⊔ Z') = len Y' (twist k (lat N) ⊔ Z) := by
  rw [← len_inf_of_le l, sup_inf_assoc_of_le _ (by simp), inf_comm Z', h, ← len_inf_of_le l (Z := _ ⊔ Z), inf_comm _ (sub E), sub_inf_sup_of_apart, ← lat_inf_sub,
    Hom.map_inf, twist_sub, inf_comm]

theorem like (n : On S X.source) (a : ∀ z, On S (X.kernel z)) (e : On Sᶜ E) {g} (hs : X'.source = perm g (X.source ⊓ E))
    (hk : X'.kernel = fun z => perm g (X.source ⊓ E ⊓ X.kernel z)) (l : Y' ≤ lat (X.source ⊓ E)) (r : R.Countable) (d : Disjoint S R) (h : Cancels E Rᶜ Y' Y) :
    Like X X' Y (move g Y') (rk E) := by
  have l₁ : Y' ≤ sub E := l.trans (by simp)
  have l₂ : Y' ≤ lat X.source := l.trans (by simp)
  simp only [inf_right_comm _ E, inf_of_le_right (X.kernel_le _)] at hk
  refine ⟨fun k z => ?_, fun G k => ?_⟩ <;> rw [hs, hk, ← move_lat, ← move_twist]
  · have := a z
    rw [← move_sub, ← Hom.map_sup, len_move, len_target (Z := sub (X.kernel z)) l₁ (by sites) (by sites) (by simp [inf_comm]), h.len_eq (by sites) (by within)]
  obtain ⟨U, u, _⟩ := exists_lies (sub E)
  filter_upwards [G.len_move g (X.kernel · ⊓ E) Y' (twist k (lat (X.source ⊓ E))), G.off (r.union u)] with C m o ω s t Θ
  have := C.lies_van_of_on a ω s t Θ
  rw [m, len_target (Z := C.van X.kernel ω s t Θ) l₁ (by sites) (by sites), h.len_eq (by sites) (by within)]
  refine le_antisymm ?_ ?_ <;> refine le_inf inf_le_left (C.le_van_iff.2 fun r i c j => ?_) <;> grw [C.van_le i j]
  · grw [inf_le_right, inf_le_left]
  have := (C.cone ω).on_ker r c; have := a (C.pt ω r c)
  rw [sub_inf_sup_of_apart, Hom.map_sup, sub_inf_sup_of_apart, Hom.map_sup]; gcongr <;> simp

theorem like_lat (p : 0 < rk E) : Like X (times X E) (lat X.source) (lat (times X E).source) (rk E) := by
  obtain ⟨S, F, -, n, a, o, r, e⟩ := exists_times X E
  obtain ⟨g, hs, hk⟩ := e ▸ Samp.exists_perm (X.source ⊓ F) X.kernel
  obtain ⟨R, d, c, f⟩ := Lies.exists_countable (lies_sub.2 o)
  rw [hs, ← move_lat, ← r]
  exact like n a o hs hk le_rfl c (by sites) (lat_inf_sub _ F ▸ .inf (by simpa using f) (by sites) (r ▸ p))

theorem exists_like (p : 0 < rk E) (l : Y' ≤ lat (times X E).source) : ∃ Y ≤ lat X.source, Like X (times X E) Y Y' (rk E) := by
  obtain ⟨S, F, s, n, a, o, r, e⟩ := exists_times X E
  obtain ⟨g, hs, hk⟩ := e ▸ Samp.exists_perm (X.source ⊓ F) X.kernel
  obtain ⟨Y', rfl⟩ : ∃ Y, move g Y = Y' := ⟨_, move_move_inv ..⟩
  rw [hs, ← move_lat, move_le_move_iff] at l
  obtain ⟨Y, R, c, d, h⟩ := exists_cancels_off (r ▸ p) s o (l.trans (by simp))
  exact ⟨Y, h.le (by sites) (l.trans (by simp)), r ▸ like n a o hs hk l c d h⟩

theorem len_van (G : Grids K w) (X : Samp K P) (p : 0 < rk E) (Θ) : ∀ᶠ C in G.filter, ∀ ω s t,
    len (lat (times X E).source) (C.van (times X E).kernel ω s t Θ) = rk E * len (lat X.source) (C.van X.kernel ω s t Θ) :=
  ((like_lat (X := X) p).grid G Θ).mono fun C h ω s t => by simpa only [twist_lat, sup_of_le_right (inf_le_of_right_le C.ball_le_van)] using h ω s t Θ

theorem rowBound_of_le (h : G.RowBound X b) (p : 0 < c) (r : w X'.rank = c * w X.rank)
    (l : ∀ Θ, ∀ᶠ C in G.filter, ∀ ω s t, len (lat X'.source) (C.van X'.kernel ω s t Θ) ≤ c * len (lat X.source) (C.van X.kernel ω s t Θ)) : G.RowBound X' b := by
  intro Θ o η q
  filter_upwards [h Θ o (η / c) (by positivity), l Θ] with C h l x
  have B (X : Samp K P) := (WithinEach.of_ball (fun _ => lat_le_ball X.source) fun ω => C.ball_le_van (A := X.kernel) (ω := ω) (s := {x}) (t := .univ) (Θ := Θ)).bdd
  have := C.pos; have := C.γ.pos
  grw [G.mean.mono (f := C.rowLen X'.kernel _ Θ x) (g := fun ω => c * C.rowLen X.kernel (lat X.source) Θ x ω)
    (fun ω => by simp only [Grid.rowLen, Grid.len]; grw [l, mul_left_comm]) ((Bdd.const _).mul (B X')) ((Bdd.const _).mul ((Bdd.const _).mul (B X))),
    G.mean.const_mul, h, r]
  apply le_of_eq; field_simp

theorem eventually_len_sampledSystem_eq (G : Grids K w) [HasLim A] (l : ∀ z, A z ≤ N) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len (lat (sampledSystem₂ N A).source) (C.van (sampledSystem₂ N A).kernel ω s t Θ) = len (lat N) (C.van A ω s t Θ) := by
  obtain ⟨g, hs, hk⟩ := Samp.exists_perm N A
  simpa [hs, hk, l] using G.len_move g A (lat N) ⊥

theorem rowBound_iso (h : ∀ M, X.Iso M → G.RowBound M b) (p : 0 < rk E) (i : (times X E).Iso M) : G.RowBound M b := by
  obtain ⟨S, F, s, n, a, o, r, e⟩ := exists_times X E
  obtain ⟨N', R, j, rfl⟩ := Samp.iso_iff.1 (e ▸ i)
  obtain ⟨R', k, l⟩ := G.exists_iso_of_spectator j (r ▸ p) s n a o
  have i' := Samp.iso_sampled_relImage k X.kernel
  rw [X.sampled_source_kernel] at i'
  refine rowBound_of_le (h _ i') p (by rw [← i.rank_eq, ← i'.rank_eq, rank_times, w.const_mul]) fun Θ => ?_
  filter_upwards [l, eventually_len_sampledSystem_eq G fun z => j.relImage_le (X := X.kernel z), eventually_len_sampledSystem_eq G fun z => k.relImage_le (X := X.kernel z)] with C l x y ω s t
  grw [x, y, l, r]

theorem hullAt_times {θ Λ : ℝ} (l : 0 ≤ Λ) : (times X E).hullAt w θ Λ = rk E * X.hullAt w θ Λ := by
  obtain ⟨S, F, s, n, a, o, r, e⟩ := exists_times X E
  rw [e, Samp.hullAt_sampled, inf_comm, ← lat_mul_lat, mul_eq_smul, w.hullAt_smul a .., span_lat, r, Samp.hullAt]

end Spectator

namespace Surface
open Spectator
variable {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {X : I → Samp K P} {N : Fam K P I} {E : I → K.Sub Unit} {S : I → Set Site} {κ : I → ℝ} {a b : ℝ}

theorem Rect.rect_times (h : 𝓢.Rect 𝒰 X a b) (p : ∀ i, 0 < rk (E i)) : 𝓢.Rect 𝒰 (fun i => times (X i) (E i)) a b where
  toEven := h.toEven.mul (even_spectator p)
  fst_nonneg := h.fst_nonneg
  snd_nonneg := h.snd_nonneg
  rows ε e := (h.rows ε e).mono fun i h _ => rowBound_iso h (p i)
  columns ε e := (h.columns ε e).mono fun i h => rowBound_of_le h (p i) (by simp [Spectator.rank_times]) fun Θ => (len_van _ _ (p i) Θ).mono fun _ h ω s t => (h ω s t).le
  fills ε e := (h.fills ε e).mono fun i h => by
    filter_upwards [h, len_van 𝓢.grids (X i) (p i) 1] with C h l s t x y
    simp only [l, Spectator.rank_times, Weight.const_mul]; have := p i; linear_combination rk (E i) * h s t x y
  sees := h.sees.mono fun i h k x Θ y η q Y' l => by
    obtain ⟨Y, l, e⟩ := exists_like (p i) l
    have p := p i
    filter_upwards [h k x Θ y (η / rk (E i)) (by positivity) Y l, e.grid 𝓢.grids k] with C h g r
    simp only [Grid.len, g, e.point, mul_left_comm _ (rk (E i)), ← mul_sub, abs_mul, abs_of_pos p, Spectator.rank_times, Weight.const_mul] at h ⊢
    grw [h]; apply le_of_eq; field_simp
  old i := have := h.old i; inferInstanceAs ((X i * _).HasMeanExchangeableKernel _)
  points_condition i := have := h.points_condition i; inferInstanceAs ((X i * _).HasMeanExchangeableKernel _)
  steady i k o Y' l := by
    obtain ⟨Y, l, e⟩ := exists_like (p i) l
    obtain ⟨c, t⟩ := h.steady i k o Y l
    exact ⟨_, by simpa only [e.point] using t.const_mul (rk (E i))⟩

theorem Flat.flat_times₂ (h : 𝓢.Flat 𝒰 X κ a b) (p : ∀ i, 0 < rk (E i)) : 𝓢.Flat 𝒰 (fun i => times (X i) (E i)) κ a b := by
  have := h.fst_pos; have := h.snd_pos
  refine ⟨h.toRect.rect_times p, ‹_›, ‹_›, h.unit_pos, fun θ t ε e => (h.le_hull θ t ε e).mono fun i k => ?_, fun θ t Λ l ε e => (h.hull_le θ t Λ l ε e).mono fun i k => ?_⟩
  all_goals
    have := h.unit_pos i; have := p i
    rw [hullAt_times (by positivity), Spectator.rank_times, Weight.const_mul]; linear_combination rk (E i) * k

theorem IsFrame.isFrame_times (h : 𝓢.IsFrame 𝒰 X κ a b) (p : ∀ i, 0 < rk (E i)) : 𝓢.IsFrame 𝒰 (fun i => times (X i) (E i)) κ a b := by
  obtain ⟨q, s, h⟩ := h
  refine ⟨fun X' a b => ∃ X, q X a b ∧ (fun i => times (X i) (E i)) = X', ⟨?_, ?_, ?_, fun {m ε} o e => (s.exists_separator o e).imp fun C H => ?_⟩, X, h, rfl⟩
  · rintro _ a b ⟨X, h, rfl⟩; exact (s.flat h).flat_times₂ p
  · rintro _ a b A ⟨X, h, rfl⟩ o; exact (s.block h o).imp fun V h => ⟨h.1, _, h.2, funext fun _ => mul_right_comm ..⟩
  · rintro _ a b A ⟨X, h, rfl⟩ o; exact (s.mirror h o).imp fun V h => ⟨h.1, _, h.2, funext fun _ => mul_right_comm ..⟩
  rintro _ a b ⟨X, h, rfl⟩ x y
  filter_upwards [H h x y] with i H N' A' _ e
  dsimp only; intro Y' l
  obtain ⟨S, N, A, F, _, c, n, o, f, r, x, rfl, k⟩ : ∃ (S : Set Site) (N A F : _) (_ : HasLim A), S.Countable ∧ On S N ∧ (∀ z, On S (A z)) ∧ On Sᶜ F ∧ rk F = rk (E i) ∧
      sampledSystem₂ N A = X i ∧ N ⊓ F = N' ∧ ∀ z, N' ⊓ A z = N' ⊓ A' z := by
    obtain ⟨S, F, s, n, a, o, r, e'⟩ := exists_times (X i) (E i)
    obtain ⟨g, rfl, k⟩ := sample_eq_iff.1 (e.trans e').symm
    exact ⟨_, _, _, perm g F, inferInstance, s.image g, On.image n g, fun z => On.image (a z) g, g.image_compl S ▸ On.image o g, by simpa, by simp, by simp, by simpa using k⟩
  obtain ⟨J, j, w, s, u, v⟩ := H N A x
  have p := r ▸ p i; specialize s S n o
  have σ {Y' Y} (l : Y' ≤ lat (N ⊓ F)) (c : Cancels F S Y' Y) : 𝓢.w.lenShare (vanish (lat (N ⊓ F)) A' fun z => m (𝓢.plane z)) Y' =
      rk F * 𝓢.w.lenShare (vanish (lat N) A fun z => m (𝓢.plane z)) Y := by
    have : Y' ≤ lat N := l.trans (by simp)
    have e := 𝓢.w.lenShare_vanish_inf (l.trans (lat_le_sub _)) (lat_le_sub _)
    rw [← e, ← funext k, e]
    refine (Weight.congr _ fun z => ?_).trans (Weight.const_mul ..)
    have := o z
    rw [vanish, Spectator.len_target (l.trans (by simp)) (by sites) (by sites) rfl, c.len_eq (by sites) (by within), vanish]
  have l₁ : Y' ≤ lat N := l.trans (by simp)
  obtain ⟨Y, c, -⟩ := exists_cancels p c f (l.trans (by simp))
  simp only [Spectator.rank_times, Weight.const_mul, ← r]
  refine ⟨Y' ⊓ J, inf_le_left, by within, ?_, ?_⟩
  · have i : J ⊓ sub F ≤ lat (N ⊓ F) := lat_inf_sub N F ▸ inf_le_inf_right _ j
    grw [𝓢.w.lenShare_le_lenShare _ (show Y' ⊓ J ≤ J ⊓ sub F from le_inf inf_le_right (inf_le_of_left_le (l.trans (by simp)))), σ i (.inf f s p), u, mul_left_comm]
  · grw [len_inf, c.len_eq s (by within), σ l c, v Y (c.le (by sites) l₁)]; linarith

variable (r : ∀ i, 0 < rk (E i)) (o : N.IsSupportedOn S) (v : ∀ i, On (S i)ᶜ (E i))
include o v

theorem sampledSystem_times : (N.times E).familySample = fun i => times (N.familySample i) (E i) := Fam.times_eq_mul (N := N) ▸ o.familySample_mul (Fam.on_constantFactorSystem v)

include r

protected theorem Rect.times (h : 𝓢.Rect 𝒰 N.familySample a b) : 𝓢.Rect 𝒰 (N.times E).familySample a b := sampledSystem_times o v ▸ h.rect_times r
protected theorem Flat.times (h : 𝓢.Flat 𝒰 N.familySample κ a b) : 𝓢.Flat 𝒰 (N.times E).familySample κ a b := sampledSystem_times o v ▸ h.flat_times₂ r
protected theorem IsFrame.times (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) : 𝓢.IsFrame 𝒰 (N.times E).familySample κ a b := sampledSystem_times o v ▸ h.isFrame_times r

end Surface
end RankTwoForms.Component
