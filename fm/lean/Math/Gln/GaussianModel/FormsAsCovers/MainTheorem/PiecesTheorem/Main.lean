import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Pigeonhole

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Finset
open Ground.Cell (limit)

variable {B : Ground} {J N : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {C ε α : ℝ}

structure IsAverage (φ : (ℕ → B.ring → ℝ) → ℝ) : Prop where
  bounded : ∃ D, ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : B.Cell 𝒰), |φ c.slow| ≤ D
  convex {I : Type} [Countable I] (𝒰 : Ultrafilter I) : IsConvex (fun c : B.Cell 𝒰 => φ c.slow) 0
  steady {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) {δ : ℝ} : 0 < δ → ∃ W ∈ 𝓝 (1 : B.G), ∀ γ : I → B.G, (∀ᶠ i in 𝒰, γ i ∈ W) → φ c.slow ≤ φ (c.twist γ).slow + δ

def Ground.Tame.IsFull (A : B.Tame 𝒮) (K : ℝ) : Prop := ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π}, 𝒰.map π = 𝒮 →
  B.SplitsAt 𝒰 ∧ B.HasPieces 𝒰 ∧ ∃ A' : B.Tame 𝒰, A'.Contains A ∧ RamanujanBound.HardWith A'.L K

def Frame.Fails {V : Tuple A} (F : Frame V) (t : V.Test C) (ε α : ℝ) (W : Set B.G) {I : Type} {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = 𝒮) (c : B.Cell 𝒰) : Prop := ∃ β ≥ 0,
  (∀ Y, F.IsWild Y → F.growth Y ≤ 2 * (C * ε) → ∃ γ : J → B.G, (∀ j, γ j ∈ W) ∧ 0 ≤ F.growth Y + ε * (t.val ((c.along π h).twist γ) (F.j Y) + β)) ∧
  ∃ (c' : B.Cell 𝒰) (P : _), c.Embeds c' ∧ V.IsLift c' h P ∧ F.tilt (c'.along π h) (limit P) + ε * (t.t (c'.along π h) ⊥ P + β + 4 * α) < 0

theorem bind_const {I J : Type} (𝒰 : Ultrafilter I) (𝒮 : Ultrafilter J) : 𝒰.bind (fun j => 𝒮.map fun _ => j) = 𝒰 :=
  Ultrafilter.ext fun s => eventually_congr (f := (𝒰 : Filter I)) (.of_forall fun j => eventually_const (f := (𝒮 : Filter J)) (p := j ∈ s))

variable (𝒮) in
theorem exists_levels (M : ℕ) : ∃ (I : Type) (_ : Countable I) (𝒰 : Ultrafilter I) (π : ℕ → I → J), (∀ n, 𝒰.map (π n) = 𝒮) ∧
    ∀ n < M, ∃ pair : I → I → I, 𝒰.bind (fun j => 𝒰.map (pair j)) = 𝒰 ∧ (∀ j i, π n (pair j i) = π n j) ∧ ∀ k < n, ∀ j i, π k (pair j i) = π k i := by
  induction M with
  | zero => exact ⟨J, ‹_›, 𝒮, fun _ => id, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨I, _, 𝒰, π, h, k⟩ := ih
    refine ⟨I × J, inferInstance, 𝒰.bind fun i => 𝒮.map (i, ·), (·.casesOn Prod.snd (π · ∘ Prod.fst)), ?_, ?_⟩
    · rintro (_ | n) <;> ext s
      · exact eventually_const (f := (𝒰 : Filter I)) (p := s ∈ 𝒮)
      conv_rhs => rw [← h n]
      exact eventually_congr (f := (𝒰 : Filter I)) (.of_forall fun i => eventually_const (f := (𝒮 : Filter J)) (p := π n i ∈ s))
    rintro (_ | n) l
    · exact ⟨fun j _ => j, bind_const .., by simp, by simp⟩
    obtain ⟨pair, bind, new, old⟩ := k n (by omega)
    refine ⟨fun j i => (pair j.1 i.1, i.2), Ultrafilter.ext fun s => ?_, fun _ _ => new .., by rintro (_ | k) l j i; exacts [rfl, old k (by omega) ..]⟩
    conv_rhs => rw [← bind]
    exact eventually_congr (f := (𝒰 : Filter I)) (.of_forall fun j => eventually_const (f := (𝒮 : Filter J)) (p := ∀ᶠ i in 𝒰, ∀ᶠ u in 𝒮, (pair j i, u) ∈ s))

set_option maxHeartbeats 400000 in
theorem pieces (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (K : ℝ) (ι : Type) [Fintype ι] {η₀ : ℝ} (ap : 0 < α) (a1 : α ≤ 1) (one : 1 ≤ C) (pos : 0 < η₀) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {B : Ground} [TopologicalSpace.PseudoMetrizableSpace B.G] {J N : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {V : N → Tuple A}
      (F : ∀ n, Frame (V n)) {t : ∀ n, (V n).Test C} {φ}, A.IsFull K → AreDeterminedTests A t ι η₀ (α / 192) →
      (∀ n, IsClosed ((V n).group : Set B.G) ∧ Nonempty (Emb k₀ (F n).L) ∧ (F n).IsPure C (C * ε) ∧ (F n).HasOrbits) → IsAverage φ →
      (∀ (s : Finset N), ∀ W ∈ 𝓝 1, ∀ {I ν : Type} [Countable I] [Finite ν] {𝒰 : Ultrafilter I} {π} (h : 𝒰.map π = 𝒮) (c : ν → B.Cell 𝒰),
        (∀ a, ((c a).along π h).IsPower ∧ 0 < φ (c a).slow) → ∃ n, ∀ a, (F n).Fails (t n) ε α {g ∈ W | ∀ k ∈ s, g ∈ (V k).group} h (c a)) →
      ∀ c : B.Cell 𝒮, φ c.slow ≤ α := by
  classical
  obtain ⟨κ, kp, split⟩ := exists_threshold (show 0 < α / 4 by positivity)
  obtain ⟨a, a0, ea⟩ : ∃ a > 0, a = α / 48 := ⟨_, by positivity, rfl⟩
  have cp : 0 < C := by linarith
  obtain ⟨η, ep, small⟩ := exists_between (show 0 < min (α / (2 * C)) (min η₀ 1) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' (by positivity)] at small
  obtain ⟨R, pigeon⟩ := exists_weights K ι cp (show 0 < a / 4 by positivity) ⟨ep, small.2.2.le⟩
  obtain ⟨M, τ, tp, tree⟩ := exists_depth.{1} kp ⟨a0, by linarith⟩ R
  obtain ⟨δ, dp, dl⟩ := exists_between (show 0 < min (τ / 5) (α / (7 * (4 * C / τ))) by positivity)
  rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at dl
  obtain ⟨ζ, pigeon, zp, zl⟩ := (pigeon.and (Ioo_mem_nhdsGT (show 0 < min (1 / (3 * C)) (δ / ((M + 1) * (2 * C))) by positivity))).exists
  rw [lt_min_iff, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at zl
  obtain ⟨ε₀, e0, bad⟩ := exists_bad_cell k₀ ι one ep
  have scale : Tendsto (C * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (c := 0) cp tendsto_id
  filter_upwards [Ioc_mem_nhdsGT e0, scale.eventually (exists_step cp zp (show 0 < α / 4 by positivity) (2 ^ M)), Ioo_mem_nhdsGT (show 0 < α / (30 * C ^ 3) by positivity)]
    with ε mem steps ⟨_, tiny⟩ B _ J N _ 𝒮 A V F t φ full firm good mean fails c₀
  have robust := firm.mono small.2.1.le (α' := α) (by linarith); have obj592 := firm.mono small.2.1.le (α' := a / 4) (by linarith)
  rw [lt_div_iff₀ (by positivity)] at tiny
  choose closed hard pure orbits using good
  obtain ⟨I, _, 𝒰, π, h, levels⟩ := exists_levels 𝒮 M
  have s := (full 𝒮.map_id).1
  obtain ⟨s', pieces, A', big, hard'⟩ := full (h 0)
  obtain ⟨D, bounded⟩ := mean.bounded
  have power {J : Type} [Countable J] {𝒮 : Ultrafilter J} (c : B.Cell 𝒮) {pair : I → J → I} (e : 𝒰.bind (fun j => 𝒮.map (pair j)) = 𝒰) :
      ∃ c' : B.Cell 𝒰, c'.slow = c.slow ∧ ∀ m, ∃ f : UltraPower (Op (c.Λ m).L) 𝒰 →ₒ Op (c'.Λ m).L, ∀ a, c'.ρ m a = f (UltraPower.mk 𝒰 fun j => c.ρ m (B.pull (pair j) a)) := by
    have := c.exists_power 𝒰 pair
    rw [e] at this
    obtain ⟨c', k⟩ := this
    refine ⟨c', funext₂ fun m x => ?_, k⟩
    obtain ⟨f, k⟩ := k m
    rw [Ground.Cell.slow, k, OpHom.rank_map]; exact tendsto_nhds_unique (UltraPower.tendsto_rank 𝒰 _) (tendsto_const_nhds.congr fun _ => congrArg (‖c.ρ m ·‖) (Subtype.ext rfl))
  obtain ⟨c₁, e₁, -⟩ := power c₀ (pair := fun j _ => j) (bind_const ..)
  have := Nonempty.intro c₁
  refine e₁ ▸ le_of_not_gt fun large => ?_
  let W k := {f | ∃ n X Z, (V n).IsStep ζ X Z ∧ f = fun c : B.Cell 𝒰 => (t n).score X Z (c.along _ (h k))}
  have bound k : ∀ f ∈ W k, ∀ c, |f c| ≤ 1 := by
    rintro _ ⟨n, X, Z, ⟨l, p, x, z, -⟩, rfl⟩ c
    simp only [Tuple.Test.score]
    rw [abs_div, abs_of_pos (mul_pos two_pos p), div_le_one (by positivity)]
    linear_combination (t n).abs_step s cp.le (c.along _ (h k)) x.1.isSub z.1.isSub l x.2 z.2 + (rk Z - rk X) * zl.1
  suffices ∀ n < M, HasGaps W (φ ·.slow) κ a τ n (Peaks (φ ·.slow) a) by
    obtain ⟨f, θ, S, -, mem, card, all⟩ := tree bound (fun c => le_of_abs_le (bounded c)) this
    choose n X Z step e using fun k : S => mem k k.2
    choose c _ all using fun σ : S → ℤˣ => all fun l => if m : l ∈ S then σ ⟨l, m⟩ else 1
    obtain ⟨r, three, within⟩ := ((eventually_ge_atTop 3).and (eventually_all.2 fun σ => (c σ).eventually_within)).exists
    obtain ⟨w, pos, k⟩ := pigeon (n := n) (X := X) (Y := Z) (π := fun k : S => π k) (h ·) obj592 s s' big hard' (by simp [card]) step r three
    have key (σ : ℤˣ) : a * ∑ l, |w l| ≤ 3 * (a / 4) * ∑ l, |w l| - (σ : ℤ) * ∑ l, w l * θ l := by
      have p := all fun l => if 0 ≤ w l then σ else -σ; replace k := k _ (within fun l => if 0 ≤ w l then σ else -σ)
      generalize c _ = c at p k
      have : a * ∑ l, |w l| ≤ (σ : ℤ) * (∑ l, w l * f l c - ∑ l, w l * θ l) := by
        simp only [← sum_sub_distrib, mul_sum]; refine sum_le_sum fun l _ => ?_
        grw [p l l.2]; obtain q | q := le_or_gt 0 (w l)
        exacts [by simp [q, abs_of_nonneg q]; linarith, by simp [q.not_ge, abs_of_neg q]; linarith]
      simp only [e] at this
      obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast at this ⊢ <;> linarith [abs_le.1 k]
    have x := key 1; have y := key (-1)
    push_cast at x y; linarith [mul_pos a0 pos]
  intro n lt ν _ _ G few node
  obtain ⟨pair, bind, new, old⟩ := levels n lt
  have early : ∀ k ≤ n, ∀ f, IsNode W k f → ∃ e ≤ (k + 1) * (2 * C * ζ), IsEarly (fun n => (V n).group) pair ((fun c : B.Cell 𝒰 => φ c.slow) + f) e := by
    intro k l
    induction k with
    | zero =>
      rintro _ rfl
      rw [add_zero]
      exact ⟨_, le_rfl, (mean.convex 𝒰).mono (by positivity), ⟨D, bounded⟩, fun {c c'} e =>
        (congrArg φ (show c.slow = c'.slow from funext₂ fun m x => let ⟨f, e⟩ := e m; (rank_hom f _).symm.trans (congrArg _ (e _ fun _ => Subtype.ext rfl)))).trans_le (le_add_of_nonneg_right (by positivity)), ∅, ∅, 1, one_pos, by simp,
        fun c => (mean.steady c (by positivity)).imp fun _ => .imp_right fun k γ m _ => k γ m⟩
    | succ k ih =>
      rintro _ ⟨f, w, _, ⟨j, X, Z, ⟨-, p, x, z, top⟩, rfl⟩, node, w1, rfl⟩
      obtain ⟨e, le, early⟩ := ih (by omega) f node
      obtain ⟨σ, sign⟩ : ∃ σ : ℤˣ, |w| * (σ : ℤ) = w := (abs_choice w).elim (fun e => ⟨1, by simp [e]⟩) fun e => ⟨-1, by simp [e]⟩
      have r : 0 ≤ |w| / (2 * (rk Z - rk X)) := by positivity
      have := (early.add r (z.1.isEarly (t j) s s' cp big (h k) (old k l) (sup_le z.2 top) (by positivity) σ)).add r (x.1.isEarly (t j) s s' cp big (h k) (old k l) (sup_le x.2 top) (by positivity) (-σ))
      refine ⟨e + |w| * (2 * C * ζ), by grw [w1, le]; simp [add_mul], ?_⟩
      convert this using 1
      · ext c; nth_rw 1 [← sign]; simp [Tuple.Test.score]; ring
      field_simp; ring
  choose e le early using fun a => early n le_rfl _ (node a).1
  replace le x : e x ≤ δ := by grw [le, lt.le]; linarith [zl.2]
  have peak x : ∃ c : B.Cell 𝒰, Peaks ((φ ·.slow) + G x) (3 * δ) c ∧ (c.along _ (h n)).IsPower := by
    obtain ⟨D, b⟩ := (early x).bounded
    obtain ⟨c, p⟩ := exists_peaks (le_of_abs_le <| b ·) dp
    obtain ⟨c', slow, k⟩ := power c bind
    have := (early x).same (c := c) (c' := c') fun m => let ⟨f, k⟩ := k m
      ⟨f.toRingHom.comp ((UltraPower.mk 𝒰).comp (Pi.constRingHom ..)), fun a e => by simp only [k, e]; rfl⟩
    exact ⟨c', fun q => by linarith [p q, le x], I, ‹_›, 𝒰, _, c, h n, fun m => (k m).imp fun f k a =>
      (k (B.pull (π n) a)).trans (congrArg (f <| UltraPower.mk 𝒰 ·) (funext fun j => congrArg _ (by ext; simp [new])))⟩
  choose c peak pow using peak
  choose S U near twist using fun x => (early x).exists_twist closed bind (h n) new (c x)
  obtain ⟨j, fails⟩ := fails (univ.biUnion S) _ (iInter_mem.2 near) (h n) c fun x => ⟨pow x, by linarith [(node x).2 _ ((peak x).mono (by linarith [dl.1])) c₁]⟩
  have gap x : ∃ (Y : _) (p q : B.Cell 𝒰), Peaks ((φ ·.slow) + G x) τ p ∧ Peaks ((φ ·.slow) + G x) τ q ∧ (F j).IsWild Y ∧ (F j).growth Y ≤ 2 * (C * ε) ∧
      4 * (α / 4) ≤ (t j).val (p.along _ (h n)) ((F j).j Y) - (t j).val (q.along _ (h n)) ((F j).j Y) := by
    obtain ⟨β, b0, high, c', P, same, lift, low⟩ := fails x
    obtain ⟨D, b⟩ := (early x).bounded
    have := mem.1
    obtain ⟨Y, q, y, tight, top, low⟩ := bad ε mem (τ := 5 * δ) (w := 4 * C / τ) (κ := β + 3 * α) robust (hard j).some (pure j) s pieces ((early x).1.mono (le x)) b
      (fun q => by linarith [peak x q, (early x).1.le same, le x]) (by positivity) (by positivity) lift (by linear_combination low + ε * dl.2)
    obtain ⟨γ, m, high⟩ := high Y y tight
    obtain ⟨p, u, v⟩ := twist x γ fun i => ⟨Set.mem_iInter.1 (m i).1 x, fun k l => (m i).2 k (mem_biUnion.2 ⟨x, mem_univ _, l⟩)⟩
    refine ⟨Y, p, q, fun q => by linarith [peak x q, le x, dl.1], top.mono (le_of_eq (by field_simp)), y, tight, le_of_mul_le_mul_left ?_ this⟩
    linear_combination high + low + ε * (((t j).isConvex s cp.le y.isSub).1.le v + 5 * C * y.err_le (pure j) cp.le (by positivity) tight + small.1 / 2 + tiny / 2)
  choose Y p q top top' gap using gap
  obtain ⟨X, Z, step, sum⟩ := steps (t j) Y _ _ s (pure j) (orbits j) (few.trans (Nat.pow_le_pow_right two_pos lt.le)) gap
  have mem : _ ∈ W n := ⟨j, X, Z, step, rfl⟩
  obtain ⟨θ, S, many, apart⟩ := split _ _ (fun x => ⟨bound n _ mem (p x), bound n _ mem (q x)⟩) sum
  refine ⟨_, mem, θ, S, many, fun x m σ => ?_⟩
  obtain rfl | rfl := Int.units_eq_one_or σ
  · obtain l | l := le_max_iff.1 (apart x m).2
    exacts [⟨_, top x, by push_cast; linarith⟩, ⟨_, top' x, by push_cast; linarith⟩]
  obtain l | l := min_le_iff.1 (apart x m).1
  exacts [⟨_, top x, by push_cast; linarith⟩, ⟨_, top' x, by push_cast; linarith⟩]

end FormsAsCovers.Summit.Prime
