import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.BranchPolynomials

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

variable {Λ : DepthSpace} {G : Ground Λ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ξ : Grading G.Sub μ} {Ω Ω' : Set X}
  {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A F : ℝ → G.Sub} {S : ℕ → ℝ → ℝ → G.Sub} {b : ℝ → X → G.Sub} {α : Type} {ε : ℝ}

variable (P 𝓠 A F S ξ b) in
structure IsBranchedFrame : Prop extends Exchangeable P 𝓠 A F S where
  degGE : ∀ {Ω}, MeasurableSet Ω → (ξ Ω).DegGE 0
  branching : ∀ u, IsBranching ξ (F u) (b u)

def assign (b : ℝ → X → G.Sub) (slot : α → ℕ) (pt : α → Option X) (c : α → ℝ) (R : ℕ → ℝ → G.Sub) (a : α) : G.Sub :=
  (pt a).elim (R (slot a) (c a)) (b (c a))

variable (F S b) in
def Exchanges (slot : α → ℕ) (pt : α → Option X) (Φ : Word (α × ℕ)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ m, ∀ c R, (∀ s, IsFrameOrHighLevelSample F S m (R s)) →
    |val (ev slot (assign b slot pt c R) Φ) - val (ev slot (assign b slot pt c fun _ => F) Φ)| ≤ ε

namespace IsBranchedFrame

variable (h : IsBranchedFrame (P := P) (𝓠 := 𝓠) (A := A) (F := F) (S := S) (ξ := ξ) (b := b))
include h

theorem algebraic [IsThick 𝓠] (x : X) (s e : ℕ) : Algebraic P ⊤ 𝓠 fun u => (place G s e).sub (b u x) := by
  refine .of_approx fun ε pos => ?_
  obtain ⟨r, r0, hr⟩ := exists_pos_mul_lt (half_pos pos) (2 / ε + 1)
  have m0 := real_closedBall_pos μ x r0
  have hB : MeasurableSet (Metric.closedBall x r) := measurableSet_closedBall
  have near (u) := (h.branching u).dist_le hB subset_rfl
  generalize Metric.closedBall x r = B at *
  have m1 : μ.real B ≤ 1 := measureReal_le_one
  have key (N : ℕ) : ∃ (Y : ℝ → G.Sub) (Z : G.Sub), Algebraic P ⊤ 𝓠 Y ∧ G.IsSupportedOnFactors (Sum.inl '' Iio N : Set (ℕ ⊕ ℕ)) Z ∧
      1 - val Z = (1 - μ.real B) ^ N ∧ ∀ u, dist ((place G s e).sub (b u x) ⊓ Z) (Y u) ≤ N * (r * μ.real B) := by
    induction N with
    | zero => exact ⟨fun _ => ⊥, ⊥, .bot, by simp [CompleteMetricLattice.val_bot]⟩
    | succ N ih =>
      obtain ⟨Y, Z, hY, on, v, d⟩ := ih
      refine ⟨_, Z ⊔ (atSample G N).sub (ξ B), hY.sup (((Algebraic.const (h.degGE hB)).left.inf h.frame).map (place G N e)),
        (on.mono (image_mono (Iio_subset_Iio N.le_succ))).sup (on_atSample (by simp)), ?_, fun u => ?_⟩
      · rw [on.val_sup (on_atSample (by simp)), Embedding.val_sub, ξ.val_eq hB, pow_succ, ← v]; ring
      · have right := (h.branching u).isRight x
        rw [((right.on (mem_singleton _)).distributes (on.mono (by simp)) (on_atSample (by simp))).inf_sup, Nat.cast_succ, add_one_mul]
        refine (dist_sup_sup_le_add ..).trans (add_le_add (d u) ?_)
        rw [right s N, ← place_left_eq (e := e), ← map_inf, Embedding.dist_sub, inf_comm]; exact near u
  obtain ⟨Y, Z, hY, -, v, d⟩ := key ⌈2 / ε / μ.real B⌉₊
  have lo := (div_le_iff₀ m0).1 (Nat.le_ceil (2 / ε / μ.real B))
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (a := 2 / ε / μ.real B) (by positivity)).le m0.le
  rw [add_one_mul, div_mul_cancel₀ _ m0.ne'] at hi
  have small := one_sub_pow_le (l := ⌈2 / ε / μ.real B⌉₊) m0.le m1 (half_pos pos) (by linarith [(div_le_iff₀ pos).1 lo])
  refine ⟨Y, hY, .of_forall fun u => (dist_triangle_left _ _ ((place G s e).sub (b u x) ⊓ Z)).trans ?_⟩
  have := relVal_mono (le_top (a := (place G s e).sub (b u x))) (le_refl Z)
  rw [relVal_top_left, relVal_eq_dist] at this
  nlinarith [d u]

theorem exists_given [IsThick 𝓠] : ∃ x, ∀ u, b u x = G.tensor.right (A u) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have B := h.branching 0
  have cb := B.isometry.continuous
  have cont : Continuous fun x => val (G.tensor.right (A 0) ⊓ b 0 x) := by fun_prop
  obtain ⟨x, -, max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  have le := le_of_integral_pow_le (μ.prod μ) (f := fun z => val (b 0 z.1 ⊓ b 0 z.2)) (by fun_prop)
    (fun _ => CompleteMetricLattice.val_nonneg _) (CompleteMetricLattice.val_nonneg (G.tensor.right (A 0) ⊓ b 0 x)) (fun k => by
      obtain ⟨-, Φ, hΦ⟩ := (isAndOr_val Bool.toNat (W := fun (_ : Unit) (y : {T : G.Sub // IsRight T} × {T : G.Sub // IsRight T}) a =>
        cond a y.2.1 y.1.1) (by rintro u x (_ | _); exacts [x.1.2, x.2.2])).pow 
        (f := fun y : {T : G.Sub // IsRight T} × {T : G.Sub // IsRight T} => val (y.1.1 ⊓ y.2.1))
        ⟨by fun_prop, _, fun _ y => val_ev₂_inf y.2.2⟩ k
      have one {T : G.Sub} (hT : IsRight T) : val (ev₂ T (F 0) Φ) = ∫ y, val (T ⊓ b 0 y) ^ k ∂μ :=
        (B.isIntegral_right T Φ).val_eq.trans (integral_congr_ae (.of_forall fun y => hΦ () (⟨T, hT⟩, ⟨_, B.isRight y⟩)))
      have eq : val (ev₂ (F 0) (F 0) Φ) = val (ev₂ (G.tensor.right (A 0)) (F 0) Φ) := by
        convert h.val_eq (Φ.bind fun i => .var (i.1.toNat, i.2, ())) (fun _ => 0) (V := fun _ => F) (o := 0) (fun _ => .inl rfl) rfl
          using 2 <;> rw [Word.eval_bind] <;> refine Φ.eval_congr ?_ <;> rintro ⟨_ | _, e⟩ - <;> rfl
      rw [(B.isIntegral_left _ Φ).val_eq, one (isRight_right _)] at eq
      simp only [one (B.isRight _)] at eq
      rw [integral_prod _ (integrable_of_continuous (by fun_prop)), eq]
      simpa using setIntegral_le (μ := μ) (cont.fun_pow k) .univ fun y hy =>
        pow_le_pow_left₀ (CompleteMetricLattice.val_nonneg _) (max hy) k) (x, x)
  refine ⟨x, fun u => dist_le_zero.1 ?_⟩
  have c := ((h.given.right.map (place G 0 0)).inf (h.algebraic x 0 0)).val_eq u 0
  simp only [← map_inf, Embedding.val_sub, inf_idem, B.val_eq] at c le
  have : val (G.tensor.right (A u)) = val (F u) := by simp [h.val_frame]
  rw [dist_comm, dist_eq_val_add_sub, (h.branching u).val_eq, this, h.frame.val_eq u 0]; linarith

theorem exchanges_of_finset (Y : Finset X) : ∀ {α : Type} (slot : α → ℕ) (pt : α → Option X), (∀ a x, pt a = some x → x ∈ Y) →
    ∀ Φ, Exchanges F S b slot pt Φ := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    intro α slot pt mem Φ ε pos
    obtain rfl : pt = fun _ => none := funext fun a => Option.eq_none_iff_forall_ne_some.2 fun x e => by simpa using mem a x e
    refine (h.exists_abs_val_eval_sub_le (Φ.bind fun i => .var (slot i.1, i.2, i.1)) pos).imp fun m k c R late => ?_
    have := k c R late
    rwa [Word.eval_bind, Word.eval_bind] at this
  | insert x₀ Y _ ih =>
    intro α slot pt mem Φ ε pos
    let f (j : ℕ) : ℕ ↪ ℕ := ⟨fun n => 2 * n + j + 1, fun _ _ e => by simpa using e⟩
    have hf (j n) : f j n = 2 * n + j + 1 := rfl
    let slot' (a : Bool × α) := if pt a.2 = some x₀ then 0 else f a.1.toNat (slot a.2)
    let pt' (a : Bool × α) := if pt a.2 = some x₀ then none else pt a.2
    let Ψ := (reindex (false, ·) IndexRelabelling.even Φ).inf (reindex (true, ·) IndexRelabelling.odd Φ)
    obtain ⟨δ, δ0, small⟩ := exists_abs_le_of_integral_sq_le μ x₀ (2 * Φ.letters.length) pos
    obtain ⟨m, hm⟩ := ih slot' pt' (fun a x e => by have := mem a.2 x; grind) Ψ (δ / 4) (by positivity)
    refine ⟨m, fun c R late => ?_⟩
    let w (R x a) := if pt a = some x₀ then b (c a) x else assign b slot pt c R a
    let φ (R x) := val (ev slot (w R x) Φ)
    have lip (R x y) : |φ R x - φ R y| ≤ Φ.letters.length * dist x y := (abs_val_sub_val_le ..).trans (Φ.dist_eval_le fun a _ => by
      simp only [w, Embedding.dist_sub]; split_ifs <;> simp [(h.branching _).isometry.dist_eq])
    have cont (R) : Continuous (φ R) := (LipschitzWith.of_dist_le' (lip R)).continuous
    have key {R R' : ℕ → ℝ → G.Sub} (l : ∀ s, IsFrameOrHighLevelSample F S m (R s)) (l' : ∀ s, IsFrameOrHighLevelSample F S m (R' s)) :
        |∫ x, φ R x * φ R' x ∂μ - val (ev slot' (assign b slot' pt' (c ·.2) fun _ => F) Ψ)| ≤ δ / 4 := by
      let Q (s : ℕ) := if s = 0 then F else if s % 2 = 1 then R (s / 2) else R' (s / 2 - 1)
      have hQ (j : Bool) (n) : Q (f j.toNat n) = cond j R' R n := by
        cases j <;> simp only [Q, hf, Bool.toNat, cond] <;> split_ifs <;> first | omega | contradiction | (congr 1; omega)
      have := hm (c ·.2) Q fun s => by simp only [Q]; split_ifs; exacts [.inl rfl, l _, l' _]
      rw [(isIntegral_ev (ξ := ξ) Ψ 0 (W := assign b slot' pt' (c ·.2) Q) (w := fun x a => w (cond a.1 R' R) x a.2) fun a => by
        by_cases e : pt a.2 = some x₀
        · exact .inl (by simpa [slot', pt', assign, w, e, Q] using h.branching _)
        · exact .inr ⟨.inl (by simp [slot', e, hf]), by simp [slot', pt', assign, w, e, hQ]⟩).val_eq] at this
      convert this using 4
      ext x
      have side (j : Bool) (g) : ev slot' (fun a => w (cond a.1 R' R) x a.2) (reindex (j, ·) g Φ) =
          (move G (f j.toNat) g).sub (ev slot (w (cond j R' R) x) Φ) := ev_reindex Φ _ (fun _ => rfl) fun a => by
        by_cases e : pt a = some x₀ <;> simp [slot', w, e, (h.branching _).isRight]
      rw [ev_inf, side, side, val_move_inf (by intro _ _; simp [hf]; omega) (on_ev _) (on_ev _)]; rfl
    have at₀ (R) : w R x₀ = assign b slot pt c R := funext fun a => by by_cases e : pt a = some x₀ <;> simp [w, assign, e]
    rw [← at₀, ← at₀]
    refine small (fun x => φ R x - φ (fun _ => F) x) ((cont _).sub (cont _)) (fun y => ?_) ?_
    · rw [sub_sub_sub_comm]; exact (abs_sub ..).trans (by linarith [lip R y x₀, lip (fun _ => F) y x₀])
    · have lF (s : ℕ) : IsFrameOrHighLevelSample F S m F := .inl rfl
      have int (R R') : Integrable (fun x => φ R x * φ R' x) μ := integrable_of_continuous ((cont _).mul (cont _))
      simp only [show ∀ p q : ℝ, (p - q) ^ 2 = p * p - p * q - (p * q - q * q) from fun _ _ => by ring]
      rw [integral_sub (by exact (int ..).sub (int ..)) (by exact (int ..).sub (int ..)), integral_sub (int ..) (int ..),
        integral_sub (int ..) (int ..)]
      linarith [(abs_le.1 (key late late)).2, (abs_le.1 (key late lF)).1, (abs_le.1 (key lF lF)).2]

theorem exchanges (slot : α → ℕ) (pt : α → Option X) (Φ) : Exchanges F S b slot pt Φ := by
  classical
  let pt' (a) := if ∃ e, (a, e) ∈ Φ.letters then pt a else none
  have eq (c R) : ev slot (assign b slot pt' c R) Φ = ev slot (assign b slot pt c R) Φ :=
    Φ.eval_congr fun a ha => by rw [assign, show pt' a.1 = pt a.1 from if_pos ⟨a.2, ha⟩]; rfl
  simpa only [Exchanges, eq] using h.exchanges_of_finset (Φ.letters.filterMap (pt ·.1)).toFinset slot pt' (fun a x e => by
    obtain ⟨⟨n, hn⟩, e⟩ := Option.ite_none_right_eq_some.1 e
    exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hn, e⟩)) Φ

end IsBranchedFrame

end FontaineMazurTheory.Monodromy.Branches
