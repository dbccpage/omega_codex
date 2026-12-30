import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.InfiniteComplexes
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Derivative

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Topology Theory
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F : Cx 𝔅} {K : Theory 𝔅} {Φ : System 𝔅} {w β ε : ℝ} {N : ℝ≥0} {s : Sec 𝔅 w N} {n : ℕ}

theorem Theory.Nil.koszul (h : Nil s n K) : ∃ Z : Cx 𝔅, (∀ i, (-n ≤ Z.deg i ∧ Z.deg i < 1) ∧ 𝔅.width (Z.line i) = fun _ => (Z.deg i + 1) * w) ∧
    (∃ i, Z.deg i = 0) ∧ Nil s 0 (K.tensor Z) := by
  induction n generalizing K with
  | zero => exact ⟨free (𝔅.O fun _ => w) Unit 0, by simp, by simp, h.tensor _⟩
  | succ n i =>
    obtain ⟨Z, a, ⟨j, b⟩, c⟩ := i (Nil.tw (K := K.cut s) h 0 (-w))
    refine ⟨Z ⊠ (free (𝔅.O fun _ => -w) Unit (-0) ⊠ cone s.x), ?_, ⟨(j, (), .inl s.some.some), by simp [b, s.target.deg]⟩, ?_⟩
    · rintro ⟨i, _, k | k⟩ <;> have := (a i).1 <;> refine ⟨by simp only [Sum.elim_inl, Sum.elim_inr, s.source.deg, s.target.deg]; omega, ?_⟩ <;> ext <;>
        simp [a, s.source.deg, s.target.deg, s.source.width, s.target.width]
      ring
    · convert c.smul (Fintype.card s.B.ι) using 1; simp [tensor_tensor, Theory.cut, -tw_tensor]; rfl

theorem Theory.Dim.exists_onto (d : K.Dim n) (p : 0 ≤ w) : ∃ (N C : ℝ≥0) (s : Sec 𝔅 w N), ∀ t (Φ : System 𝔅) m,
    (∀ r : ℕ, 0 < r → r ≤ n → Φ.Bound (K.tw r (t - r * w)) m) → ∀ i, ∀ ε > 0, ∃ j f, Φ.Step i j f ∧
      ∀ {G} (g : _ ⟶ G), (K.tw 0 (t + w)).ρ (f ≫ g) ≤ (K.tw 0 t).rank g s + C * m + ε := by
  obtain ⟨s, c⟩ := d.exists p
  obtain ⟨Z, a, ⟨j, o⟩, c⟩ := c.koszul
  have pure (e e' : ℤ) (q : e' = e + 1) : (Z.sorted.part e e').Pure (fun _ => (e + 1) * w) e :=
    have (i : (Z.sorted.part e e').ι) : Z.deg i = e := by have := i.2; omega
    ⟨fun i => by simp [a, this], this⟩
  obtain ⟨y, ⟨r⟩⟩ := Z.sorted.extension (a := -1) (b := 0) (c := 1) (by simp) (by simp)
  have : Nonempty (Z.sorted.part 0 1).ι := ⟨j, by omega⟩
  obtain ⟨N, Y, C, q⟩ : ∃ N, ∃ Y : Sec 𝔅 w N, ∃ c : ℝ≥0, ∀ K : Theory 𝔅, K.cut Y = c • K.tensor (Z.sorted.part (-1) 1) :=
    ⟨_, ⟨y, ⟨fun i => ((pure (-1) 0 rfl).width i).trans (by simp; rfl), fun i => sub_eq_zero.2 ((pure (-1) 0 rfl).deg i)⟩, by simpa using pure 0 1 rfl,
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm⟩, _, fun K => congrArg _ (K.tensor_like r)⟩
  let e (r : ℕ) : ℝ≥0 := Fintype.card (Z.sorted.part (-1 - n + r) (-1 - n + r + 1)).ι
  refine ⟨N, C * ∑ r ∈ .range n, e r, Y, fun t Φ m h i ε z => ?_⟩
  have v := System.Bound.part (Φ := Φ) (K := (K.tw 0 t).tw (-1) 0) Z.sorted (-1 - n) (m := fun r => e r * m) n fun r v => by
    rw [tensor_time _ (pure _ _ rfl)]
    convert (h (n - r) (by omega) (by omega)).smul (e r) using 2; simp [v.le]; congr 1 <;> ring
  rw [sub_add_cancel, tw_tensor] at v
  obtain ⟨j, f, x, v⟩ := (((K.tw 0 t).tri (Z.sorted.extension (a := -1 - n) (b := -1) (c := 1) (by simp) (by simp))).fst.bound v
    (.of_le (m := 0) fun i => by rw [tensor_part _ _ fun i => by have := (a i).1; omega, tw_tensor]; exact c.tw _ _ _)).smul C i ε z
  refine ⟨j, f, x, fun g => Y.cancel ?_⟩
  have := (K.tw 0 t).mid_of_exact f g (exact_cokernel₂ Y.x)
  grw [ρ_target, ρ_sec, le_tensor_target, tw_tw, add_zero] at this
  rw [← q, Theory.cut, smul_ρ, NNReal.coe_inv, inv_mul_le_iff₀ (by positivity), ← Finset.sum_mul] at v
  push_cast at v ⊢; linarith

def System.Low (Φ : System 𝔅) (K : Theory 𝔅) : Prop := ∀ j > 0, ∀ t ≥ 0, Φ.Bound (K.tw j t) 0

namespace System.Low
variable [T : K.Tame] (h : Φ.Low (K.tw 0 (-β))) (b : 0 < β)
include h b

theorem exists_onto (p : 0 ≤ w) : ∃ (k : ℕ) (u : ℝ) (N : ℝ≥0) (s : Sec 𝔅 u N), k * u = w ∧ ∀ l : ℕ, ∀ i, ∀ ε > 0, ∃ j f, Φ.Step i j f ∧
    ∀ {G} (g : _ ⟶ G), (K.tw 0 (l * u + u)).ρ (f ≫ g) ≤ (K.tw 0 (l * u)).rank g s + ε := by
  obtain ⟨n, d⟩ := T
  obtain ⟨k, z, l⟩ := ((eventually_ne_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (n * w)).eventually_le_const b)).exists
  replace p : 0 ≤ w / k := by positivity
  obtain ⟨N, C, s, o⟩ := d.exists_onto p
  refine ⟨k, _, N, s, by field_simp, fun t => ?_⟩
  simpa using o (t * (w / k)) Φ 0 fun r x y => by
    simpa using h r (by omega) (β + (t * (w / k) - r * (w / k))) (by grw [y, ← l, mul_div_assoc, add_sub_cancel]; positivity)

theorem exists_step_comp_le_of_vanishing (p : 0 ≤ w) (i) (z : 0 < ε) : ∃ j f, ∃ θ > 0, Φ.Step i j f ∧ ∀ {G} (g : _ ⟶ G), K.ρ g ≤ θ → (K.tw 0 w).ρ (f ≫ g) ≤ ε := by
  obtain ⟨k, u, N, s, rfl, o⟩ := h.exists_onto b p
  clear p
  induction k generalizing i ε with
  | zero => exact ⟨i, _, ε, z, Φ.id i, by simp⟩
  | succ k r =>
    obtain ⟨j, f, x, l⟩ := o k i _ (half_pos z)
    obtain ⟨δ, p, v⟩ := exists_pos_mul_lt (half_pos z) (N : ℝ)
    obtain ⟨j, f', θ, q, y, r⟩ := r j p
    refine ⟨j, _, θ, q, Φ.comp x y, fun g e => ?_⟩
    grw [Nat.cast_succ, add_one_mul, Category.assoc, l, rank_le_source, r g e]; linarith

end System.Low

variable {S : Set (Part F)}

theorem Closed.corank (c : Closed S) (K : Theory 𝔅) (w : ℝ) (z : 0 < ε) : ∃ p ∈ S, ∀ q ∈ S, ∀ {N} (s : Sec 𝔅 w N),
    (K.tw 0 w).ρ p.b ≤ K.rank q.b s + ε / 2 → ∀ᶠ r in along S, K.corank r.b s ≤ ε :=
  have := c.neBot
  (c.largest (K.tw 0 w) (half_pos z)).exists.imp fun _ h => h.imp_right fun h _ m _ s l =>
    (along_ge m).mono fun r k => by unfold Theory.corank; linarith [h r k.1, Part.rank_le k.2 K s]

def Slow (S : Set (Part F)) (K : Theory 𝔅) (s : Sec 𝔅 w N) : Prop := ∀ ε > 0, ∀ᶠ p in along S, K.corank p.b s ≤ ε

theorem Closed.exists_slow [K.Tame] (c : Closed S) (h : (system S).Low (K.tw 0 (-β))) (b : 0 < β) (p : 0 ≤ w) : ∃ N, ∃ s : Sec 𝔅 w N, Slow S K s := by
  obtain ⟨k, u, N, s, rfl, o⟩ := h.exists_onto b p
  refine ⟨_, s.pow k, ?_⟩
  clear p
  induction k with
  | zero => exact fun ε z => .of_forall fun _ => (corank_pow_zero ..).trans_le z.le
  | succ k r =>
    intro ε z
    obtain ⟨δ, y, v⟩ := exists_pos_mul_lt (half_pos z) (N : ℝ)
    obtain ⟨p, m, l⟩ := c.corank (K.tw 0 (k * u)) u (half_pos z)
    obtain ⟨q, f, e, x⟩ := o k ⟨p, m⟩ _ (half_pos (half_pos z))
    filter_upwards [r δ y, l q q.2 s (by simpa [show f ≫ q.1.b = p.b from e] using x q.1.b)] with r a b
    grw [s.pow_succ, corank_mul, a, b]; linarith

end SteinbergForms.Round
