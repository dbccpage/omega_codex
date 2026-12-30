import Gln.GaussianModel.TensorProducts.Cycles.FullRank

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Theory Real Filter
open GaussianTensorProducts.Window (after)
open FormsAsCovers.Graph (spanOf)
open scoped Matrix

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q A B α η ρ : ι → ℝ} {𝒯 : Theory R P} {n j : ℕ} {S : ι → Set P} {C : ℝ}
  {c : ι → P → Chain n} {x y E U V ϑ : ι → P → ℝ} {w : ι → P → ℂ} {M : ι → ℕ} {ε : ℕ → ι → ℝ}

def Theory.Centred (𝒯 : Theory R P) (α : ι → ℝ) (ϑ : ι → P → ℝ) : Prop := ∀ i, ∀ p ∈ 𝒯.good i, 0 < ϑ i p → ∃ σ, |σ - α i| ≤ 1 / 5 ∧ tau p σ ≠ 0

namespace Cycle

theorem label_of_le (l : 𝒯.Label U w) (s : 𝒯.Slim V) (h : ∀ i, ∀ p ∈ 𝒯.good i, w i p ≠ 0 → V i p ≤ U i p) : 𝒯.Label V w :=
  have u := l.isTest.slim
  have k : 𝒯.Slim fun i p => max (V i p - U i p) 0 := by tame
  (l.union₂ ((Label.const k (.const 0)).congr (by grind))).mono s (.const 1) (by grind)

theorem exists_cube (h : 𝒯.IsCut c Q y) (wide : ∀ i, n + 1 ≤ Q i) (dirty : ∀ i, ∀ p ∈ 𝒯.good i, Dirty (c i p) (2 / 3) (y i p)) (s : 𝒯.Slim U) :
    ∃ u, 𝒯.Slim u ∧ ∀ i, ∀ p ∈ 𝒯.good i, (∀ σ, Std (c i p) C σ → finish (c i p) σ ≤ y i p - u i p) ∧ (u i p < U i p → Window.IsCut (c i p) (y i p - u i p)) := by
  obtain ⟨K, b, one, clean⟩ := h.clean
  have pos (i) := one_pos.trans_le (one i)
  obtain ⟨u, slim, k⟩ := h.exists_detector (k := 1) (fun i => {v | finite (v 0) ∈ lattice (Fin n) 1 ∧ (K i)⁻¹ < ‖real (v 0)‖ ∧ ∀ k, |real (v 0) k| ≤ 3 / 5})
    (N := fun _ => 2) ⟨.const _, fun _ => level_two h.sharp⟩ (b.add (.const 15)) s fun i v h => Fin.forall_fin_one.2
      ⟨h.1, norm_pos_iff.1 ((inv_pos.2 (pos i)).trans h.2.1), by linarith [norm_le_of_abs h.2.2, wide i, n.cast_nonneg (α := ℝ)]⟩
  refine ⟨u, slim, fun i p m => ?_⟩
  have dirty (T : y i p - u i p ∈ (c i p).times 1) : ∃ v ∈ points (c i p) (y i p - u i p), v ≠ 0 ∧ ∀ k, |v k| ≤ 2 / 3 := by
    obtain e | z := (slim.nonneg i p m).eq_or_lt
    · rw [← e, sub_zero] at T ⊢
      exact (dirty i p m T).imp fun v => .imp_right (.imp_right fun l k => (PiLp.norm_apply_le v k).trans l)
    obtain ⟨v, ⟨int, far, cube⟩, b⟩ := (k i p m).2.2 z
    obtain ⟨w, mem, close⟩ := b 0
    have le {a} (z : 0 < a) (l : a ≤ K i + 15) : exp (-(K i + 15)) ≤ a⁻¹ := exp_neg _ ▸ inv_anti₀ z (by linarith [add_one_le_exp (K i + 15)])
    refine ⟨_, ⟨w, mem, rfl, int_of_close close int⟩, fun e => far.not_ge (by simpa [e] using close.le.trans (le (pos i) (by simp))), fun k => ?_⟩
    linarith [abs_sub_of_close close k, @le 15 (by simp) (by linarith [pos i]), cube k, abs_sub_abs_le_abs_sub (real w k) (real (v 0) k)]
  have clean := (clean i p m).mono le_rfl (sub_le_self _ (slim.nonneg i p m))
  refine ⟨fun σ h => h.finish_le dirty, fun lt => ⟨(clean _ · |>.1), ?_, dirty⟩⟩
  rintro s _ l ⟨v, a, rfl, b⟩ cube
  exact (clean s l).2 _ ⟨v, a, rfl, b⟩ (le_of_not_gt fun far => ((k i p m).2.1 s (fun _ => v) ⟨b, far, cube⟩ fun _ => a).not_gt (lt_min lt (by linarith)))

theorem exists_standard {m φ} (pos : 0 < n) (isCut : 𝒯.IsCut c Q y) (dirty : ∀ i, ∀ p ∈ 𝒯.good i, Dirty (c i p) (2 / 3) (y i p)) (sU : 𝒯.Slim U) (s : 𝒯.Slim ϑ)
    (sE : 𝒯.Slim E) (g : 𝒯.Good x) (vert : 𝒯.Vertical fun i p => y i p - x i p) (legs : ∀ i, ∀ p ∈ 𝒯.good i, ∀ t > 0, t ≤ 2 * ϑ i p → Window.Over (c i p) t)
    (ends : ∀ i, ∀ p ∈ 𝒯.good i, ∀ σ, Std (c i p) C σ → x i p = finish (c i p) σ ∧ E i p = min (densityTime (c i p) σ) (2 * ϑ i p) ∧ y i p - x i p ≤ U i p)
    (level : 𝒯.IsLevel c M) (waves : Waves R M ρ ε m φ) (nested : Nested n R η ρ ε) (small : ∀ i, η i * big (R i) ^ 2 ≤ tiny n)
    (wide : ∀ i, 3 * n + big (R i) ≤ Q i ∧ M i * ρ i + 2 ≤ Q i) (narrow : ∀ i, Narrow n C (η i)) (z : ∀ l i, m l i ≠ 0)
    (bad : ∀ l i, ∀ p ∈ 𝒯.good i, (c i p).leg ∣ m l i → p ∈ S i)
    (kind : j = 1 ∨ j = 0 ∧ ∃ (χ : ι → Test (Fin n) ℝ) (m : ι → ℕ), (∀ k, Bounded R fun i => (χ i).gauge k) ∧ ∀ i, (χ i).level ∣ 1 ∧ Tuned 1 (m i) (η i) n (χ i) ∧
      ∀ p ∈ 𝒯.good i, ((c i p).leg ∣ m i → p ∈ S i) ∧ ∀ σ, Std (c i p) C σ → ϑ i p ≤ |after (c i p) (x i p) (χ i)|) :
    ∃ v, 𝒯.Label E v ∧ (𝒯.NullOff S fun i => cut (ϑ i) * dv (x i) ^ j * test n (v i) (x i) (E i)) ∧ ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i,
      (v i p ≠ 0 → ∃ σ, Std (c i p) C σ) ∧ ∀ σ, 0 < ϑ i p → |σ| ≤ 3 / 5 → finish (c i p) σ ≤ y i p →
        ∀ t ∈ timesAt (c i p) σ, ‖v i p - ((∏ l, (c i p).mass 1 t (φ l i)) * exp σ ^ j : ℝ)‖ ≤ δ i := by
  obtain ⟨u, su, cube⟩ := exists_cube (C := C) (U := fun i p => U i p + 2 * ϑ i p) isCut (fun i => by linarith [wide i, one_le_big (R i), n.cast_nonneg (α := ℝ)])
    dirty (by tame)
  let T : Scene 𝒯 n := ⟨c, Q, ρ, η, _, fun i p => min (2 * ϑ i p) (max (U i p + 2 * ϑ i p - u i p) 0), M, ε, m, φ, isCut.sub su, by tame,
    fun i p m z => ⟨legs i p m _ z (min_le_left ..), (cube i p m).2 (by grind)⟩, level, waves, nested, small, wide⟩
  have narrow (i) : Narrow n C (T.ε n i) := (narrow i).mono (T.ε_le le_rfl i)
  have top {i p σ} (m : p ∈ 𝒯.good i) (h : Std (c i p) C σ) : T.top i p = 2 * ϑ i p :=
    min_eq_left (le_max_of_le_left (by linarith [(cube i p m).1 σ h, (ends i p m σ h).1, (ends i p m σ h).2.2]))
  obtain ⟨label, off⟩ : 𝒯.Label (T.E n) (T.v C j) ∧ 𝒯.NullOff S fun i => cut (fun p => T.top i p / 2) * dv (T.x i) ^ j * test n (T.v C j i) (T.x i) (T.E n i) := by
    obtain rfl | ⟨rfl, χ, k, b, h⟩ := kind
    · simpa only [pow_one] using T.kills narrow pos z bad
    obtain ⟨l, e⟩ := Nat.exists_add_one_eq.2 pos
    have := T.descend (N := fun _ => 1) (m := k) e.le (T.horocycle z bad e.le) (h · |>.1) b (fun i => by
      rw [e]; exact fun ξ z => ((h i).2.1 ξ z).imp fun _ => .imp_right fun k l u a b => k l u a (isNear_mono b (T.ε_le le_rfl i)))
      (fun i p m => ((h i).2.2 p m).1) (T.slim_depth_div_two (l + 1)) fun i p m => ⟨le_rfl, fun _ z => by
        rw [e] at z ⊢
        obtain ⟨σ, std, -⟩ := T.std narrow m z
        rw [T.depth_top, top m std, ← std.finish_eq (T.legs i p m (z.trans_le T.E_top)).2, ← (ends i p m σ std).1, mul_div_cancel_left₀ _ two_ne_zero]
        exact ((h i).2.2 p m).2 σ std⟩
    simp only [e, T.depth_top, pow_zero, mul_one] at this ⊢
    exact T.of_w (T.label le_rfl) (fun i p _ z => by simp [Scene.v, z]) (.cut (by simpa using T.slim_depth_div_two n)) this
  have same {i p} (m : p ∈ 𝒯.good i) (z : T.v C j i p ≠ 0) : (∃ σ, Std (c i p) C σ) ∧ T.x i p = x i p ∧ T.E n i p = E i p ∧ T.top i p / 2 = ϑ i p := by
    obtain ⟨z, w⟩ := ite_ne_right_iff.1 z
    obtain ⟨σ, std, -⟩ := T.std narrow m z
    have z := z.trans_le T.E_top
    exact ⟨⟨σ, std⟩, ((ends i p m σ std).1.trans (std.finish_eq (T.legs i p m z).2)).symm,
      by rw [T.E_eq narrow m std z (left_ne_zero_of_mul w), top m std, (ends i p m σ std).2.1], by linarith [top m std]⟩
  have label' := label_of_le label sE fun i p m z => (same m z).2.2.1.ge
  obtain ⟨δ, d, near⟩ := T.exists_prod narrow isCut j
  refine ⟨_, label', ?_, δ, d, fun i p m => ⟨(same m · |>.1), fun σ z => near i p m σ fun h => by linarith [top m h]⟩⟩
  have v : 𝒯.Vertical fun i p => T.x i p - x i p := (vert.sub su.vertical).congr fun _ _ _ => sub_right_comm ..
  have g' := T.isCut.good; have st := T.slim
  have lives := label.lives_test g' n
  have a := label.test_congr label' g' g v (.cut s) (fun i p m _ => (eq_or_ne (T.v C j i p) 0).imp (by simp +contextual) fun z => ⟨rfl, (same m z).2.imp_right And.left⟩) n
  have b := (Cong.pow ⟨.dv g', .dv g, ((lives.mul (.vertical (g'.sub g) v)).null fun i p m h => h.2 (sub_eq_zero.2 (same m h.1.1).2.1)).congr fun i => by rw [divisor_sub₂]⟩ j).null
  have e := (lives.mul (.layer (U := fun i p => T.top i p / 2) (by tame) s)).null fun i p m h => h.2 (same m h.1.1).2.2.2
  exact off.congr_null ((((a.times fun i => dv (x i) ^ j).add (b.mul (.cut s))).add (e.times fun i => dv (T.x i) ^ j)).congr fun i => by ring)

theorem after_join (c : Chain n) (g k x) {χ : Test (Fin n) ℝ} (z : ∫ u, ((Chain.join g k)⁻¹ • χ) u = 0) :
    after ((Chain.join (n := n) g k)⁻¹ • c) (x - c.G (Chain.join g k • Chain.origin n)) ((Chain.join g k)⁻¹ • χ) = after c x χ := by
  have mass (t) := c.smul_mass 1 g⁻¹ k⁻¹ t ((Chain.join g k)⁻¹ • χ)
  rw [← FormsAsCovers.Tube.join_inv] at mass
  have := (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (c.G (Chain.join g k • Chain.origin n))).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) (fun t => c.mass 1 t χ - χ 0) (Set.Iic x)
  simp only [after, Chain.before, c.smul_G, z, mass, inv_inv, smul_inv_smul, ← this, Set.preimage_add_const_Iic, show ((Chain.join g k)⁻¹ • χ) 0 = χ 0 by simp]
  ring

theorem Std.reaches {c : Chain n} {g : GL (Fin n) ℝ} {k σ A} (h : Std ((Chain.join g k)⁻¹ • c) C σ) (s : IsSmall A g) :
    Reaches (n * (A * C)) c (σ + position (Chain.join g k)) := by
  obtain ⟨a, std, rfl, t, m, e⟩ := h
  refine ⟨g * a, fun i j => ⟨abs_mulVec_le (v := (a.1 · j)) (s i · |>.1) (std.small · j |>.1), ?_⟩, FormsAsCovers.Graph.GraphBandOrders.stays_join (by simpa using m.1)
    ((c.mem_times_smul 1 g⁻¹ k⁻¹).1 (FormsAsCovers.Tube.join_inv ▸ m.2.1)) (Set.ext fun v => ?_), ?_⟩
  · rw [mul_inv_rev, mul_comm A]; exact abs_mulVec_le (v := (g⁻¹.1 · j)) (std.small i · |>.2) (s · j |>.2)
  · rw [SetLike.mem_coe, ← FormsAsCovers.Tube.points_smul, ← FormsAsCovers.Tube.join_inv, ← SetLike.mem_coe, e]
    refine exists_congr fun m => ?_
    simp only [WithLp.ext_iff, Units.val_mul, ← Matrix.mulVec_mulVec]
    constructor <;> intro h
    · rw [h, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec]
    rw [← h, Matrix.mulVec_mulVec _ g⁻¹.1, g.inv_mul, Matrix.one_mulVec]
  simp [Tube.position_join, log_mul, g.det_ne_zero, a.det_ne_zero]

theorem norm_of_reaches {c : Chain n} {B σ t v} (h : Reaches B c σ) (l : t < finish c σ) (m : v ∈ points c t) (z : v ≠ 0) : 1 ≤ n * (B * ‖v‖) := by
  obtain ⟨g, s, stays, rfl⟩ := h
  have mem := (FormsAsCovers.Graph.GraphBandOrders.timesAt_join (c := c) (σ := position (Chain.join g 1)) g⁻¹ 1⁻¹).le
  replace mem := @mem (FormsAsCovers.Tube.start ((Chain.join g 1)⁻¹ • c)) <| by
    rw [← FormsAsCovers.Tube.join_inv]; simpa [Tube.position_join, Tube.timesAt_stay stays] using stays.start_mem
  have e := timesAt_eq c (position (Chain.join g 1))
  have := (FormsAsCovers.Tube.points_smul g⁻¹ 1⁻¹).2 <| FormsAsCovers.Graph.GraphBandOrders.points_eq (e.ge ⟨le_max_of_le_right (e.le mem).1, max_lt l (e.le mem).2⟩) mem ▸
    FormsAsCovers.Tube.points_mono c (le_max_left ..) m
  rw [← FormsAsCovers.Tube.join_inv, stays.start_mem.2] at this
  obtain ⟨a, e⟩ := this
  by_contra! lt
  obtain rfl : a = 0 := funext fun k => Int.abs_lt_one_iff.1 <| by
    rify; rw [← FormsAsCovers.Tube.ι_apply, e]; exact (abs_mulVec_le (s k · |>.2) (PiLp.norm_apply_le v)).trans_lt lt
  have := congrArg (g.1 *ᵥ ·.ofLp) e
  simp only [Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec] at this
  exact z (by simpa using this.symm)

theorem finish_le_of_dirty {c : Chain n} {B σ w t} (h : Reaches B c σ) (d : Dirty c w t) (z : 0 ≤ B) (l : n * (B * w) < 1) : finish c σ ≤ t := le_of_not_gt fun lt =>
  let ⟨_, a, b, le⟩ := d (c.isLowerSet_times 1 (le_max_left ..) ((timesAt_eq c σ).ge ⟨le_max_right .., max_lt lt (sub_lt_self _ h.dwell_pos)⟩).2.1)
  l.not_ge ((norm_of_reaches h lt a b).trans (by gcongr))

abbrev FramedWhittakerWeight.frame (a : FramedWhittakerWeight n) : GL (Fin n) 𝔸 := Chain.join a.g a.k

theorem exists_label {k : I} {a : ι → FramedWhittakerWeight (r k)} (frame : ∀ i, IsSmall (A i) (a i).g ∧ 1 ≤ A i ∧ r k * (A i * C) ≤ B i ∧ 0 ≤ B i ∧ |position (a i).frame - α i| ≤ 26 / 100)
    (bA : Bounded R A) (bB : Bounded R B) (bM : Bounded R fun i => (M i : ℝ)) (waves : Waves R M ρ ε (fun l i => (a i).m l) fun l i => (a i).φ l)
    (nested : Nested (r k) R η ρ ε) (small : ∀ i, η i * big (R i) ^ 2 ≤ tiny (r k)) (narrow : ∀ i, Narrow (r k) C (η i)) (z : ∀ l i, (a i).m l ≠ 0) :
    ∀ᶠ Q in wide R, ∀ (𝒯 : Theory R P) y x E ϑ S j, 𝒯.Ready (fun _ => chain k) Q y → 𝒯.Ends (fun _ => chain k) B α x E → (𝒯.Vertical fun i p => y i p - x i p) →
    𝒯.Under α ϑ → 𝒯.Centred α ϑ → (∀ i, M i ∈ 𝒯.levels (fun _ => chain k) i) → (∀ l i, ∀ p ∈ 𝒯.good i, (a i).m l ∉ away (chain k p) → p ∈ S i) →
    (j = 1 ∨ j = 0 ∧ ∃ (χ : ι → Test (Fin (r k)) ℝ), (∀ k, Bounded R fun i => (χ i).gauge k) ∧ ∀ i, ∃ m, (χ i).level ∣ 1 ∧ m ≠ 0 ∧
      Tuned 1 m (η i) (r k) ((a i).frame⁻¹ • χ i) ∧ ∀ p ∈ 𝒯.good i, (m ∉ away (chain k p) → p ∈ S i) ∧
        (p ∈ tube (chain k) (B i) (α i) → ϑ i p ≤ |after (chain k p) (x i p) (χ i)|)) →
    ∃ v, 𝒯.Label (fun i p => min (E i p) (2 * ϑ i p)) v ∧ (𝒯.NullOff S fun i => cut (ϑ i) * dv (x i) ^ j * test (r k) (v i) (x i) fun p => min (E i p) (2 * ϑ i p)) ∧
      ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, (v i p ≠ 0 → p ∈ tube (chain k) (B i) (α i)) ∧ ∀ h, 0 < ϑ i p → At (chain k p) h →
        Reaches (B i) (chain k p) (position h) → |position h - α i| ≤ 1 / 3 →
        ‖v i p - ((∏ l, thetaSum ((a i).φ l) ((a i).frame⁻¹ * h)) * exp (position h - position (a i).frame) ^ j : ℝ)‖ ≤ δ i := by
  have rank : 0 < r k := by have := two_le P k; omega
  obtain ⟨W, bW, w1, w2⟩ := (wide_bounded.and ((wide_ge (R := R) (K := fun i => 3 * r k + big (R i)) (by bounded)).and (wide_ge ((bM.mul nested.bounded).add (.const 2))))).exists
  filter_upwards [wide_ge (R := R) (K := fun i => r k ^ 2 * A i ^ 2 * (W i + 1)) (by bounded), wide_ge (R := R) (K := fun i => r k ^ 2 * A i ^ 2 * 2) (by bounded),
    wide_ge (R := R) (K := fun i => r k * B i + 1) (by bounded), wide_ge (.const 1), wide_ge bB] with Q q1 q2 q3 q4 q5 𝒯 y x E ϑ S j ready ends vert under centred level bad kind
  have sharp := ready.isCut.sharp
  have one (i) := level_of_dvd sharp (level i) (one_dvd _)
  have framed {T : Set ℕ} (i) (m : 1 ∈ T) : Framed T (A i) (a i).frame := ⟨(frame i).1, 1, m, mod_cast (frame i).2.1, Tube.den_join⟩
  choose! q pos using sharp.pos
  have away (i p m) := Tube.one_away (pos i p m)
  have leg {i p N} (m : p ∈ 𝒯.good i) (d : ((a i).frame⁻¹ • chain k p).leg ∣ N) : N ∉ GaussianTensorProducts.away (chain k p) := fun h =>
    (Ages.off (q := q i p) (by simpa using pos i p m) (by simpa)).leg d
  have q0 (i) := one_pos.trans_le (q4 i)
  obtain ⟨U, sU, ceiling⟩ := ready.ceiling
  have std {i p σ} (h : Std ((a i).frame⁻¹ • chain k (p : P)) C σ) : |σ + position (a i).frame - α i| ≤ 1 / 3 ∧ Reaches (B i) (chain k p) (σ + position (a i).frame) :=
    ⟨by have := h.abs_le; have := (frame i).2.2.2.2; grind only [abs, max_def], (h.reaches (frame i).1).mono (frame i).2.2.1⟩
  have size := ready.isCut.chains.size (Ages.bounded_gauge (S := fun _ => {1}) bA (by simp) (framed · rfl) (Chain.origin _))
  have unit (i) := ready.isCut.chains.unit i ((a i).frame • Chain.origin _)
  have g := ends.isCut.good.sub (Actual.unit unit size).good
  obtain ⟨v, label, off, δ, d, near⟩ := exists_standard (S := S) (j := j) rank (ready.isCut.smul bA (fun i => framed i (one i)) bW q1)
    (fun i p m => ((ready.dirty i p m).smul (pos i p m) (framed i (away i p m))).mono ((mul_inv_le_iff₀ (q0 i)).2 (by linarith [q2 i, q0 i])) le_rfl)
    sU under.slim (ends.slim.min (under.slim.const_mul (.const 2) fun _ => zero_le_two)) g (vert.congr (by simp))
    (fun i p m t z l => let ⟨σ, x, y⟩ := centred i p m (by linarith)
      Window.over_frame k _ (chain_fibreAt k p _ ▸ pos i p m) (chain_fibreAt k p _ ▸ (level_two sharp).2 p m) z (l.trans (under.le i p m σ (by linarith) y))
        (by have := (frame i).2.2.2.2; grind only [abs, max_def]))
    (fun i p m σ h => by
      obtain ⟨e, f⟩ := ends.eq i p m _ (std h).1 (std h).2
      rw [Tube.den_join.finish (pos i p m) (away i p m) h.dwell_pos.ne', Tube.den_join.dwell_inv_smul (pos i p m) (away i p m), e, f]
      exact ⟨rfl, rfl, by linarith [ceiling i p m _ ((std h).2.mono (q5 i)), (std h).2.dwell_pos]⟩)
    ⟨bM, by simpa only [levels, Chain.smul_fibreWeight] using level⟩ waves nested small (fun i => ⟨w1 i, w2 i⟩) narrow z (fun l i p m d => bad l i p m (leg m d)) <|
    kind.imp_right <| .imp_right fun ⟨χ, b, h⟩ => by
      choose m level z tuned h using h
      obtain ⟨K, bK, -, le⟩ := Ages.exists_gauge_le (S := fun _ => {1}) bA (by simp) fun i => Ages.framed_inv (framed i rfl)
      refine ⟨fun i => (a i).frame⁻¹ • χ i, m, fun k => ((bK.pow k).mul (b k)).of_nonneg (fun _ => Test.gauge_nonneg ..) fun _ => le .., fun i =>
        ⟨(Test.level_act_dvd ⟨(a i).k⁻¹, rfl⟩ _).trans (level i), tuned i, fun p m => ⟨fun d => (h i p m).1 (leg m d), fun σ s => ?_⟩⟩⟩
      obtain ⟨l, e⟩ := Nat.exists_add_one_eq.2 rank
      rw [after_join _ _ _ _ (Tuned.integral (j := l) (by simpa only [e] using tuned i) (z i)
        ((mul_nonneg (zero_le_one.trans (nested.one_le i)) (nested.pos _ i).le).trans (nested.last i)) e.le)]
      exact (h i p m).2 ⟨_, std s⟩
  refine ⟨v, label, ?_, δ, d, fun i p m => ⟨fun z => ((near i p m).1 z).elim fun _ h => ⟨_, std h⟩, fun h z at' reach l => ?_⟩⟩
  · have e : 𝒯.Null fun i => dv (fun p => x i p - (chain k p).G ((a i).frame • Chain.origin _)) - dv (x i) := (Null.unit unit size).neg.congr (by simp [divisor_sub₂])
    have := (Cong.pow ⟨.dv g, .dv ends.isCut.good, e.mul_left (.cut under.slim)⟩ j).mul
      ⟨(label.lives_test g _).tame, (label.lives_test ends.isCut.good _).tame, (label.test_shift g ends.isCut.good e (r k)).mul_left (.cut under.slim)⟩
    exact off.congr_null (this.null.congr fun i => by ring)
  have at' : At ((a i).frame⁻¹ • chain k p) ((a i).frame⁻¹ * h) := (Tube.den_join.at_iff (pos i p m) (away i p m)).2 (by simpa)
  have pos' : 0 < ((a i).frame⁻¹ • chain k p).zp (q i p) := by simpa using pos i p m
  have e : position ((a i).frame⁻¹ * h) = position h - position (a i).frame := by rw [Tube.position_add, Tube.position_neg, neg_add_eq_sub]
  obtain ⟨t, mem⟩ := FormsAsCovers.Graph.GraphBandOrders.densityTime_ne_zero.1 (at'.dwell_pos pos').ne'
  simp only [thetaSum, ← e, fun l => (at'.hasSum_mass pos' mem ((waves.confined l).level i) (away_smul.ge ⟨(level i).1, (level i).2 p m⟩)).tsum_eq]
  refine (near i p m).2 _ z (by have := (frame i).2.2.2.2; grind only [abs, max_def]) ?_ t mem
  rw [Tube.den_join.finish (pos i p m) (away i p m) (at'.dwell_pos pos').ne', e, sub_add_cancel]
  exact sub_le_sub_right (finish_le_of_dirty reach (ready.dirty i p m) (frame i).2.2.2.1 (by rw [← mul_assoc, mul_inv_lt_iff₀ (q0 i)]; linarith [q3 i])) _

end Cycle
end GaussianTensorProducts
