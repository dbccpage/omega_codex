import Gln.GaussianModel.TensorProducts.CutsAndConvexity.ConvexSums

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Ages Theory
open scoped Matrix

variable {I P ι κ : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q Q' W B K : ι → ℝ} {𝒯 𝒮 : Theory R P} {n : ℕ} {c : ι → P → Chain n}
  {x y U : ι → P → ℝ} {φ : ι → (Fin n → 𝔸) → ℝ} {ψ : ι → Test (Fin n) ℝ}

namespace Ages

structure Parent (𝒯 : Theory R P) (c : ι → P → Chain n) (K W : ι → ℝ) (y : ι → P → ℝ) : Prop where
  timely : IsCleanCutAtScale 𝒯 c K y fun _ _ => 0
  good : 𝒯.Good y
  bounded : Bounded R W
  wide : 𝒯.Good fun i p => ages (c i p) (y i p) (adelicTentFunction (W i))

theorem Parent.isCut (h : Parent 𝒯 c K W y) (s : 𝒯.Slim fun i p => y i p - x i p) (b : Bounded R Q) (l : ∀ i, Q i ≤ W i) : 𝒯.IsCut c Q x :=
  ⟨h.timely.chains, h.timely.sharp, by simpa using h.good.sub s.good, b, y, K, W, h.timely.bounded, h.bounded, fun i => ⟨h.timely.one_le i, l i⟩,
    fun _ _ => h.timely.clean, by simpa using h.timely.cvx, s, h.wide⟩

theorem IsCleanCutAtScale.good_ages_of_tentFunction {H} (h : IsCleanCutAtScale 𝒯 c K x H) (g : 𝒯.Good fun i p => H i p - x i p) (b : Bounded R W)
    (wide : 𝒯.Good fun i p => ages (c i p) (x i p) (adelicTentFunction (W i))) (k : 𝒯.Rough c (fun i => W i + 1 / 2) φ) :
    𝒯.Good fun i p => ages (c i p) (x i p) (φ i) := by
  obtain ⟨B, hB, one, l⟩ := k.bound
  refine h.good_ages g (k.mono (by norm_num)) (rough_tentFunction b) (by bounded) (hB.mul (.const 2)) wide fun i v => ?_
  have z := zero_le_one.trans (one i)
  by_cases e : φ i v = 0
  · rw [e, abs_zero]; linarith [mul_nonneg z (adelicTentFunction_nonneg (W i) v)]
  grw [l, adelicTentFunction, ← le_max_left, k.support e]; linarith

omit [Fintype I] [Setting I r P] in
theorem exists_level_one_testFunctions (𝒯 : Theory R P) (c : ι → P → Chain n) (l : ∀ i, (ψ i).level = 1) (b : ∀ k, Bounded R fun i => (ψ i).seminorm k) (z : ∀ i v, 0 ≤ ψ i v) :
    (∃ W δ : ι → ℝ, Bounded R W ∧ Negligible R δ ∧ ∀ i v, W i ≤ ‖real v‖ → ψ i v ≤ δ i) → ∃ W, Bounded R W ∧ 𝒯.Probes c W ψ
  | ⟨_, δ, a, d, h⟩ => ⟨_, a.add (.const 1), by simpa only [l] using isLevel_one, b, δ, d, fun i v s =>
    (abs_of_nonneg (z i v)).trans_le (h i v (by simpa [l] using s))⟩

open Classical in
theorem ages_smul {c : Chain n} {g : GL (Fin n) 𝔸} {d q : ℕ} {w x : ℝ} (h : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) (k : Clean c w x) (r : ℝ) :
    ages c x (fun v => adelicTentFunction r ((d : ℚ)⁻¹ • g⁻¹.1 *ᵥ v) * if finite ((d : ℚ)⁻¹ • g⁻¹.1 *ᵥ v) ∈ lattice (Fin n) 1 then 1 else 0) =
      ages (g⁻¹ • c) (x - c.G (g • Chain.origin n)) (adelicTentFunction r) ∧
    ∀ {ε u v}, Close (d * d) ε u v → (finite ((d : ℚ)⁻¹ • g⁻¹.1 *ᵥ u) ∈ lattice (Fin n) 1 ↔ finite ((d : ℚ)⁻¹ • g⁻¹.1 *ᵥ v) ∈ lattice (Fin n) 1) := by
  have o := off pos a
  have z : (d : ℚ) ≠ 0 := by simpa using a.1
  obtain ⟨A, hA⟩ : ∃ A : (Fin n → 𝔸) → _, ∀ v, (d : ℚ)⁻¹ • g⁻¹.1 *ᵥ v = A v := ⟨_, fun _ => rfl⟩
  have inj {u v} : real (A u) = real (A v) ↔ real u = real v := by
    rw [← hA, ← hA, map_smul, map_smul, smul_right_inj (inv_ne_zero z), FormsAsCovers.Tube.real_inj]
  have zero {u} : real (A u) = 0 ↔ real u = 0 := by simpa [← hA 0] using inj (u := u) (v := 0)
  have back (v) : A ((d : ℚ) • g.1 *ᵥ v) = v := by rw [← hA, Matrix.mulVec_smul, inv_smul_smul₀ z]; exact FormsAsCovers.Tube.mulVec_inv g⁻¹ v
  have mem {v t} : A v ∈ (g⁻¹ • c).group 1 (x - c.G (g • Chain.origin n) - t) ↔ v ∈ c.group 1 (x - t) := by
    rw [h.mem_group pos a, ← hA, Matrix.mulVec_smul, FormsAsCovers.Tube.mulVec_inv, ← o.smul_mem, smul_inv_smul₀ z, sub_right_comm, sub_add_cancel]
  have lev {ε u v} (l : Close (d * d) ε u v) : finite (A u) ∈ lattice (Fin n) 1 ↔ finite (A v) ∈ lattice (Fin n) 1 := by
    have := smul_mem_lattice (d : ℚ)⁻¹ (smul_mem_lattice (d : ℚ)⁻¹ (den_mem (v := u - v) (den_inv h) a.1 l.mem))
    rw [← map_smul, ← map_smul, inv_smul_smul₀ z, Matrix.mulVec_sub, smul_sub, hA, hA, Nat.cast_mul, inv_mul_cancel_left₀ z, inv_mul_cancel₀ z] at this
    simpa using add_mem_cancel_left this (y := finite (A v))
  simp only [hA]
  refine ⟨.trans (tsum_congr fun u => ?_) (Function.Injective.tsum_eq (g := fun u => real (A (located c u))) (fun _ _ => inj.1) fun u _ =>
    ⟨real ((d : ℚ) • g.1 *ᵥ vec u 0), (inj.2 real_located).trans (congrArg real (back _))⟩), lev⟩
  set u' := real (A (located c u))
  set b := ageOf (g⁻¹ • c) (x - c.G (g • Chain.origin n)) u'
  have le (i : finite (A (located c u)) ∈ lattice (Fin n) 1) : ageOf c x u ≤ b := (le_or_gt _ 0).elim (·.trans (ageOf_nonneg ..)) fun p =>
    (sub_sub_cancel ..).ge.trans (le_ageOf (mt zero.1 (ne_zero_of_ageOf p)) ⟨_, mem.2 (located_mem_of_ageOf p).2, rfl, i⟩)
  rw [mul_assoc]; refine congrArg _ ?_
  obtain e | p := (show 0 ≤ b from ageOf_nonneg ..).eq_or_lt'
  · split_ifs with i; exacts [(one_mul _).trans ((le i).antisymm (e ▸ ageOf_nonneg ..)), by simp [e]]
  obtain ⟨i, m⟩ := located_mem_of_ageOf p
  have int := den_mem h a.1 i
  have e : real ((d : ℚ) • g.1 *ᵥ located (g⁻¹ • c) u') = u := (inj.1 (by rw [back, real_located])).trans (real_located (c := c) (u := u))
  have ne : u ≠ 0 := mt (zero (u := located c u)).2 (ne_zero_of_ageOf p)
  rw [← back (located _ u')] at i m
  have j := (lev ((o.mul o).located (k _ (sub_lt_self x p)).1 (mem.1 m) int (by rwa [e]))).2 i
  rw [e] at j
  rw [ite_eq_left j, one_mul]
  exact (le j).antisymm ((sub_sub_cancel ..).ge.trans (le_ageOf ne ⟨_, mem.1 m, e, int⟩))

end Ages

theorem IsStop.cvx (h : IsStop R c Q x) (𝒯 : Theory R P) : 𝒯.Cvx fun i p => -x i p := .of_convex h.convex h.size.neg

theorem IsStop.exists_isCleanCutAtScale (h : IsStop R c Q x) (s : 𝒯.Sharp c) : ∃ K, IsCleanCutAtScale 𝒯 c K x fun _ _ => 0 :=
  h.clean.imp fun _ k => ⟨h.chains, s, k.1, k.2.1, fun m => k.2.2 _ _ (s.off isLevel_one m).sharp, .zero, by simpa using h.cvx 𝒯⟩

theorem IsStop.exists_hodge (h : IsStop R c Q x) (l : ∀ i, (ψ i).level = 1) (b : ∀ k, Bounded R fun i => (ψ i).seminorm k) (z : ∀ i v, 0 ≤ ψ i v)
    (tail : ∃ W δ : ι → ℝ, Bounded R W ∧ Negligible R δ ∧ ∀ i v, W i ≤ ‖real v‖ → ψ i v ≤ δ i) :
    ∃ K : ι → ℝ, Bounded R K ∧ (∀ i, 0 ≤ K i) ∧ ∀ 𝒯 : Theory R P, 𝒯.Sharp c → 𝒯.Cvx fun i p => (c i p).before 1 (x i p) (ψ i) - K i * x i p := by
  let 𝒮 : Theory R P := ⟨fun i => {p | (∃ q, 0 < (c i p).zp q) ∧ (c i p).zp 6 = 0}, 0, 0⟩
  obtain ⟨K, t⟩ := h.exists_isCleanCutAtScale (𝒯 := 𝒮) ⟨fun _ _ => And.left, fun _ _ => And.right⟩
  obtain ⟨W, hW, k⟩ := exists_level_one_testFunctions 𝒮 c l b z tail
  obtain ⟨ε, e, pos, rough⟩ := exists_trimmed k .zero
  obtain ⟨M, hM, M0, cv⟩ := t.exists_convex_mul_add_ages rough hW fun i v => sub_nonneg.2 (le_of_abs_le ((abs_clamp_le_abs (pos i).1).trans_eq (abs_of_nonneg (z ..))))
  refine ⟨_, hM.add ((b 0).of_le fun i => (ψ i).norm_le_seminorm 0 0), fun i => add_nonneg (M0 i) (z i 0), fun 𝒯 s =>
    (cv.near (IsNegligibleAtGoodPlaces.congr (t.near_before k.level b rough e fun i v _ => abs_sub_trimmed (pos i).1 _ v).1 fun _ _ _ => by ring)).mono
      fun i p m => ⟨s.1 i p m, s.2 i p m⟩⟩

theorem IsStop.isCut (h : IsStop R c Q x) (s : 𝒯.Sharp c) (l : ∀ i, (ψ i).level = 1) (b : ∀ k, Bounded R fun i => (ψ i).seminorm k) (z : ∀ i v, 0 ≤ ψ i v)
    (tail : ∃ W δ : ι → ℝ, Bounded R W ∧ Negligible R δ ∧ ∀ i v, W i ≤ ‖real v‖ → ψ i v ≤ δ i)
    (g : 𝒯.Good x) (g' : 𝒯.Good fun i p => (c i p).before 1 (x i p) (ψ i)) (hQ : Bounded R Q') (hB : Bounded R B)
    (wide : ∀ i v, finite v ∈ lattice (Fin n) 1 → ‖real v‖ ≤ Q' i + 1 → 1 ≤ B i * ψ i v) : 𝒯.IsCut c Q' x := by
  obtain ⟨K, t⟩ := h.exists_isCleanCutAtScale s
  obtain ⟨W, hW, k⟩ := exists_level_one_testFunctions 𝒯 c l b z tail
  obtain ⟨ε, e, pos, rough⟩ := exists_trimmed k .zero
  have one := (rough_tentFunction (𝒯 := 𝒯) (c := c) hQ).mono fun i => le_max_right (W i) _
  replace rough := (rough.mono fun i => le_max_left _ (Q' i + 1)).max (one.const_mul (.inv_of_le one_pos fun i => one_le_big ((Q' i + 1) * B i)))
  have near := (t.near_before k.level b rough e fun i v m => by
    have a := abs_sub_trimmed (pos i).1 (ψ i) v
    have : adelicTentFunction (Q' i) v ≤ big ((Q' i + 1) * B i) * ψ i v := by
      have := z i v
      have zero := mul_nonneg (big_pos ((Q' i + 1) * B i)).le this
      refine max_le ((le_total ‖real v‖ (Q' i + 1)).elim (fun s => ?_) fun s => by linarith) zero
      grw [← le_big]; nlinarith [wide i v m s, norm_nonneg (real v)]
    rw [← inv_mul_le_iff₀ (big_pos _), show ψ i v = cleared (ψ i) v by simp [cleared, l]] at this
    grind).1
  refine Parent.isCut ⟨t, g, hQ, t.good_ages (.sub .zero g) one rough (by bounded) ((hQ.add (.const 1)).mul hB).big
    (by simpa using (g'.near near.symm).sub (g.const_mul ((b 0).of_le fun i => (ψ i).norm_le_seminorm 0 0))) fun i v => ?_⟩ (by simpa using .zero) hQ fun _ => le_rfl
  rw [abs_of_nonneg (adelicTentFunction_nonneg ..), ← inv_mul_le_iff₀ (big_pos _)]; exact le_max_right ..

namespace Theory.IsCut
variable (h : 𝒯.IsCut c Q x)
include h

theorem exists_parent : ∃ y K W, Parent 𝒯 c K W y ∧ (∀ i, Q i ≤ W i) ∧ 𝒯.Slim fun i p => y i p - x i p :=
  let ⟨y, K, W, a, b, l, k, cv, s, g⟩ := h.hidden
  ⟨y, K, W, ⟨⟨h.chains, h.sharp, a, (l · |>.1), k _ _, .zero, by simpa using cv⟩, by simpa using s.good.add h.good, b, g⟩, (l · |>.2), s⟩

theorem clean : ∃ K : ι → ℝ, Bounded R K ∧ (∀ i, 1 ≤ K i) ∧ ∀ i, ∀ p ∈ 𝒯.good i, Clean (c i p) (K i)⁻¹ (x i p) :=
  let ⟨_, K, _, k, _, s⟩ := h.exists_parent
  ⟨K, k.timely.bounded, k.timely.one_le, fun i p m => (k.timely.clean m).mono le_rfl (sub_nonneg.1 (s.nonneg i p m))⟩

theorem exists_timely : ∃ K H, IsCleanCutAtScale 𝒯 c K x H ∧ 𝒯.Good fun i p => H i p - x i p :=
  let ⟨K, a, b, k⟩ := h.clean; let ⟨H, g, u, _, v⟩ := h.good.exists_good_cvx_add_sub; ⟨K, H, ⟨h.chains, h.sharp, a, b, k _ _, u, v⟩, g.sub h.good⟩

theorem good_ages' (k : 𝒯.Rough c (fun i => Q i + 1 / 2) φ) : 𝒯.Good fun i p => ages (c i p) (x i p) (φ i) := by
  obtain ⟨y, K, W, ⟨t', -, hW, wide⟩, l, s⟩ := h.exists_parent
  obtain ⟨_, H, t, g⟩ := h.exists_timely
  have one := rough_tentFunction (𝒯 := 𝒯) (c := c) hW
  obtain ⟨M, hM, -, cv⟩ := t.exists_convex_mul_add_ages one (by bounded) fun _ => adelicTentFunction_nonneg _
  obtain ⟨B, hB, B1, le⟩ := one.bound
  have := t'.bounded
  refine t.good_ages_of_tentFunction g hW ((((cv.good_of_vertical ((g.const_mul hM).add wide) (.of_le (s.vertical.const_mul
    (c := fun i => (1 + |W i + 1|) ^ (n + 2) * B i * (2 * (2 * K i + 1) ^ n)) (by bounded)) fun i p m => ?_))).sub (g.const_mul hM)).congr (by simp)) (k.mono (by simpa))
  have z := s.nonneg i p m
  have := B1 i
  have e (u) := ageOf_sub (c := c i p) (x := y i p) (u := u) z
  rw [sub_sub_cancel] at e
  rw [add_sub_add_left_eq_sub, ages, ages, ← (t.summable one m).tsum_sub (t'.summable one m)]
  refine ((t'.clean m).summable (inv_pos.2 (t'.pos i)) (ε := (1 + |W i + 1|) ^ (n + 2) * (B i * (y i p - x i p))) (by positivity)
    (fun u a => by simp [e, a, sub_nonneg.1 z]) fun u a => ?_).2.trans_eq (by rw [div_inv_eq_mul]; ring)
  by_cases zero : adelicTentFunction (W i) (located (c i p) u) = 0
  · simp only [zero, zero_mul, sub_self, abs_zero, mul_zero]; positivity
  rw [← mul_sub, abs_mul, e]; gcongr
  exacts [(one.support zero).trans (le_abs_self _), le .., by grind]

theorem good_ages (k : 𝒯.Rough c Q φ) : 𝒯.Good fun i p => ages (c i p) (x i p) (φ i) := h.good_ages' (k.mono (by simp))

theorem good_before (k : 𝒯.Probes c Q ψ) : 𝒯.Good fun i p => (c i p).before 1 (x i p) (ψ i) :=
  let ⟨_, _, t, _⟩ := h.exists_timely; let ⟨_, e, pos, rough⟩ := exists_trimmed k .zero
  ((h.good.const_mul ((k.seminorm 0).of_le fun i => (ψ i).norm_le_seminorm 0 0)).add (h.good_ages rough)).near
    (t.near_before k.level k.seminorm rough e fun i v _ => abs_sub_trimmed (pos i).1 _ v).1

theorem comp (e : κ → ι) : (𝒯.comp e).IsCut (fun k => c (e k)) (fun k => Q (e k)) fun k => x (e k) :=
  let ⟨_, _, _, k, l, s⟩ := h.exists_parent; Parent.isCut ⟨k.1.comp e, k.2.comp e, k.3.comp e, k.4.comp e⟩ (s.comp e) (h.bounded.comp e) fun _ => l _

theorem mono (l : 𝒯.TheoryLe 𝒮) : 𝒮.IsCut c Q x :=
  let ⟨_, _, _, ⟨t, a, b, w⟩, le, s⟩ := h.exists_parent
  Parent.isCut ⟨⟨t.chains, ⟨fun i p m => t.sharp.1 i p (l.good i m), fun i p m => t.sharp.2 i p (l.good i m)⟩, t.bounded, t.one_le, fun m => t.clean (l.good _ m),
    .zero, t.cvx.mono l.good⟩, a.le l, b, w.le l⟩ (s.le l) h.bounded le

theorem narrow (b : Bounded R Q') (l : ∀ i, Q' i ≤ Q i) : 𝒯.IsCut c Q' x := let ⟨_, _, _, k, le, s⟩ := h.exists_parent; k.isCut s b fun i => (l i).trans (le i)

theorem widen (full : 𝒯.Vertical fun _ => majorant) (b : Bounded R Q') : 𝒯.IsCut c Q' x := by
  obtain ⟨y, K, W, k, -, s⟩ := h.exists_parent
  obtain ⟨M, hM, -, cv⟩ := k.timely.exists_convex_mul_add_ages (rough_tentFunction b) (by bounded) fun _ => adelicTentFunction_nonneg _
  obtain ⟨B, hB, le⟩ := cv.exists_le
  exact Parent.isCut ⟨k.1, k.2, b, ((cv.good_of_vertical .zero (.trans (.of_le_mul hB (by simpa using le)) full)).add (k.good.const_mul hM)).congr
    fun _ _ _ => by ring⟩ s b fun _ => le_rfl

theorem sub (s : 𝒯.Slim U) : 𝒯.IsCut c Q fun i p => x i p - U i p :=
  let ⟨_, _, _, k, l, s'⟩ := h.exists_parent; k.isCut ((s'.add s).congr fun _ _ _ => by ring) h.bounded l

theorem smul {g : ι → GL (Fin n) 𝔸} (b : Bounded R B) (f : ∀ i, Framed (𝒯.levels c i) (B i) (g i)) (b' : Bounded R Q')
    (l : ∀ i, n ^ 2 * B i ^ 2 * (Q' i + 1) ≤ Q i) : 𝒯.IsCut (fun i p => (g i)⁻¹ • c i p) Q' fun i p => x i p - (c i p).G (g i • Chain.origin n) := by
  classical
  obtain ⟨y, K, W, ⟨t, good, hW, wide⟩, le, s⟩ := h.exists_parent
  have z (i) : 0 ∉ 𝒯.levels c i := (·.1 rfl)
  have size := h.chains.size (bounded_gauge b z f (Chain.origin n))
  choose d lev small den using fun i => (f i).den
  have aw {i p} (m : p ∈ 𝒯.good i) : d i ∈ away (c i p) := ⟨(lev i).1, (lev i).2 p m⟩
  have level : 𝒯.IsLevel c d := ⟨b.of_nonneg (by simp) small, lev⟩
  have key {i p} (m : p ∈ 𝒯.good i) := ages_smul (den i) (h.sharp.pos i p m).choose_spec (aw m) (t.clean m) (Q' i)
  have := t.bounded
  obtain ⟨M, hM, -, bound⟩ := (rough_tentFunction (𝒯 := 𝒯) (c := c) b').bound
  have one : 𝒯.Rough c W fun i v => adelicTentFunction (Q' i) ((d i : ℚ)⁻¹ • (g i)⁻¹.1 *ᵥ v) := by
    refine Lip.rough ⟨_, fun i => n ^ 2 * B i ^ 2, isLevel_one, huge (by bounded), fun i ε u v k => ?_⟩ hM (fun _ _ => bound ..) fun i v ne => ?_
    · have a : (1 : ℝ) ≤ d i := Nat.one_le_cast_iff_ne_zero.2 (lev i).1
      dsimp only; grw [adelicTentFunction, adelicTentFunction, abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, abs_norm_sub_norm_le, ← k.symm.le, ← map_sub, ← map_sub, ← smul_sub,
        ← Matrix.mulVec_sub, ← norm_frame_le (d := 1) (framed_inv (f i)) (by simpa using a.trans (small i)), map_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul,
        Nat.cast_one, one_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using Nat.cast_inv_le_one _)
    grw [← le, ← l, ← (rough_tentFunction (𝒯 := 𝒯) (c := c) b').support ne, ← norm_frame_le (f i) (small i), Matrix.mulVec_smul, FormsAsCovers.Tube.mulVec_inv,
      smul_inv_smul₀ (by simpa using (lev i).1)]
  have two : Lip 𝒯 c fun i v => if (𝒯.good i).Nonempty ∧ finite ((d i : ℚ)⁻¹ • (g i)⁻¹.1 *ᵥ v) ∈ lattice (Fin n) 1 then 1 else 0 :=
    ⟨_, _, isLevel_mul level level, huge (.const 0), fun i ε u v k => by
      dsimp only; rw [if_congr (and_congr_right fun ⟨_, m⟩ => (key m).2 k) rfl rfl, sub_self]; simp⟩
  refine Parent.isCut (y := fun i p => y i p - (c i p).G (g i • Chain.origin n)) (K := fun i => big (n ^ 2 * B i ^ 2) * K i)
    ⟨⟨h.chains.smul b z f, ⟨by simpa using h.sharp.1, by simpa using h.sharp.2⟩, by bounded, fun i => one_le_mul_of_one_le_of_one_le (one_le_big _) (t.one_le i),
      fun {i p} m => ((t.clean m).mono ?_ le_rfl).smul (h.sharp.pos i p m).choose_spec ⟨(f i).real, _, aw m, small i, den i⟩, .zero,
      (t.cvx.add (.of_convex (fun i => .of_unit (h.chains.unit i _)) size)).congr fun _ _ _ => by ring⟩, good.sub (Actual.unit (h.chains.unit · _) size).good, b',
      (t.good_ages_of_tentFunction (.sub .zero good) hW wide ((one.mul two fun _ _ => by split_ifs <;> simp).mono (by simp))).congr fun i p m => ?_⟩ (by simpa) b' fun _ => le_rfl
  · rw [mul_inv, ← mul_assoc]; exact mul_le_of_le_one_left (inv_pos.2 (t.pos i)).le (mul_inv_le_one_of_le₀ (le_big _) (big_pos _).le)
  simpa only [show (𝒯.good i).Nonempty from ⟨p, m⟩, true_and] using (key m).1

end Theory.IsCut
end GaussianTensorProducts
