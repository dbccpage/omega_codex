import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.TermFunctionals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.EventualStepPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.LastClausesDefs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.AssembledFrameData
open Filter Topology Choices Summit.Near Summit.Near.Top
open Grand.Limit (IsConvex majorant)
open Prime.Rays (IsLow Rank)
open Prime.Strong (Gauges Spreads)
open Robustness.Covers (Cvx)
attribute [local instance] Prime.Settled.field
variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas} {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η}
  {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} {P : 𝔅.Placing δ m} {S : C.Shared 𝔸} {s : ℚ} {w : Prime.Weight C.Λ}

set_option maxHeartbeats 3200000 in
theorem Internal.hasTerms (ℓ : Likeness C H s (Prime.Rays.Rows (C.dim + 1) 2)) {Ψ U} {z W : Deg H} {Good ν most} {b h r c : ℝ}
    (gauges : Gauges S s a Ψ U z W ℓ.K Good δ.K ⌈m⌉₊ ν most ℓ.ε { P.terms s with a := b }) (good : ℓ.Good = Good ℓ.β (3 * δ.K * (π.k * δ.E / c)))
    (rank : ∀ ⦃p h Φ g 𝕋 ρ⦄ ⦃R : ℕ → Deg H⦄ (am : ∀ m, Transport.IsAmple (C.top.self.all.rich H) (R m)), ℓ.Good p h Φ g 𝕋 ρ → (h + Φ ·) = R →
      Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun m => Robustness.Values.stage (𝕋 m) (am m) (Prime.Rays.bare C.top.self H)) δ.K ρ)
    (eq : z.1 = C.fast ∘ C.place 0 ∧ W.1 = (C.bandData.B s ∘ C.place 0)⁺) (share : (2 ^ π.Δ.i / π.q : ℝ) = h) (plus : IsPlus U ∧ IsPlus (Q 1 ∘ C.place 1 - r • U))
    (large : 4 ≤ h * r ∧ 4 ≤ h * ν ∧ 0 < ν ∧ 0 < δ.K) (small : |3 * δ.K * (π.k * δ.E / c)| ≤ most ∧ ℓ.ε ≤ (size + 2 : ℝ)⁻¹ ∧ b ≤ (P.terms s).a) :
    ℓ.HasTerms P S w (C.dim + 3) c Ψ := by
  intro rows shared count apart _ _ _ _ x _ D _
  refine .of_forall fun n i => ?_
  obtain ⟨N, -, eN, -⟩ := F.rational n
  have ν0 : (0 : ℝ) < ν := mod_cast large.2.2.1
  have K0 : (0 : ℝ) < δ.K := mod_cast large.2.2.2
  have N0 := (F.pos n).1
  obtain ⟨step, flat, e, sum, own, rest, am, γ, γ0, eff⟩ : ∃ step flat e : Deg H, flat + e = step ∧ 2 ^ π.Δ.i • (F.frame.deg (Products.Steps.tick .one π.q 1) n + (P.place x.toSpot).e n) = step ∧
      IsPlus (flat.1 - ((4 : ℝ) • U + (4 * (F.N n / ν)) • C.farPoints 1 + (0 : ℝ) • (C.nearLine 1 ⊔ 0))) ∧ Transport.IsAmple (C.top.self.all.rich H) e ∧ ∃ γ > (0 : ℝ), γ • H.1 ≤ e.1 := by
    obtain ⟨γ, k⟩ := P.strict x.toSpot
    refine ⟨_, _, _, (nsmul_add ..).symm, rfl, F.plus_step share plus ⟨large.1, by grw [large.2.1]; exact le_of_eq (by field_simp),
      mul_nonneg (by rw [← share]; positivity) (F.pos n).2.1.le⟩, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ⟨Transport.IsAmple.smul (A := C.top.self.all.rich H) ((P.place x.toSpot).ample n) (by positivity), (2 ^ π.Δ.i : ℕ) * γ (F.L n), mul_pos (by positivity) (k n).1,
      (mul_smul ..).trans_le (smul_le_smul_of_nonneg_left (k n).2 (Nat.cast_nonneg _))⟩
  have parts (p) : 0 ≤ (N / ν : ℝ) * C.farPoints 1 p ∧ (N / ν : ℝ) * C.farPoints 1 p + γ * H.1 p ≤ step.1 p := by
    have a := rest.2 p; have b := plus.1.2 p; have c := mul_nonneg (div_pos N0 ν0).le ((plus_far C 1).2 p); have d := eff p
    rw [← sum, ← eN]; simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a b d ⊢; exact ⟨c, by linarith only [a, b, c, d]⟩
  have H0 (p) := mul_nonneg γ0.le (F.frame.big.nonneg p)
  have cv : Cvx flat := (rest.1.add (((plus.1.smul zero_le_four).add ((plus_far C 1).smul (show 0 ≤ 4 * (F.N n / ν) by positivity))).1)).congr fun _ => by dsimp; ring
  have ample : Transport.IsAmple (C.top.self.all.rich H) step := sum ▸ add_comm e flat ▸ am.add cv
  obtain ⟨base, suits, more, L, gauges⟩ := gauges N (Rat.cast_pos.1 (eN ▸ N0)) ample ⟨γ, γ0, fun p => (le_add_of_nonneg_left (parts p).1).trans (parts p).2⟩
    ((rest.1.add (show IsConvex e.1 from am.nef)).congr fun _ => by rw [← sum, ← eN]; dsimp; ring) (fun p => (le_add_of_nonneg_right (H0 p)).trans (parts p).2) i
  refine ⟨z, W, base, eq, suits, more, ?_⟩
  rintro t ⟨rfl, -, -, rfl, depth⟩
  have same : t.aim.Θ.z = z ∧ t.aim.Θ.W = W := ⟨Subtype.ext (t.aimed.unit.trans eq.1.symm), Subtype.ext (t.aimed.supportCondition.trans eq.2.symm)⟩
  have axes : t.aim.Θ.𝔹.h = step := ((congrArg (·.h) t.aim.axes).trans t.aim.𝔸.deg).trans own
  have on := t.aim.Θ.on
  rw [same.1, same.2, axes, depth] at on
  have low : IsLow step (-P.o x.toSpot t.n + ⌈m⌉₊ • step) (2 * ⌈m⌉₊) := by
    obtain ⟨_, _, _, -, -, -, k⟩ := (P.places x.toSpot).twist
    have dom : Robustness.Covers.In m step (P.o x.toSpot t.n) := own ▸ (k t.n).2.2
    have w := (Cvx.of (a := step) ample.nef).smul (sub_nonneg.2 (Nat.le_ceil m))
    have le (p) := abs_le.1 ((own ▸ P.bounded x.toSpot t.n p).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil m) ((add_nonneg (parts p).1 (H0 p)).trans (parts p).2)))
    refine ⟨⟨(w.add dom.2).congr, (w.add dom.1).congr⟩, fun p => ?_, fun p => ?_⟩ <;>
      simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply] <;>
      simp only [nsmul_eq_mul, smul_eq_mul] <;> linarith only [le p]
  obtain ⟨rows, l, few, thin, gauges⟩ := gauges (l := F.N t.n ^ (C.factorParameters a (some 1)).lines.length * t.l) on ℓ.nef.2.2 (NeZero.pos _) (t.aim.Θ.le.1.trans t.aim.Θ.le.2) t.aim.Θ.cvx
    t.aimed.above.1 low (by rw [← eN, ← same.1]; exact t.aimed.low _)
  obtain ⟨p, gauging, ranks, meters⟩ := gauges _ small.1
  rw [mul_div_right_comm, mul_div_cancel_left₀ _ (by positivity)] at meters
  rw [mul_div_cancel_left₀ _ (by positivity), ← eN] at gauging
  have ray : (fun m => (δ.N * (ℓ.β * (m + 1))) • t.aim.Θ.Φ) = (t.aim.Θ.D.h · - t.aim.Θ.𝔹.h) := funext fun m => eq_sub_of_add_eq' ((congrArg (· + _) axes).trans (on.degree m).symm)
  rw [ray, ← axes, ← good] at meters
  rw [← axes] at few
  refine ⟨L, fun 𝕋 _ τ => Spreads ℓ.Good (fun _ => ℓ.K l) (fun m => ℓ.β * (m + 1)) δ.K ℓ.ε t.aim.Θ.𝔹.h (t.aim.Θ.D.h · - t.aim.Θ.𝔹.h) rows 𝕋 (τ (-1)) ∧ p 𝕋 (τ (-1)),
    fun _ O => meters _ small.2.1 O, fun u ours _ each => ?_⟩
  choose μ is each using each
  simp only [is] at each
  refine ⟨⟨_, ours, rows, l, depth.le, few, .of_forall fun m => ⟨thin m, ?_⟩, fun c O => ⟨(each c O).1, ?_⟩⟩,
    (gauging ours rfl rfl depth.symm same fun c => (each c _).2).mono small.2.2⟩
  · exact (Cvx.add (show Cvx ((δ.K : ℝ)⁻¹ • t.aim.Θ.D.h m + (ℓ.β * (m + 1)) • ℓ.K l) from ((thin m).dom rfl).1)
      ((Cvx.of (a := t.aim.Θ.D.h m) (t.aim.Θ.D.ample m).nef).smul (sub_nonneg.2 δ.K.cast_inv_le_one))).congr
  rintro _ (rfl | ⟨_, k⟩)
  exacts [ranks _ _ (each c O).2, rank _ k (funext fun _ => add_sub_cancel ..)]

end FormsAsCovers.Summit.Main.AssembledFrameData
