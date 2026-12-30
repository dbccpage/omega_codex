import Gln.GaussianModel.RankTwo.SignComparison.Places.Covers
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.FrobeniusCongruence

namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Integers Maass Arithmetic Arithmetic.Values RankTwoForms.Square Filter Topology
open Real (exp)

variable {L : Lin} [World L] [Sheaves L] [GaussianFoundations.Places L] {Θ : Integers.Theta L} (C : Closure Θ) {ι I : Type} [Finite ι] {Z : Flow} {B : L.Sub ι} {ε : ℝ}
  {𝒰 : Ultrafilter I} {x : I → PrimePlace L}

noncomputable def frob (x : PrimePlace L) : C.G :=
  Classical.epsilon fun g => ∀ (ι : Type) [Finite ι] (B : L.Sub ι), C.field B → val x.2 (C.move x.1.leg.log g B) = val x.2 B

theorem val_frob [Nonempty Θ.Over] :
    ∀ᶠ x in likely Θ.primes, ∀ (ι : Type) [Finite ι] (B : L.Sub ι), C.field B → val x.2 (C.move x.1.leg.log (frob C x) B) = val x.2 B :=
  (ThetaPeriods.period Θ).mono fun x h => by
    obtain ⟨g, e⟩ := C.gal.conjugate_point (C.act x.1.leg.log) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (point x.2) (point x.2) fun ι _ B m => by
      rw [C.act_base _ m]; exact (h ι B m).symm
    exact Classical.epsilon_spec (p := fun g => ∀ (ι : Type) [Finite ι] (B : L.Sub ι), C.field B → val x.2 (C.move x.1.leg.log g B) = val x.2 B)
      ⟨g, fun _ _ _ m => (e m).symm⟩

variable (𝒰 x) in
structure Cancels (g : C.G) : Prop where
  fine : Tendsto x 𝒰 (most Θ.primes)
  out : Tendsto (fun i => frob C (x i)) 𝒰 (𝓝 g)

theorem exists_cancels (fine : Tendsto x 𝒰 (most Θ.primes)) : ∃ g, Cancels C 𝒰 x g := ⟨_, fine, (𝒰.map fun i => frob C (x i)).le_nhds_lim⟩

variable [Large L] [Nonempty Θ.Over] {C} {g : C.G} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Reciprocity]

theorem crossing_base (b : Θ.field B) (e : 0 < ε) :
    ∃ h > 0, ∀ s : Posn, ∀ᶠ x in most Θ.primes, locDist x.2 (exp s.1 * h * Q.unit x) (Θ.tr s B) (Θ.tr (s + x.1.frob) B) < ε := by
  obtain ⟨h, l, (pos : 0 < h)⟩ := (((tendsto_taylor_tr Q b).eventually_lt_const (half_pos e)).and self_mem_nhdsWithin).exists
  refine ⟨h, pos, fun s => ?_⟩
  have p := mul_pos s.1.exp_pos pos
  have add (s t) : Θ.tr t (Θ.tr s B) = Θ.tr (s + t) B := Θ.cover.act.apply_apply _ _ b
  have mem s : Θ.field (Θ.tr s B) := Θ.cover.act.mem _ b
  have := Reciprocity.taylor_scale (Q := Q) s s 0 ⟨IsRat.isFn (.tr b) le_rfl, mem⟩ ⟨IsRat.isFn (.const b) le_rfl, fun _ => b⟩ pos
  rw [add_sub_cancel_right] at this
  rw [← this, show Square.scale Θ s s (Θ.tr · B) = (Θ.tr · (Θ.tr s B)) from funext fun t => by rw [Square.scale, add, add, add_sub_cancel_right, add_comm]] at l
  filter_upwards [(tendsto_taylor Q (.tr (mem s)) (.const (X := Θ.tr s B) trivial) p).eventually_lt_const l, eventually_regular Q] with x l r
  rw [r.2.2.locDist_eq (mul_pos p r.1), dist_comm, dist_eq_two_mul_excess, ← add, Spec.rk_eq, Spec.rk_eq, (Θ.tr _).rk_eq (mem s)]
  linarith

theorem Cancels.crossing (c : Cancels C 𝒰 x g) (b : C.field B) (e : 0 < ε) :
    ∃ h > 0, ∀ s, ∀ᶠ i in 𝒰, locDist (x i).2 (exp s.1 * h * Q.unit (x i)) (C.move s 1 B) (C.move (x i).1.leg.log g (C.move s 1 B)) ≤ ε := by
  obtain ⟨Z, N, π, sub, b⟩ := exists_cover C b
  have e' : 0 < ε / 4 := by positivity
  obtain ⟨δ, d, n, pos, κ, _, A, a, norm⟩ := N.exists_norm b e'
  obtain ⟨h, p, base⟩ := crossing_base Q a d
  refine ⟨h / n, div_pos p pos, fun s => ?_⟩
  have res t g : ∃ z, N.posn z = posn t ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N.act z X = C.move t g X :=
    let ⟨τ, e, h⟩ := sub.lift t.2.2; ⟨N.leg t * π g * τ, by simp [sub.position_pi_eq_zero, e], (h t g · rfl)⟩
  obtain ⟨z, hz, eq⟩ := res s 1
  have m := N.act.mem z b
  filter_upwards [c.fine.eventually ((base (posn s)).and (most_le_likely ((N.dist_period m e').and (val_frob C)))),
    Metric.tendsto_nhds.1 (((C.gal.continuous (sub.le m)).tendsto g).comp c.out) _ e'] with i ⟨k, defect, per⟩ near
  obtain ⟨u, hu, act⟩ := res (x i).1.leg.log (frob C (x i))
  replace per : u ∈ N.act.periods (x i).2 := fun ι _ X m => (congrArg _ (act m)).trans (per ι X (sub.le m))
  replace near : dist (N.act (z * u) B) (C.move (x i).1.leg.log g (N.act z B)) < ε / 4 := by
    rw [N.act.mul_apply _ _ b, act m]; exact ((C.act _).dist_eq (C.gal.mem _ (sub.le m)) (C.gal.mem _ (sub.le m))).trans_lt near
  obtain ⟨w, w0, l⟩ := norm (x i).2 z (z * u) (exp s.1 * (h / n) * Q.unit (x i)) (mul_nonneg (by positivity) (Crossings.unit_nonneg _)) (by
    rw [N.apply_eq_tr _ a, N.apply_eq_tr _ a, N.toLogPosition_mul, hz, hu, show n * (exp s.1 * (h / n) * Q.unit (x i)) = exp s.1 * h * Q.unit (x i) by field_simp]
    exact k)
  have h₁ := defect 1 (fun _ _ _ m => by rw [N.act.one_apply m]) (z⁻¹ * (w * z)) (by simp [w0])
  have h₂ := (le_locDist ..).trans l
  rw [← eq b]
  refine (locDist_le_add _ _ _ _ (N.act z B) (N.act (w * (z * u)) B)).trans ?_
  have h₃ := dist_triangle_left (C.move (x i).1.leg.log g (N.act z B)) (N.act (w * z * u) B) (N.act (z * u) B)
  rw [mul_one, N.act.apply_apply _ _ b, mul_inv_cancel_left] at h₁
  rw [← mul_assoc w] at h₂ l ⊢
  rw [N.act.val_mul per b] at h₂
  rw [N.act.dist_mul b b] at h₃
  rw [dist_self]; linarith

end RankTwoForms.Same.Places
