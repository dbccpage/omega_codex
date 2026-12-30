import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.GenericRowBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfDensities

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Strong
open Products.Generic (Site)
open FormsAsCovers.Tests.Mods (row)

theorem Products.Generic.Site.Rounds.row_le {P ι κ : Type} [Divisors P] {d} {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {W : Lat.Stage F} {S : Site W} {o : κ → _} {T x n Q k s}
    (r : S.Rounds o T x n Q) (le : ∀ᶠ i in atTop, xs ⊤ ((S.add (o k)).space (T k) n i) ≤ s * S.unit n i) :
    ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.add (o k)).far i) n) ≤ (s + 4 * x) * S.unit n i := by
  obtain ⟨-, π, near⟩ := r
  filter_upwards [le, (near k).1 1 one_pos 1 one_pos, (near k).2] with i le a b
  have c : _ ≤ Transport.Frame.irreg Q _ + (QuaternionForms.Rk ⊤ (π.app _).hom.range).toReal := le_of_abs_le (Products.Rough.Remote.abs_chi_sub π (F.deg ((S.add (o k)).far i) n))
  change _ - xs ⊤ _ ≤ _ at c
  have e := (abs_le.1 (Transport.Frame.abs_chi_le (X := Q) (a := F.deg ((S.add (o k)).far i) n))).1
  simp only [Transport.Frame.irreg, Nat.cast_one, one_mul] at a c e
  linarith only [le, a, b, c, e, relLength_triangle₂ ⊤ ((S.add (o k)).space (T k) n i) (π.app _).hom.ker,
    show 0 ≤ xs (π.app _).hom.ker ((S.add (o k)).space (T k) n i) from ENNReal.toReal_nonneg, (QuaternionForms.Rk ⊤ (π.app (F.deg ((S.add (o k)).far i) n)).hom.range).toReal_nonneg]

namespace Main.Choices
open Fibres (polars polars_mem Lifting)
open Real (exp)
variable {G : Given} (C : Choices G)

theorem convex_legs : IsConvex (C.fast ∘ C.place 0) ∧ IsConvex (C.slow ∘ C.place 0) :=
  have k := Summit.Cover.convex_legs (n := Graph.base G.n) ((C.lifting_place 0).family C.family).dets; ⟨k.1, k.2.1⟩

theorem convex_points (i) : IsConvex ((fun q => (C.side i (C.down q)).1.2) ⊔ 0) ∧ IsConvex ((fun q => (C.side i (C.down q)).2) ⊔ 0) ∧ IsConvex (C.nearLine i ⊔ 0) := by
  have u := ((C.lifting_side i).andThen C.lifting_down).unit
  refine ⟨?_, ?_, ?_⟩ <;> refine Divisors.sup_mem (Divisors.unit_mem ?_) IsConvex.zero
  exacts [u _ C.unit_far, u _ Lifting.unit_snd, match i with | 0 => (Lifting.toLine C.two.line).unit _ Lifting.unit_snd | 1 => Lifting.unit_snd]

variable {C} in
theorem Frame.hasLongBase_frame {Q H} (F : C.Frame Q H) {b : Deg H} (eb : b.1 = C.poles) : HasLongBase F.frame b := fun q all => by
  obtain ⟨γ, pos, e⟩ := F.early
  filter_upwards [F.lim.eventually (show ∀ᶠ x : ℕ × ℝ in atTop.curry atTop, q (γ x.1) (x.2 / γ x.1) from
    eventually_curry_iff.2 (.of_forall fun L => (tendsto_id.atTop_div_const (pos L)).eventually (all _ (pos L)))), F.between.1.eventually_le_const one_pos] with n k le
  have c0 := pos (F.L n); obtain ⟨N0, N1, -⟩ := F.pos n
  have nb : b ∈ (C.top.self.all.rich H).nef := show IsConvex b.1 from eb ▸ (C.lifting_place 0).pulls C.convex_poles
  refine ⟨_, _, k, c0, add_mem (by exact H.2) ((C.top.self.all.rich H).nef.smul_mem (div_pos N0 c0).le nb), ?_⟩
  have rest := Products.Lat.Frame.convex_sub (F := F.frame) (g := Dir.fast.by 1 + Dir.slow.by 1 + Dir.rest.by 1) (e := 1) (s := 1) (t := 1) (fun i => by cases i <;> simp [Dir.by]) n
  change IsConvex (F.frame.deg 1 n - γ (F.L n) • (Tests.Space.polar H + (F.N n / γ (F.L n)) • b)).1
  refine Eq.subst (motive := IsConvex) ?_ (Divisors.add_mem (Divisors.add_mem rest (Divisors.add_mem (F.pad.isConvex (F.L n)).1 (Divisors.smul_mem N0.le (F.pad.isConvex (F.L n)).2)))
    (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 (((div_le_one N1).1 le).trans (le_legUnit N1.le))) C.convex_legs.1) (Divisors.smul_mem
      (sub_nonneg.2 (le_mul_of_one_le_left N0.le (one_le_mul_of_one_le_of_one_le legUnit_mem.1 (Nat.one_le_cast.2 (Nat.ceil_pos.2 (Real.exp_pos (F.L n / 9))))))) C.convex_legs.2)))
  simp only [Lat.Frame.deg_add, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, F.fast, F.slow, F.rest, eb, e, NNRat.cast_one,
    show C.poles = C.fast ∘ C.place 0 + C.slow ∘ C.place 0 from congrArg (· ∘ C.place 0) C.poles_add, show (Tests.Space.polar H).1 = H.1 from rfl, Function.comp_apply]
  match_scalars <;> field_simp <;> ring

variable [C.HasGrids] (a : Fin 2 → signs)

theorem mem_densities {k : Option (Fin 2)} {j H} {h : Deg H} {w x y K t : ℝ} {σ} (x0 : 0 < x) (y0 : 0 < y) (K0 : 0 < K) (legs : IsConvex (h.1 - (x • C.fast ∘ C.place 0 + y • C.slow ∘ C.place 0)))
    (lines : ∀ i, k.getD i = i → IsConvex (h.1 - K • C.farPoints i)) (le : |w| ≤ x * Grand.fdeg G.n * y * K ^ (C.factorParameters a k).lines.length / 4) (slab : |GaussianFoundations.Flow.pos _ σ| ≤ t) :
    w • (LinearMap.proj σ ∘ₗ C.density a k j H) ∈ C.densities a k j t H h := by
  have deg : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  have dom {u} (c : IsConvex u) (l : IsConvex (h.1 - u)) : (convex C.Top).Dominates h.1 u := ⟨Set.mem_of_eq_of_mem (by abel) (Divisors.add_mem l (Divisors.add_mem c c)), l⟩
  have base {s t : ℝ} (u : s ≤ x) (v : t ≤ y) : IsConvex (h.1 - (s • C.fast ∘ C.place 0 + t • C.slow ∘ C.place 0)) := Eq.subst (motive := IsConvex) (by module)
    (Divisors.add_mem legs (Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 u) C.convex_legs.1) (Divisors.smul_mem (sub_nonneg.2 v) C.convex_legs.2)))
  obtain ⟨⟨A, A0, A1⟩, B, B0, B1⟩ := And.intro (exists_rat_btwn (half_lt_self (mul_pos x0 deg))) (exists_rat_btwn (half_lt_self y0))
  have pA : (0 : ℝ) < A := lt_trans (by positivity) A0; have pB : (0 : ℝ) < B := lt_trans (by positivity) B0
  have same (q) : (C.pr (C.place (k.getD 0) q)).det = (C.pr (C.place 0 q)).det := congrArg (·.1) ((C.twin (C.down q)).base _ 0)
  refine ⟨_, σ, ⟨A, mod_cast pA, B, mod_cast pB, K, K0, ?_, ?_, fun υ m => ?_, ?_⟩, slab, rfl⟩
  · convert dom (Divisors.smul_mem (div_pos pA deg).le C.convex_legs.1) (by simpa only [zero_smul, add_zero] using base ((div_le_iff₀ deg).2 A1.le) (t := 0) (by positivity)) using 1
    funext q; rw [Pi.smul_apply, ((FilterPositions.towerLevels C (k.getD 0)).X j).orders.fast]
    simp [same, show Grand.fdeg (Graph.base G.n) = Grand.fdeg G.n from rfl, field]
  · convert dom (Divisors.smul_mem pB.le C.convex_legs.2) (by simpa only [zero_smul, zero_add] using base (s := 0) (by positivity) B1.le) using 2
    exact funext fun q => congrArg (·.mirror.z) (same q)
  · obtain ⟨i, mem, c, l⟩ : ∃ i, k.getD i = i ∧ IsConvex (υ ⊔ 0) ∧ IsConvex (C.farPoints i - υ ⊔ 0) := by
      have x (i) (e : k.getD i = i) : ∀ υ ∈ [fun q => (C.side i (C.down q)).1.2, fun q => (C.side i (C.down q)).2], ∃ i, k.getD i = i ∧ IsConvex (υ ⊔ 0) ∧ IsConvex (C.farPoints i - υ ⊔ 0) :=
        have ⟨u, v, _⟩ := C.convex_points i
        List.forall_mem_cons.2 ⟨⟨i, e, u, v.congr fun _ => by simp [farPoints]⟩, List.forall_mem_singleton.2 ⟨i, e, v, u.congr fun _ => by simp [farPoints]⟩⟩
      obtain _ | i := k
      swap
      · exact x i rfl υ m
      obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ := m
      exacts [x 0 rfl _ (.head _), x 1 rfl _ (.head _), x 0 rfl _ (.tail _ (.head _)), x 1 rfl _ (.tail _ (.head _))]
    exact dom (Divisors.smul_mem K0.le c) (Eq.subst (motive := IsConvex) (by module) (Divisors.add_mem (lines i mem) (Divisors.smul_mem K0.le l)))
  grw [le, ← A0, ← B0]; linarith only

variable {C} in
omit [C.HasGrids] in
theorem Frame.has_sides {Q H} (F : C.Frame Q H) {k : Option (Fin 2)} {t : ℚ≥0} {p : Point} (t0 : 0 < t) (large : ∀ i, k.getD i = i → t ≤ p (![.two, .one] i)) (n) :
    IsConvex ((F.frame.deg p n).1 - C.onSides ((t : ℝ) • Q ·) k) ∧ ∀ i, k.getD i = i → IsConvex (Q i) → IsConvex ((F.frame.deg p n).1 - (t * F.N n) • C.farPoints i) := by
  have pos : (0 : ℝ) < t := mod_cast t0
  have side (n i) : (F.frame.deg (Dir.by (![.two, .one] i) t) n).1 = (t : ℝ) • (Q i ∘ C.place i + (F.N n • C.farPoints i + F.N' n • (C.nearLine i ⊔ 0))) := by
    rw [Lat.Frame.deg_by]; exact congrArg ((t : ℝ) • ·) (match i with | 0 => F.two n | 1 => F.one n)
  have inside {g : Point} (l : g ≤ p) (n) : IsConvex ((F.frame.deg p n).1 - (F.frame.deg g n).1) :=
    one_smul ℝ (F.frame.deg p n) ▸ (dom_deg (Y := C.top.self) (K := 1) (by simpa using! l) n).2
  have one {i} (m : k.getD i = i) : Dir.by (![.two, .one] i) t ≤ p := fun x => by
    by_cases e : x = ![.two, .one] i <;> simp [Dir.by, e, large i m]
  have trans {u v w : C.Top → ℝ} (x : IsConvex (u - v)) (y : IsConvex (v - w)) : IsConvex (u - w) := sub_add_sub_cancel u v w ▸ Divisors.add_mem x y
  have has (n) : IsConvex ((F.frame.deg p n).1 - C.onSides ((t : ℝ) • Q ·) k) := by
    have own (i) : IsConvex ((F.frame.deg (Dir.by (![.two, .one] i) t) n).1 - (t : ℝ) • Q i ∘ C.place i) := by
      rw [side, smul_add, add_sub_cancel_left]
      exact ((((C.convex_points i).1.add (C.convex_points i).2.1).const_mul (F.pos n).1.le).add ((C.convex_points i).2.2.const_mul (F.pos n).2.1.le)).const_mul pos.le
    obtain _ | i := k
    swap
    · exact trans (inside (one rfl) n) (own i)
    refine trans (inside (g := Dir.two.by t + Dir.one.by t) (fun x => ?_) n) ?_
    · cases x <;> simp [Dir.by]; exacts [large 1 rfl, large 0 rfl]
    rw [Lat.Frame.deg_add, Submodule.coe_add, onSides, add_sub_add_comm]; exact Divisors.add_mem (own 0) (own 1)
  exact ⟨has n, fun i mem c => trans (inside (one mem) n) (Eq.subst (motive := IsConvex) (by rw [side]; module)
    (Divisors.smul_mem pos.le (Divisors.add_mem ((C.lifting_place i).pulls c) (Divisors.smul_mem (F.pos n).2.1.le (C.convex_points i).2.2))))⟩

set_option maxHeartbeats 1000000 in
theorem exists_solution_le (k : Option (Fin 2)) (y : ℝ) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) {K : ℝ} (K0 : 0 ≤ K) : ∃ c ≥ 0, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) (j) {e o p : Point}, (∀ i, e i ≤ K * p i) → (∀ i, o i ≤ K * p i) →
    (∀ i, k.getD i = i → t ≤ p (![.two, .one] i)) → ∀ κ > 0, ∀ μ, ∀ ε > 0, ∀ᶠ n in F.frame.𝒰, ∀ ⦃E s⦄, Transport.IsThick E → Rough.IsTame (F.frame.deg 1 n) κ (μ * W.unit n) E →
      (∀ m ≤ C.dim, ∀ᶠ i in atTop, row E (F.frame.deg ((S.add (o + m • p)).far i) n) ≤ s * S.unit n i) →
        ∀ σ, |GaussianFoundations.Flow.pos _ σ| ≤ y → |F.solution a (S.add e) k j n E σ| ≤ c * s + ε := by
  have pos : (0 : ℝ) < t := mod_cast t0
  have deg : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  obtain ⟨c, c0, strong⟩ := C.exists_strong a k y (K := (t : ℝ)⁻¹) ((one_le_inv₀ pos).2 (mod_cast t1))
  have := Transport.cost_twist_constant_pos C.dim (2 * K)
  refine ⟨4 / t ^ (C.factorParameters a k).lines.length * (c * Transport.cost C.dim (2 * K) * (C.dim + 1) ^ 3), by positivity, fun Q exceeds => ?_⟩
  filter_upwards [strong ((t : ℝ) • Q ·) (by simpa only [inv_smul_smul₀ pos.ne'] using exceeds),
    polars_mem (Tests.Space.mem_div (Y := convex C.Top) ((C.lifting_place 0).pulls C.convex_poles))] with H norm mem F W S j e o p de near large κ κ0 μ ε ε0
  have trans {u v w : C.Top → ℝ} (x : IsConvex (u - v)) (y : IsConvex (v - w)) : IsConvex (u - w) := sub_add_sub_cancel u v w ▸ Divisors.add_mem x y
  have has (n) := (F.has_sides t0 large n).1
  filter_upwards [(norm F.frame.big j (b := ⟨_, mem⟩) rfl).eventually_le S c0 (grows_values H) (F.hasLongBase_frame rfl) K0 de near has κ0
    (ε := t ^ (C.factorParameters a k).lines.length / 4 * ε) (by positivity) μ] with n le E s thick tame rows σ slab
  have u0 := W.pos n; have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  obtain ⟨N0, N1, -⟩ := F.pos n
  have w0 : 0 < (t : ℝ) ^ (C.factorParameters a k).lines.length / 4 * W.unit n := by positivity
  replace le := le thick tame rows ((t ^ (C.factorParameters a k).lines.length / 4 * W.unit n * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length)) • (LinearMap.proj σ ∘ₗ C.density a k j H)) fun i => by
    have nef (g) := nef_deg (F := F.frame) (Y := W.Y n) g n
    have legs : IsConvex ((stretch S p n i).1 - (F.frame.deg p n).1) :=
      show stretch S p n i - F.frame.deg p n ∈ ((W.Y n).all.rich H).nef from Set.mem_of_eq_of_mem (by unfold stretch; abel) (add_mem (nsmul_mem (nef (S.L.up 1)) (2 ^ i)) (nsmul_mem (nef (Dir.slow.by 1)) (2 ^ i)))
    rw [smul_smul]
    refine C.mem_densities a (x := 2 ^ i * S.L.f * (legUnit * F.N' n)) (y := 2 ^ i * (legUnit * ⌈exp (F.L n / 9)⌉₊) * F.N n) (K := t * F.N n) (by positivity) (by positivity) (by positivity) ?_
      (fun i mem => trans legs ((F.has_sides t0 large n).2 i mem (exceeds i mem).choose_spec.convex)) ?_ slab
    · refine Eq.subst (motive := IsConvex) (a := (F.frame.deg p n).1) ?_ (nef p)
      simp only [stretch, Leg.up, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_smul_of_tower, F.fast, F.slow]
      push_cast; module
    grw [Frame.area, abs_of_pos (by positivity), mul_pow, show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
    exact le_of_eq (by field_simp)
  rw [mul_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos w0] at le
  exact le_of_mul_le_mul_left (le.trans_eq (by field_simp)) w0

end Main.Choices

end FormsAsCovers.Summit
