import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.CanonicalBundle
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Chart
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.SmallSheets
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Points.Support

noncomputable section
namespace RamanujanBound.Tube.Setup.Base
open TopologicalSpace Filter
variable {𝔖 : Setup} (𝔅 : 𝔖.Base)

instance : NoetherianSpace 𝔅.Z := Topology.IsInducing.subtypeVal.noetherianSpace

def w : ℕ := 𝔅.L.d * 𝔖.F.q
theorem w_pos : 0 < 𝔅.w := Nat.mul_pos 𝔅.L.pos 𝔖.F.one_lt_q.le

def forms (j : ℕ) : Submodule 𝔖.k 𝔅.L.X.A := 𝔅.L.X.deg (j • 𝔅.L.H)

def values : 𝔅.L.X.A →ₐ[𝔖.k] 𝔅.Z → 𝔖.k := .pi fun z => (Pi.evalAlgHom _ _ (𝔅.pick z).cone).comp 𝔅.L.val

variable {𝔅} {U V : Opens 𝔅.Z} {j n : ℕ} {f : 𝔅.L.X.A} {z : 𝔅.Z} {b c : 𝔅.Z → 𝔖.k}

theorem values_apply : 𝔅.values f z = 𝔅.L.val f (𝔅.pick z).cone := rfl
theorem pow_mem_forms (m : f ∈ 𝔅.forms j) (n : ℕ) : f ^ n ∈ 𝔅.forms (j * n) := by rw [forms, mul_comm j, mul_smul]; exact 𝔅.L.X.pow_mem m n

theorem val_cone_eq_zero {g} (m : f ∈ 𝔅.L.X.deg g) (x : 𝔖.Display 𝔖.k) : 𝔅.L.val f x.cone = 0 ↔ f ∈ (𝔅.pt x.pair).1.ideal := by
  rw [← 𝔅.L.mem_pt _ m, x.cone_pair, pt_coe]

theorem values_eq_zero {g} (m : f ∈ 𝔅.L.X.deg g) : 𝔅.values f z = 0 ↔ f ∈ z.1.ideal := by rw [values_apply, val_cone_eq_zero m, pt_pick]

theorem exists_char {x y : 𝔖.Display 𝔖.k} (o : 𝔅.Over U x) (o' : 𝔅.Over U y) (e : 𝔅.pt x.pair = 𝔅.pt y.pair) {g} (d : g ∈ 𝔅.deg U (j * 𝔅.w : ℕ))
    (m : f ∈ 𝔅.forms j) : ∃ c ≠ 0, val y o' g = c * val x o g ∧ 𝔅.L.val f y.cone = c * 𝔅.L.val f x.cone := by
  obtain ⟨γ, i, h, rfl⟩ := 𝔅.exists_eq_of_pt e
  have k := (𝔅.L.isForm m).weight
  refine ⟨_, Units.ne_zero _, by rw [val_sl (o.smul h) i, val_smul o d], ?_⟩
  rw [Display.apply_cone_sl _ k (𝔅.L.val_smul f γ i), x.apply_cone_smul h k, zpow_natCast, Units.val_pow_eq_pow_val, w, mul_assoc j]

theorem exists_pos_form (m : z ∈ U) : ∃ j > 0, ∃ f ∈ 𝔅.forms j, 𝔅.values f z ≠ 0 ∧ ∀ y, 𝔅.values f y ≠ 0 → y ∈ U := by
  obtain ⟨f, n, l⟩ := exists_form m
  obtain ⟨i, e⟩ := 𝔅.L.exists_deg f fun e => n (e ▸ zero_mem _)
  obtain ⟨j, p, g, d, h⟩ := 𝔅.L.parameters
  obtain ⟨a, h⟩ := h (𝔅.pick z).cone
  simp only [← values_eq_zero f.mem] at n l
  refine ⟨i + j, by omega, _, 𝔅.L.X.mul_mem f.mem (d a) (by rw [e, add_smul]), ?_⟩
  rw [map_mul]; exact ⟨mul_ne_zero n h, fun y n => l y (left_ne_zero_of_mul n)⟩

theorem regular_mul (h : 𝔅.rings.Regular j b) (h' : 𝔅.rings.Regular n c) : 𝔅.rings.Regular (j + n) (b * c) := fun z => by
  obtain ⟨⟨U, u, f, m, e⟩, V, v, g, m', e'⟩ := And.intro (h z) (h' z)
  exact ⟨U ⊓ V, ⟨u, v⟩, _, SetLike.mul_mem_graded (res_mem inf_le_left m) (res_mem inf_le_right m'), fun y k => by simp [← e y k.1, ← e' y k.2]⟩

theorem regular_pow (h : 𝔅.rings.Regular j b) (n : ℕ) : 𝔅.rings.Regular (n * j) (b ^ n) := fun z =>
  let ⟨U, u, _, m, e⟩ := h z; ⟨U, u, _, SetLike.pow_mem_graded n m, fun y k => by simp [← e y k]⟩

theorem exists_chart (z : 𝔅.Z) : ∃ U, z ∈ U ∧ 𝔅.IsChart U := let ⟨_, _, m, ⟨C⟩⟩ := exists_sheet (Opens.mem_top z); C.exists_chart m

theorem IsChart.eventually_section (c : 𝔅.IsChart U) (m : f ∈ 𝔅.forms j) :
    ∀ᶠ e : ℕ in atTop, ∃ g ∈ 𝔅.deg U (j * 𝔖.F.p ^ e * 𝔅.w : ℕ), ∀ z (h : z ∈ U), 𝔅.rings.ev h g = 𝔅.values (f ^ 𝔖.F.p ^ e) z := by
  obtain ⟨C⟩ := c.sheet
  obtain ⟨u, d, v, -, i⟩ := c.exists_unit (j * 𝔅.w)
  obtain ⟨n, g, d', h⟩ := C.exists_pow (mul_mem (Affine.mem_spec.2 ⟨0, val _ C.above v, fun _ => (pow_one _).symm⟩) (C.x.cone_mem (𝔅.L.isForm m)))
  filter_upwards [eventually_ge_atTop n] with e l
  have k : u ^ 𝔖.F.p ^ e * g ^ 𝔖.F.p ^ (e - n) ∈ 𝔅.deg U (j * 𝔖.F.p ^ e * 𝔅.w : ℕ) := by
    convert SetLike.mul_mem_graded (SetLike.pow_mem_graded _ d) (SetLike.pow_mem_graded _ d') using 2; simp; ring
  refine ⟨_, k, fun z o => ?_⟩
  obtain ⟨s, p⟩ := C.mem.1 o
  obtain ⟨c, -, a, b⟩ := exists_char (C.above.map s) (over_pick o) (by rwa [pt_pick]) k (pow_mem_forms m _)
  rw [values_apply, b]; refine a.trans (congrArg _ ?_)
  rw [map_mul, map_pow, map_pow, h, ← pow_mul, ← pow_add, Nat.add_sub_cancel' l, ← mul_pow, val_map C.above, Pi.mul_apply, ← mul_assoc, ← map_mul, ← map_mul, i]
  simp

theorem eventually_regular (m : f ∈ 𝔅.forms j) : ∀ᶠ e : ℕ in atTop, 𝔅.rings.Regular (j * 𝔖.F.p ^ e * 𝔅.w) (𝔅.values (f ^ 𝔖.F.p ^ e)) := by
  choose U u c using 𝔅.exists_chart
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover _ (fun z => (U z).2) fun z _ => Set.mem_iUnion.2 ⟨z, u z⟩
  filter_upwards [s.eventually_all.2 fun z _ => (c z).eventually_section m] with e k z
  obtain ⟨y, i, u⟩ := Set.mem_iUnion₂.1 (h (Set.mem_univ z))
  exact ⟨U y, u, k y i⟩

theorem exists_values (p : 0 < n) (r : 𝔅.rings.Regular n b) : ∃ N > 0, ∃ f ∈ 𝔅.forms (n * N), 𝔅.values f = b ^ (N * 𝔅.w) := by
  have (m : Marked 𝔖.F 𝔖.k (𝔖.m + 1)) : ∃ c, ∀ {j f}, f ∈ 𝔅.forms j → 𝔅.L.val f m = c ^ j * 𝔅.values f (𝔅.pt m.pair) := by
    obtain ⟨γ, g, e⟩ := 𝔅.pt_eq.1 (𝔅.pt_pick (𝔅.pt m.pair))
    obtain ⟨u, v, s⟩ := Marked.exists_scales (m' := m) (m := γ • (𝔅.pick (𝔅.pt m.pair)).cone) (by simp [e])
    refine ⟨(u ^ ((𝔖.m + 1) * 𝔖.F.p) / v ^ (𝔖.m + 1)) ^ 𝔅.L.d, fun d => ?_⟩
    rw [s.eq (𝔅.L.isForm d).weight trivial, 𝔅.L.val_smul _ γ g, values_apply]; ring
  choose c sc using this
  obtain ⟨j, p', f, d, ne⟩ := 𝔅.L.parameters
  let s (m : Marked 𝔖.F 𝔖.k (𝔖.m + 1)) := c m ^ (j * n) * b (𝔅.pt m.pair) ^ (j * 𝔅.w)
  have loc (z : 𝔅.Z) : ∃ f ∈ 𝔅.forms (j * n), 𝔅.values f z ≠ 0 :=
    let ⟨i, h⟩ := ne (𝔅.pick z).cone; ⟨_, pow_mem_forms (d i) n, by simp [values_apply, h]⟩
  have eq {f z} (d : f ∈ 𝔅.forms (j * n)) (h : 𝔅.values f z ≠ 0) (m : Marked ..) (e : 𝔅.pt m.pair = z) :
      s m = 𝔅.L.val f m * (b z ^ (j * 𝔅.w) / 𝔅.values f z) := by simp only [s, sc m d, e]; field_simp
  clear_value s
  suffices k : Pair.IsForm .univ (j * n * 𝔅.L.d * (𝔖.m + 1)) (j * n * 𝔅.L.d * ((𝔖.m + 1) * 𝔖.F.p)) s by
    obtain ⟨e, g, m, v⟩ := 𝔅.L.exists_val (Nat.mul_pos p' p) k fun γ g m => by
      obtain ⟨f, d, h⟩ := loc (𝔅.pt m.pair)
      rw [eq d h m rfl, eq d h _ (𝔅.pt_smul g _), 𝔅.L.val_smul _ γ g]
    refine ⟨j * 𝔖.F.p ^ e, Nat.mul_pos p' (pow_pos 𝔖.F.p_pos _), g, by rwa [← mul_assoc, mul_comm n], funext fun z => ?_⟩
    obtain ⟨f, d, h⟩ := loc z
    rw [values_apply, v, Pi.pow_apply, Pi.pow_apply, eq d h _ (by simp), ← values_apply, mul_div_cancel₀ _ h]; ring
  refine ⟨fun m m' u v t e a a' => ?_, fun {P A m} fam _ => Affine.of_local fun y _ => ?_⟩
  · obtain ⟨f, d, h⟩ := loc (𝔅.pt m.pair)
    rw [eq d h m rfl, eq d h m' (by rw [e]), (𝔅.L.isForm d).weight m m' u v t e a a', mul_assoc]
  obtain ⟨f, d, h⟩ := loc (𝔅.pt (m y).pair)
  obtain ⟨U, u, β, dβ, v⟩ := r (𝔅.pt (m y).pair)
  obtain ⟨V, l, u, ⟨C⟩⟩ := exists_sheet (U := U ⊓ ⟨_, isOpen_form f⟩) (And.intro u (mt (values_eq_zero d).2 h))
  obtain ⟨_, -, g, dg, ne, sub⟩ := exists_pos_form u
  have reg := (𝔅.L.isForm dg).regular fam (by simp)
  suffices s ∘ m ∈ (A.away reg).ring from let ⟨i, k⟩ := this
    ⟨_, pow_mem reg i, k, pow_ne_zero i fun z => ne ((values_eq_zero dg).2 ((𝔅.L.mem_pt _ dg).2 z))⟩
  have : Nonempty (C.B →ₐ[𝔖.k] 𝔖.k) := (C.mem.1 u).nonempty
  choose! ξ e using fun y (i : y ∈ (A.away reg).pts) => C.mem.1 (sub (𝔅.pt (m y).pair) fun z => i.2 ((𝔅.L.mem_pt _ dg).1 ((values_eq_zero dg).1 z)))
  have mono {v : P → 𝔖.N → _} (h : A.RegVec v) : (A.away reg).RegVec v := fun i => (h i).mono (fun _ => And.left) (Affine.le_away reg)
  obtain ⟨i, φ, k⟩ := Affine.mem_spec.1 <| mul_mem (Affine.mem_spec.2 ⟨0, val _ (C.above.mono (l.trans inf_le_left)) (β ^ (j * 𝔅.w)), fun _ => (pow_one _).symm⟩)
    (Affine.inv_mem (C.x.cone_mem (𝔅.L.isForm d)) fun s _ => mt (val_cone_eq_zero d _).1 (l (C.above s)).2)
  have := C.param.regular φ ⟨let ⟨ι, _, v, a, b⟩ := fam.lower; ⟨ι, ‹_›, v, fun j => mono (a j), fun s i => b s i.1⟩, mono fam.x, mono fam.y⟩ e
  simp only [k] at this
  refine Affine.congr _ (mul_mem (Affine.le_away reg ((𝔅.L.isForm d).regular fam (by simp))) (Affine.of_pow _ this)) fun y i => ?_
  have u := e y i ▸ l (C.above (ξ y))
  have o := C.above.mono (l.trans inf_le_left)
  obtain ⟨c, ne, a, b⟩ := exists_char (g := β ^ (j * 𝔅.w)) (o.map (ξ y)) (over_pick u.1) (by rw [pt_pick, e y i])
    (by convert SetLike.pow_mem_graded _ dβ using 2; simp; ring) d
  rw [Function.comp_apply, eq d (mt (values_eq_zero d).1 u.2) _ rfl, ← v _ u.1, ← map_pow, values_apply, b]
  refine congrArg _ (.trans ?_ (congrArg (· / _) a.symm))
  beta_reduce; rw [mul_div_mul_left _ _ ne, val_map o, div_eq_mul_inv]; rfl

theorem eventually_sum {ι : Type} [Fintype ι] {l : ι → ℕ} {g : ι → 𝔅.L.X.A} (m : ∀ a, g a ∈ 𝔅.forms (l a)) (h : ∀ z, ∃ a, 𝔅.values (g a) z ≠ 0) :
    ∀ᶠ j in atTop, (∀ a, l a ≤ j) ∧ ∀ f ∈ 𝔅.forms j, ∃ c : ι → _, (∀ a, c a ∈ 𝔅.forms (j - l a)) ∧ f = ∑ a, c a * g a := by
  have := 𝔅.L.X.homog_span (Set.forall_mem_range.2 fun a => ⟨_, m a⟩)
  have r := (Variety.zeros_eq_empty_iff (I := .span (.range g))).1 <| Set.eq_empty_of_forall_notMem fun x z => by
    have : WellFoundedGT 𝔅.L.X.Point := StrictMono.wellFoundedGT (f := Variety.Point.ideal) fun _ _ => id
    obtain ⟨y, l, c⟩ := exists_maximal_ge_of_wellFoundedGT (fun _ => True) x trivial
    obtain ⟨a, n⟩ := h ⟨y, maximal_true.1 c⟩
    exact n ((values_eq_zero (m a)).2 (l (z (Ideal.subset_span ⟨a, rfl⟩))))
  filter_upwards [eventually_all.2 fun a => eventually_ge_atTop (l a), 𝔅.L.polarises.eventually_mem 𝔅.L.X.O (S := Ideal.span (.range g))
    (Variety.null_quotient.2 fun f a i => (r i).imp fun _ => Ideal.mul_mem_right _ _) 0] with j k e
  refine ⟨k, fun f d => ?_⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e f (by rwa [zero_add]))
  refine ⟨fun a => 𝔅.L.X.O.proj _ (c a), fun a => 𝔅.L.X.O.proj_mem .., ?_⟩
  rw [← 𝔅.L.X.O.proj_of_mem d, ← e, map_sum]
  exact Finset.sum_congr rfl fun a _ => (𝔅.L.X.O.proj_smul_right (m a) ..).trans (by simp [sub_nsmul _ (k a), sub_eq_add_neg])

theorem proper {ι : Type} [Fintype ι] {e : ℕ} {x : 𝔅.Z → 𝔖.k} {b : ι → 𝔅.Z → 𝔖.k} (p : 0 < e) (p' : 0 < n) (r : 𝔅.rings.Regular e x)
    (r' : ∀ a, 𝔅.rings.Regular n (b a)) (ne : ∀ z, ∃ a, b a z ≠ 0) :
    ∃ (m l : ℕ) (h : ι → 𝔅.Z → 𝔖.k), l + n = m * e ∧ (∀ a, 𝔅.rings.Regular l (h a)) ∧ x ^ m = ∑ a, h a * b a := by
  obtain ⟨N, q, f, d, v⟩ := exists_values p r
  choose L q' g d' v' using fun a => exists_values p' (r' a)
  obtain ⟨M, h⟩ := eventually_atTop.1 ((eventually_ge_atTop n).and (eventually_sum d' fun z => (ne z).imp (by simp +contextual [v'])))
  obtain ⟨k, l, h⟩ := h (e * N * M) (Nat.le_mul_of_pos_left _ (Nat.mul_pos p q))
  obtain ⟨c, m, s⟩ := h _ (pow_mem_forms d M)
  obtain ⟨E, reg⟩ := (eventually_all.2 fun a => eventually_regular (m a)).exists
  have P := pow_pos 𝔖.F.p_pos E
  have w := 𝔅.w_pos
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le' (k.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos P w)))
  choose i hi using fun a => Nat.exists_eq_add_one.2 (Nat.mul_pos (Nat.mul_pos (q' a) w) P)
  refine ⟨N * 𝔅.w * M * 𝔖.F.p ^ E, D, fun a => 𝔅.values (c a ^ 𝔖.F.p ^ E) * b a ^ i a, by rw [← hD]; ring, fun a => ?_, funext fun z => ?_⟩
  · convert regular_mul (reg a) (regular_pow (r' a) (i a)) using 1
    have := hi a
    zify [l a] at hD this ⊢; linear_combination n * this - hD
  · rw [pow_mul, pow_mul, ← v, ← map_pow, s]
    simp [sum_pow_char_pow, mul_pow, v', ← pow_mul, hi, pow_succ, ← mul_assoc]

theorem finite : ∃ e > 0, ∃ x : 𝔖.N → 𝔅.Z → 𝔖.k, (∀ i, 𝔅.rings.Regular e (x i)) ∧
    ∀ n > 0, ∀ b, 𝔅.rings.Regular n b → IsIntegral (Algebra.adjoin 𝔖.k (.range fun i => Formal.onCone e (x i))) (Formal.onCone n b) := by
  obtain ⟨l, p, g, d, reg, ne⟩ : ∃ l > 0, ∃ g : 𝔖.N → _, (∀ i, g i ∈ 𝔅.forms l) ∧ (∀ i, 𝔅.rings.Regular (l * 𝔅.w) (𝔅.values (g i))) ∧
      ∀ z, ∃ i, 𝔅.values (g i) z ≠ 0 := by
    obtain ⟨j, p, g, d, ne⟩ := 𝔅.L.parameters
    obtain ⟨E, reg⟩ := (eventually_all.2 fun a => eventually_regular (d a)).exists
    exact ⟨_, Nat.mul_pos p (pow_pos 𝔖.F.p_pos E), _, fun i => pow_mem_forms (d i) _, reg, fun z => (ne (𝔅.pick z).cone).imp (by simp [values_apply])⟩
  refine ⟨_, Nat.mul_pos p 𝔅.w_pos, _, reg, fun n p' b r => ?_⟩
  set R := Algebra.adjoin 𝔖.k (.range fun i => Formal.onCone (l * 𝔅.w) (𝔅.values (g i)))
  let T (j : ℕ) : 𝔅.L.X.A →ₗ[𝔖.k] 𝔅.Z → Polynomial 𝔖.k := (Polynomial.monomial (j * 𝔅.w)).compLeft _ ∘ₗ 𝔅.values.toLinearMap
  obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_sum d ne)
  let V := ⨆ j : Fin N, (𝔅.forms j).map (T j)
  have fg : (Submodule.span R (V : Set (𝔅.Z → Polynomial 𝔖.k))).FG := (Submodule.fg_iSup _ fun j => (𝔅.L.X.fg_deg _).map _).span
  have mem (j : ℕ) : ∀ f ∈ 𝔅.forms j, T j f ∈ Submodule.span R (V : Set (𝔅.Z → Polynomial 𝔖.k)) := by
    induction j using Nat.strong_induction_on with | _ j ih => ?_
    intro f m
    obtain k | k := lt_or_ge j N
    · exact Submodule.subset_span (Submodule.mem_iSup_of_mem (⟨j, k⟩ : Fin N) ⟨f, m, rfl⟩)
    obtain ⟨c, m', rfl⟩ := (h j k).2 f m
    have le := (h j k).1 0
    rw [map_sum]; refine sum_mem fun a _ => ?_
    convert Submodule.smul_mem _ (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : R) (ih (j - l) (by omega) _ (m' a)) using 1
    ext1 z; simp [T, Formal.onCone, Subalgebra.smul_def, Polynomial.monomial_mul_monomial, ← add_mul, le, mul_comm (𝔅.values (c a) z)]
  obtain ⟨N, q, f, m, v⟩ := exists_values p' r
  have : IsNoetherianRing R := isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  have := isNoetherian_of_fg_of_noetherian _ fg
  refine .of_pow (Nat.mul_pos q 𝔅.w_pos) (isIntegral_of_submodule_noetherian _ (isNoetherian_of_le (t := .span R V) ?_) _ (Algebra.self_mem_adjoin_singleton R _))
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  convert SetLike.mem_coe.2 (mem _ _ (pow_mem_forms m i)) using 1
  ext1 z; simp [T, Formal.onCone, v]; congr 2; ring

theorem ample (m : z ∈ U) : ∃ n > 0, ∃ b, 𝔅.rings.Regular n b ∧ ∃ V ≤ U, 𝔅.IsChart V ∧ z ∈ V ∧ ∀ y, y ∈ V ↔ b y ≠ 0 := by
  obtain ⟨W, m', c⟩ := exists_chart z
  obtain ⟨j, p, f, d, n, l⟩ := exists_pos_form (U := U ⊓ W) (And.intro m m')
  obtain ⟨e, r, g, d, v⟩ := ((eventually_regular d).and (c.eventually_section d)).exists
  obtain ⟨V, c, b⟩ := c.exists_basic d
  have i (y : 𝔅.Z) : y ∈ V ↔ 𝔅.values f y ≠ 0 := 
    (b y).trans ((exists_congr fun h => by rw [v y h]).trans (by simpa using fun h => (l y h).2 : (∃ _ : y ∈ W, 𝔅.values (f ^ 𝔖.F.p ^ e) y ≠ 0) ↔ _))
  exact ⟨_, Nat.mul_pos (Nat.mul_pos p (pow_pos 𝔖.F.p_pos e)) 𝔅.w_pos, _, r, V, fun y h => (l y ((i y).1 h)).1, c, (i z).2 n, by simp [i]⟩

theorem Sheet.exists_function (C : 𝔅.Sheet U) (h : z ∈ U) (m : z ∈ V) :
    ∃ f ∈ 𝔅.deg U 0, 𝔅.rings.ev h f ≠ 0 ∧ ∀ y (h : y ∈ U), 𝔅.rings.ev h f ≠ 0 → y ∈ V := by
  obtain ⟨f, n, l⟩ := exists_form m
  obtain ⟨e, g, d, v⟩ := C.exists_pow (𝔅.val_mem C.x f.mem)
  have i (y) (h : y ∈ U) : 𝔅.rings.ev h g ≠ 0 ↔ f.val ∉ y.1.ideal := by
    obtain ⟨s, rfl⟩ := C.mem.1 h
    exact (val_ne_of_pt _ (C.above.map s) (pt_pick ..) d).trans (by simp [v, ← 𝔅.L.mem_pt _ f.mem])
  exact ⟨g, d, (i z h).2 n, fun y h n => l y ((i y h).1 n)⟩

end RamanujanBound.Tube.Setup.Base
