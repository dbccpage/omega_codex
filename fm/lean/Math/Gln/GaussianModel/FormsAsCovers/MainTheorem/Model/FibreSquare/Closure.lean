import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.DensePairs

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology GaussianTensorProducts.Product.Transfer Finset
open Twin (π)

variable {P B E E₀ ι : Type} [AddCommGroup E] [AddCommGroup E₀] {a N m d d' : ℕ} [Meets d P] {b : P → B} {val : P → Val E} {Z : Numbers E a} {Y : Numbers (Fin 2 → E) N}
  {u : P → ℝ}

variable (val) in
def paired (x : Twin b) : Val (Fin 2 → E) := .mk' (fun φ => ∑ i, val (π i x) (φ i)) (by simp [sum_add_distrib])

@[simp] theorem paired_side (x : Twin b) (i) : (paired val x).comp (side i) = val (π i x) := by ext; fin_cases i <;> simp [paired]

theorem mem_units_paired (mem : ∀ u, u ∈ Limit.units P ↔ ∃ φ, (val · φ) = u) (u) : u ∈ Limit.units (Twin b) ↔ ∃ φ, (paired val · φ) = u := by
  simp only [Twin.mem_units, mem, exists_exists_eq_and]
  simp [Fin.exists_fin_succ_pi, paired, funext_iff]

def IsSteady (Λ : (P → ℝ) →ₗ[ℝ] ℝ) : Prop := ∃ C, ∀ {D ε}, 0 < ε → IsDivisor D → (∀ p, |D p| ≤ ε * weak p) → |Λ D| ≤ ε * C

theorem IsSteady.sub {Λ M : (P → ℝ) →ₗ[ℝ] ℝ} : IsSteady Λ → IsSteady M → IsSteady (Λ - M)
  | ⟨C, a⟩, ⟨K, b⟩ => ⟨C + K, fun p d l => by grw [LinearMap.sub_apply, abs_sub, a p d l, b p d l, mul_add]⟩

theorem isSteady (x : Graph.Cycle P) : IsSteady (deg ∘ₗ .mulRight ℝ x ∘ₗ cl) := by
  induction x using cycle_induction with
  | add x y a b => exact let ⟨C, a⟩ := a; let ⟨K, b⟩ := b; ⟨C + K, fun p d l => by simpa [mul_add] using (abs_add_le ..).trans (add_le_add (a p d l) (b p d l))⟩
  | smul c x a => exact let ⟨C, a⟩ := a; ⟨|c| * C, fun p d l => by simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (a p d l) (abs_nonneg c)⟩
  | nef x n =>
    obtain z | ⟨H, c, rfl⟩ := n.cases
    · exact ⟨0, by simp [z]⟩
    obtain ⟨C, k⟩ := Tests.exists_weak_bound P
    obtain ⟨M, o, le⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all (p := fun i M => ∀ p, |H i p| ≤ M * weak p)).2 fun i =>
      let ⟨M, _, l⟩ := (c i).isDivisor.le_weak; (eventually_ge_atTop M).mono fun _ g p => (l p).trans (mul_le_mul_of_nonneg_right g (weak_pos p).le))).exists
    exact ⟨_, fun p d l => (k _ p M o _ H d c l le).trans_eq (mul_comm ..)⟩

theorem IsSteady.eq_zero {Λ : (P → ℝ) →ₗ[ℝ] ℝ} (h : IsSteady Λ) (z : ∀ K, Graph.IsPoly K → Λ K = 0) : IsDivisor u → Λ u = 0 := by
  obtain ⟨C, h⟩ := h
  have key {u} (c : IsConvex u) : Λ u = 0 := abs_nonpos_iff.1 <| le_zero_of_small (C := C) fun ε p _ => by
    obtain ⟨K, k, l⟩ := Meets.dense c ε p
    simpa [z K k] using h (D := u - K) p (c.isDivisor.sub k.convex.isDivisor) l
  rintro ⟨H, k⟩
  simpa [key k.convex] using key (u := H + u) k.1

theorem exists_near (mem : ∀ u, u ∈ Limit.units P ↔ ∃ φ, (val · φ) = u) {ε : ℝ} : 0 < ε → IsDivisor u → ∃ D, IsToric D ∧ ∀ p, |u p - D (val p)| ≤ ε * weak p :=
  exists_toric fun c ε e => by
    obtain ⟨K, k, l⟩ := Meets.dense c ε e
    obtain ⟨Δ, q, rfl⟩ := (isPoly_iff mem).1 k; exact ⟨Δ, q, l⟩

theorem null_of_toric (mem : ∀ u, u ∈ Limit.units P ↔ ∃ φ, (val · φ) = u) {κ : Chow E →ₐ[ℝ] Graph.Cycle P} (eq : ∀ {D}, IsToric D → κ (.of D) = cl fun p => D (val p)) {y}
    (h : ∀ ξ, deg (y * κ ξ) = 0) : ∀ x, deg (y * x) = 0 := eq_zero_of_nef _ fun x n => by
  induction n generalizing y with
  | one => simpa using h 1
  | cons c _ ih =>
    refine mul_assoc y .. ▸ ih fun ξ => .trans (congrArg _ (by simp; ring)) ((isSteady (y * κ ξ)).eq_zero (fun K k => ?_) c.isDivisor)
    obtain ⟨Δ, p, rfl⟩ := (isPoly_iff mem).1 k
    simpa [eq p.toric, mul_left_comm, mul_assoc] using h (.of Δ * ξ)

variable [Module ℝ E]

structure Dense (d' : ℕ) (b : P → B) (val : P → Val E) (Z : Numbers E a) (Y : Numbers (Fin 2 → E) N) extends Spread Y d' where
  mem_units (u : P → ℝ) : u ∈ Limit.units P ↔ ∃ φ, (val · φ) = u
  val_smul (p : P) (c : ℝ) (φ : E) : val p (c • φ) = c * val p φ
  numbers : Computes Z val
  dense {G : Val (Fin 2 → E)} {D : Val (Fin 2 → E) → ℝ} : G ∈ S → IsToric D → (∀ x : Twin b, D (paired val x) ≤ x.weak) → D G ≤ total φ G

namespace Dense
variable (W : Dense d' b val Z Y) {D : Val (Fin 2 → E) → ℝ} {ε : ℝ} {v v' : Twin b → ℝ} {w w' : W.Place → ℝ}

theorem exists_smul (t : IsToric D) (c : ℝ) : ∃ F, IsToric F ∧ (∀ x : Twin b, F (paired val x) = c * D (paired val x)) ∧ ∀ q : W.Place, F q.val = c * D q.val := by
  wlog z : 0 ≤ c
  · exact let ⟨F, t, e⟩ := this W t (-c) (by linarith); ⟨-F, t.neg, by simp [e]⟩
  exact ⟨_, t.comp (DistribSMul.toAddMonoidHom _ c), fun x => .trans (congrArg D (AddMonoidHom.ext (by simp [paired, W.val_smul, mul_add]))) (t.map_smul z _),
    fun q => .trans (congrArg D (AddMonoidHom.ext fun _ => by exact W.linear q.mem c _)) (t.map_smul z q.val)⟩

theorem le (t : IsToric D) (p : 0 < ε) (h : ∀ x : Twin b, D (paired val x) ≤ ε * x.weak) (q : W.Place) : D q.val ≤ ε * majorant q := by
  obtain ⟨F, t, x, y⟩ := W.exists_smul t ε⁻¹
  rw [← inv_mul_le_iff₀ p, ← y]; exact W.dense q.mem t (by simpa only [x, inv_mul_le_iff₀ p])

def Extends (v : Twin b → ℝ) (w : W.Place → ℝ) : Prop :=
  ∀ ε > 0, ∃ D, IsToric D ∧ (∀ x, |v x - D (paired val x)| ≤ ε * x.weak) ∧ ∀ q, |w q - D q.val| ≤ ε * majorant q

theorem weak_pos (x : Twin b) : 0 < x.weak := (Graph.weak_pos _).trans_le (x.le_weak 0)

theorem extends_toric (t : IsToric D) : W.Extends (D <| paired val ·) (D ·.val) := fun _ p =>
  ⟨D, t, fun x => by simpa using (mul_pos p (weak_pos x)).le, fun q => by simpa using (mul_pos p (majorant_pos q)).le⟩

variable {W} in
theorem Extends.le (h : W.Extends v w) (z : 0 ≤ ε) (l : ∀ x, v x ≤ ε * x.weak) (q) : w q ≤ ε * majorant q := sub_nonpos.1 <| le_zero_of_small (C := 2 * majorant q) fun δ p _ => by
  obtain ⟨D, t, x, y⟩ := h δ p
  linarith [W.le t (add_pos_of_nonneg_of_pos z p) (fun p => by linarith [l p, (abs_le.1 (x p)).1]) q, (abs_le.1 (y q)).2]

theorem exists_convex (c : IsConvex v) : ∃ w, IsConvex w ∧ W.Extends v w := by
  have (ε : Set.Ioi (0 : ℝ)) : ∃ Δ, IsPolytope Δ ∧ ∀ x, |v x - Δ (paired val x)| ≤ ε * x.weak := by
    obtain ⟨K, p, l⟩ := (Twin.Cone.mem c).1 ε ε.2
    obtain ⟨Δ, q, e⟩ := (isPoly_iff (mem_units_paired (b := b) W.mem_units)).1 ((isPoly_iff (val := Twin.val) fun _ => .rfl).2 ⟨K, p, rfl⟩)
    exact ⟨Δ, q, fun x => by rw [congrFun e x]; exact l x⟩
  choose Δ p l using this
  have key (q : W.Place) (i j : Set.Ioi (0 : ℝ)) : Δ i q.val - i * majorant q ≤ Δ j q.val + j * majorant q := by
    have : Δ i q.val - Δ j q.val ≤ _ := W.le ((p i).toric.sub (p j).toric) (add_pos i.2.out j.2.out)
      (fun x => by dsimp; linarith [(abs_le.1 (l i x)).1, (abs_le.1 (l j x)).2]) q
    linarith
  have near (i) (q : W.Place) : |(⨆ j, Δ j q.val - j * majorant q) - Δ i q.val| ≤ i * majorant q :=
    abs_le.2 ⟨by linarith [le_ciSup ⟨_, Set.forall_mem_range.2 (key q · i)⟩ i], by linarith [ciSup_le (key q · i)]⟩
  exact ⟨_, Divisors.limit_mem fun ε z => ⟨_, W.convex (p ⟨ε, z⟩), near ⟨ε, z⟩⟩, fun ε z => ⟨_, (p _).toric, l ⟨ε, z⟩, near ⟨ε, z⟩⟩⟩

theorem exists_ext : ∃ f : (Twin b → ℝ) →ₗ[ℝ] W.Place → ℝ, ∀ {v w}, W.Extends v w → f v = w := by
  have smul (c : ℝ) {v w} (h : W.Extends v w) : W.Extends (c • v) (c • w) := fun ε z => by
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt z |c|
    obtain ⟨D, t, x, y⟩ := h δ p
    obtain ⟨F, t, e, f⟩ := W.exists_smul t c
    refine ⟨F, t, fun q => ?_, fun q => ?_⟩ <;> simp only [e, f, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    exacts [by have := weak_pos q; grw [x, ← l, mul_assoc], by have := majorant_pos q; grw [y, ← l, mul_assoc]]
  refine (Measure.exists_linear W.Extends (W.extends_toric .zero) (fun h k ε z => ?_) smul fun w h => funext fun q => le_antisymm ?_ ?_).imp fun _ => And.right
  · obtain ⟨⟨_, s, x, y⟩, _, t, x', y'⟩ := And.intro (h _ (half_pos z)) (k _ (half_pos z))
    exact ⟨_, s.add t, fun q => by have := x q; have := x' q; dsimp; grind, fun q => by have := y q; have := y' q; simp only [Pi.add_apply]; grind⟩
  · simpa using h.le le_rfl (by simp) q
  · simpa using (smul (-1) h).le le_rfl (by simp) q

def ext : (Twin b → ℝ) →ₗ[ℝ] W.Place → ℝ := W.exists_ext.choose

variable {W} in
theorem Extends.eq : W.Extends v w → W.ext v = w := W.exists_ext.choose_spec

theorem extends_ext : IsDivisor v → W.Extends v (W.ext v) := by
  rintro ⟨H, c⟩ ε z
  obtain ⟨⟨_, -, h⟩, _, -, k⟩ := And.intro (W.exists_convex (v := H + v) c.1) (W.exists_convex c.convex)
  obtain ⟨⟨_, s, x, y⟩, _, t, x', y'⟩ := And.intro (h _ (half_pos z)) (k _ (half_pos z))
  simp only [← h.eq, ← k.eq, map_add, Pi.add_apply] at x y y'
  exact ⟨_, s.sub t, fun q => by have := x q; have := x' q; dsimp; grind, fun q => by have := y q; have := y' q; simp only [Pi.sub_apply]; grind⟩

abbrev closure : Closure (Twin b) d' where
  Q := W.Place
  ext := W.ext
  convex c := let ⟨_, k, h⟩ := W.exists_convex c; h.eq ▸ k
  unit m := let ⟨φ, e⟩ := (mem_units_paired W.mem_units _).1 m; e ▸ Set.mem_of_eq_of_mem (W.extends_toric (isToric_unit φ)).eq (W.unit φ)
  sup h k := Extends.eq fun ε z => let ⟨_, s, x, y⟩ := W.extends_ext h ε z; let ⟨_, t, x', y'⟩ := W.extends_ext k ε z
    ⟨_, s.sup t, fun q => (abs_max_sub_max_le_max ..).trans (max_le (x q) (x' q)), fun q => (abs_max_sub_max_le_max ..).trans (max_le (y q) (y' q))⟩

theorem le_majorant (a : IsDivisor v) (z : 0 ≤ ε) (l : ∀ x, |v x| ≤ ε * x.weak) (q) : |W.ext v q| ≤ ε * majorant q :=
  abs_le'.2 ⟨(W.extends_ext a).le z (le_of_abs_le <| l ·) q, by simpa using (W.extends_ext (v := -v) a.neg).le z (fun x => (neg_le_abs _).trans (l x)) q⟩

protected theorem abs_le (a : IsDivisor v) (z : 0 ≤ ε) (l : ∀ x, |v x| ≤ ε * x.weak) (q) : |W.ext v q| ≤ ε * weak q :=
  (W.le_majorant a z l q).trans (mul_le_mul_of_nonneg_left (Graph.le_weak q) z)

theorem exists_bound (y) : ∃ C, ∀ {v ε}, 0 < ε → IsDivisor v → (∀ x, |v x| ≤ ε * x.weak) → |deg (W.closure.cl v * y)| ≤ ε * C :=
  (Graph.exists_bound y).imp fun _ h _ _ p a l => h (W.closure.divisor a) (W.le_majorant a p.le l)

def down : Chow E →ₐ[ℝ] Graph.Cycle P := (exists_chow W.mem_units W.numbers).choose

def up : Chow (Fin 2 → E) →ₐ[ℝ] Graph.Cycle W.Place := (exists_chow (val := fun p : W.Place => p.val) (fun _ => .rfl) W.computes).choose

theorem down_of {D} : IsToric D → W.down (.of D) = cl fun p => D (val p) := (exists_chow W.mem_units W.numbers).choose_spec.1

theorem deg_down : ∀ x, deg (W.down x) = Z.num x := (exists_chow W.mem_units W.numbers).choose_spec.2

theorem up_of' : IsToric D → W.up (.of D) = cl fun p : W.Place => D p.val := (exists_chow (fun _ => .rfl) W.computes).choose_spec.1

theorem deg_up : ∀ x, deg (W.up x) = Y.num x := (exists_chow (fun _ => .rfl) W.computes).choose_spec.2

theorem up_of (t : IsToric D) : W.up (.of D) = W.closure.cl (D <| paired val ·) := (W.up_of' t).trans (congrArg _ (W.extends_toric t).eq.symm)

theorem up_side (i) {D} (t : IsToric D) : W.up (Chow.map (side i) (.of D)) = W.closure.cl ((D <| val ·) ∘ π i) := by
  rw [Chow.map_of _ t, W.up_of (t.comp _)]; simp only [paired_side]; rfl

theorem null {z} (h : ∀ x, Y.num (z * x) = 0) : ∀ x, deg (W.up z * x) = 0 :=
  null_of_toric (val := fun p : W.Place => p.val) (fun _ => .rfl) W.up_of' fun _ => by rw [← map_mul, deg_up, h]

def Pushes (i : Fin 2) (y : Graph.Cycle W.Place) (x : Graph.Cycle P) : Prop := ∀ ξ, deg (W.up (Chow.map (side i) ξ) * y) = deg (W.down ξ * x)

variable {W} in
theorem Pushes.prod {i x y} (h : W.Pushes i y x) {u : ι → P → ℝ} (div : ∀ j, IsDivisor (u j)) (s : Finset ι) :
    W.Pushes i ((∏ j ∈ s, W.closure.cl (u j ∘ π i)) * y) ((∏ j ∈ s, cl (u j)) * x) := by
  refine prod_hom_rel (r := fun a b => W.Pushes i (a * y) (b * x)) (by simpa) fun j a c h ξ => ?_
  simp only [mul_assoc, mul_left_comm _ (W.closure.cl _), mul_left_comm _ (cl _)]
  refine sub_eq_zero.1 ((IsSteady.sub (Λ := deg ∘ₗ .mulRight ℝ (W.up (Chow.map (side i) ξ) * (a * y)) ∘ₗ W.closure.cl ∘ₗ .funLeft ℝ ℝ (π i))
    ((W.exists_bound _).imp fun _ k _ _ p t l => k p (Twin.divisor t i) fun x => (l _).trans (by gcongr; exact x.le_weak i)) (isSteady _)).eq_zero (fun K k => ?_) (div j))
  obtain ⟨Δ, p, rfl⟩ := (isPoly_iff W.mem_units).1 k
  exact sub_eq_zero.2 (by simpa only [map_mul, W.up_side i p.toric, W.down_of p.toric, mul_assoc] using! h (.of Δ * ξ))

theorem exists_pushes {i} (h : Covers Y Z (side i)) (dim : a + m = d' + 1) (T : Fin m → Twin b → ℝ) : ∃ c : ℝ, W.Pushes i (∏ j, W.closure.cl (T j)) (c • 1) := by
  obtain ⟨A, fr, big⟩ := h.big
  refine ⟨deg (W.up (Chow.map (side i) (A ^ a)) * ∏ j, W.closure.cl (T j)) / top Z A, fun ξ => ?_⟩
  rw [mul_smul_one, map_smul, deg_down]
  refine LinearMap.congr_fun (Chow.linearMap_ext (f := deg ∘ₗ .mulRight ℝ _ ∘ₗ (W.up.comp (Chow.map (side i))).toLinearMap) (g := (_ : ℝ) • Z.num) fun k Δ p => ?_) ξ
  obtain rfl | ne := eq_or_ne k a
  · have := W.null (h.null (z := top Z A • ∏ i, Chow.of (Δ i) - Z.num (∏ i, Chow.of (Δ i)) • A ^ k) (sub_mem (Submodule.smul_mem _ _
      (by simpa using prod_mem_degree (s := univ) fun i => toric_mem (p i).toric)) (Submodule.smul_mem _ _ (pow_mem_degree fr k))) (by simp [top, mul_comm])) (∏ j, W.closure.cl (T j))
    simp only [map_sub, map_smul, sub_mul, smul_mul_assoc, smul_eq_mul] at this
    change deg (W.up (Chow.map _ _) * _) = _ / _ * Z.num _
    field_simp; linarith
  have := Meets.graded (P := W.Place) (Fin.append (fun j => W.ext ((Δ j <| val ·) ∘ π i)) (W.ext <| T ·)) (by omega)
  simpa [Z.graded Δ ne, Fin.prod_univ_add, W.up_side i (p _).toric, Closure.cl] using this

theorem exists_square {β : E₀ →+ E} (W : Dense (d + m) b val Z Y) (h : IsProduct Y Z m β side) : ∃ S : Square b m, S.toClosure = W.closure := by
  have dim : d = m + 1 := by linarith [W.dim, Fintype.card_fin 2 ▸ h.total]
  choose c push using fun i => W.exists_pushes (m := m) (h.covers i) (by linarith [h.dim])
  have proj (i T) {u : Fin (d + 1) → P → ℝ} (div : ∀ j, IsDivisor (u j)) := (push i T).prod div univ 1
  simp only [map_one, one_mul, mul_smul_one, map_smul, smul_eq_mul] at proj
  obtain ⟨x, A, p, q, k⟩ := h.exists_degree
  choose big t pos e using k q (.refl q.nef)
  have other {i j : Fin 2} (ne : i ≠ j) (z) : Y.num (Chow.map (side i) z * Chow.map (side j) A ^ m) = t i * Z.num z := by
    rw [← e, show univ.erase i = {j} by decide +revert, prod_singleton]
  have key {i j} (ne : i ≠ j) {v : Fin m → P → ℝ} (div : ∀ l, IsDivisor (v l)) :
      c i (v · ∘ π j) * Z.num (Chow.map β x ^ 2 * A ^ m) = t j * deg (W.down (Chow.map β (x ^ 2)) * ∏ l, cl (v l)) := by
    have u := push i (v · ∘ π j) (Chow.map β x ^ 2 * A ^ m)
    have w := Pushes.prod (W := W) (i := j) (y := W.up (Chow.map (side i) A ^ m)) (x := t j • 1)
      (fun ξ => by rw [← map_mul, deg_up, other ne.symm]; simp [deg_down]) div univ (Chow.map β (x ^ 2))
    have z := W.null (z := Chow.map (side i) (Chow.map β (x ^ 2)) - Chow.map (side j) (Chow.map β (x ^ 2))) (fun _ => by rw [sub_mul, map_sub, h.same i j, sub_self])
      ((∏ l, W.closure.cl (v l ∘ π j)) * W.up (Chow.map (side i) A ^ m))
    simp only [mul_smul_comm, mul_one, map_smul, smul_eq_mul, deg_down] at u w
    rw [map_sub, sub_mul, map_sub, sub_eq_zero] at z
    rw [← u, ← w, ← z]; simp only [map_mul, map_pow]; exact congrArg _ (by ring)
  have same : t 0 = t 1 := mul_right_cancel₀ (big 0).ne' <| by
    rw [← other zero_ne_one, ← other one_ne_zero]
    have := h.same 0 1 (x ^ 2) (Chow.map (side 0) A ^ m * Chow.map (side 1) A ^ m)
    simpa only [map_mul, map_pow, mul_assoc, mul_comm (Chow.map (side 1) A ^ m)] using this
  refine ⟨⟨W.closure, dim, ⟨1, fun a z l => by simpa using (W.extends_ext a).le z l⟩, fun i T _ => ⟨_, fun _ => proj i T⟩, fun v => c 0 (v · ∘ π 1),
    fun {i j _ v} ne a div => (proj i _ a).trans (congrArg (· * _) ?_), ?_⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    exacts [rfl, mul_right_cancel₀ (big 0).ne' (by rw [key ne div, key ne.symm div, same])]
  obtain ⟨Δ, r, -, rfl⟩ := q
  refine ⟨_, (isPoly_iff W.mem_units).2 ⟨Δ, r, rfl⟩, pos_of_mul_pos_left ?_ (big 0).le⟩
  rw [key zero_ne_one fun _ => isDivisor_toric W.mem_units r.toric, Fin.prod_const, ← W.down_of r.toric, ← map_pow, ← map_mul, deg_down, map_pow]
  exact mul_pos (pos 1) (big 0)

end Dense
end FormsAsCovers.Summit.Square
