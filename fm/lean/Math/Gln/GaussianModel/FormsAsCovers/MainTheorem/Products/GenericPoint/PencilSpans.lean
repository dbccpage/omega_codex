import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.UniformConvergence

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps
open scoped Products.Lat.Leg

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e : Lat.Point} {η : ℝ} {N Ker : W.Sub}
  {K k : ℕ}

theorem push_vertex (x : F.Axis) (t j) (k : ℕ) : (W.vertex x (k * t) j).endo.push = (W.vertex x t j).endo.push^[k] := by
  have same {e e'} (z : W.Scalar e) (z' : W.Scalar e') (h : e = e') (k : ∀ n, z.1 n = z'.1 n) : z.endo.push = z'.endo.push := by
    subst h; exact congrArg (Scalar.endo · |>.push) (Subtype.ext (funext k))
  have eq (s : ℚ≥0) n : (W.vertex x s j).1 n = Lat.unit _ ((s : ℚ) • x.Q.vertex n j) :=
    Subtype.ext (congrArg (fun φ => Transport.fixed _ ((X.chart _).x φ)) (by simp [Pi.single_apply, apply_ite]))
  induction k with
  | zero => exact (same _ (.one W) (by simp) fun n => by rw [eq]; simp; rfl).trans (funext Scalar.push_one)
  | succ k ih =>
    rw [Function.iterate_succ', ← ih]
    refine (same _ ((W.vertex x (k * t) j).mul (W.vertex x t j)) (by simp [add_mul, Pi.single_add]) fun n => ?_).trans (funext (Scalar.push_mul _ _))
    change _ = (W.vertex x t j).1 n * (W.vertex x (k * t) j).1 n
    rw [eq, eq, eq, ← unit_add]; congr 1; push_cast; module

theorem vertex_onto (x : F.Axis) (one : x.r = 1) (t) {n} {a b : Deg H} (c : IsConvex a.1) (e : a + F.deg (x.i.by t) n + F.deg (x.i.by t) n = b) :
    ((⨆ j, (W.vertex x t j).endo.push ⊤) n).1 b = ⊤ := by
  rw [Sub.iSup_apply, ← (divides_vertex x t n).spans (W.isTame.regular n) (a := a + F.deg (x.i.by t) n) (by simpa [one]) (F.convex_deg ..) e]
  exact iSup_congr fun j => by rw [Scalar.push_apply _ _ e]; simp

variable (L : Leg ι)

def pencilSpan (N : W.Sub) : W.Sub := (W.vertex F.fastAxis L.f 0).endo.push N ⊔ (W.vertex F.fastAxis L.f 1).endo.push N

theorem pencilSpan_mono : Monotone (pencilSpan (W := W) L) := (Endo.gc_push _).monotone_l.sup (Endo.gc_push _).monotone_l

theorem pencilSpan_anti (N : W.Sub) : Antitone ((pencilSpan L)^[·] N) := (pencilSpan_mono L).antitone_iterate_of_map_le (sup_le (Scalar.push_le _ N) (Scalar.push_le _ N))

theorem push_le_pencilSpan (j k) (N : W.Sub) : (W.vertex F.fastAxis L.f j).endo.push^[k] N ≤ (pencilSpan L)^[k] N :=
  (pencilSpan_mono L).le_iterate_of_le (Fin.forall_fin_two (p := fun j => (W.vertex F.fastAxis L.f j).endo.push ≤ pencilSpan L) |>.2 ⟨fun _ => le_sup_left, fun _ => le_sup_right⟩ j) k N

theorem pencilSpan_le (N : W.Sub) {m a b : ℕ} (l : a + b ≤ m + 1) :
    (pencilSpan L)^[m] N ≤ (W.vertex F.fastAxis (a * L.f) 0).endo.push ((pencilSpan L)^[m - a] N) ⊔ (W.vertex F.fastAxis (b * L.f) 1).endo.push ((pencilSpan L)^[m - b] N) := by
  induction m generalizing a b with
  | zero => obtain rfl | rfl : a = 0 ∨ b = 0 := (by omega); all_goals rw [push_vertex _ _ _ 0]; simp
  | succ m ih =>
    obtain _ | a := a; · rw [push_vertex _ _ _ 0]; exact le_sup_left
    obtain _ | b := b; · rw [push_vertex _ _ _ 0]; exact le_sup_right
    have same j (a : ℕ) : (W.vertex F.fastAxis L.f j).endo.push ((W.vertex F.fastAxis (a * L.f) j).endo.push ((pencilSpan L)^[m - a] N)) =
        (W.vertex F.fastAxis ((a + 1 : ℕ) * L.f) j).endo.push ((pencilSpan L)^[m + 1 - (a + 1)] N) := by
      rw [push_vertex, push_vertex, Function.iterate_succ_apply', Nat.add_sub_add_right]
    have other j {e} (u : W.Endo e) (a : ℕ) : (W.vertex F.fastAxis L.f j).endo.push (u.push ((pencilSpan L)^[m - a] N)) ≤ u.push ((pencilSpan L)^[m + 1 - a] N) :=
      (Scalar.push_comm ..).ge.trans (u.gc_push.monotone_l ((push_le_pencilSpan L j 1 _).trans ((Function.iterate_add_apply ..).ge.trans (pencilSpan_anti L N (by omega)))))
    rw [Function.iterate_succ_apply']
    exact sup_le (((Endo.gc_push _).monotone_l (ih (a := a) (b := b + 1) (by omega))).trans ((Endo.gc_push _).l_sup.trans_le (sup_le_sup (same 0 a).le (other 0 _ _))))
      (((Endo.gc_push _).monotone_l (ih (a := a + 1) (b := b) (by omega))).trans ((Endo.gc_push _).l_sup.trans_le (sup_le_sup (other 1 _ _) (same 1 b).le)))

theorem formula_pencilSpan (h : W.plain.Formula g N) (k) : W.plain.Formula (g + L.up k) ((pencilSpan L)^[k] N) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Function.iterate_succ_apply', L.up_add, L.up_one, ← add_assoc]; exact (formula_push ih _ rfl).sup (formula_push ih _ rfl)

theorem mem_pencilSpan {n} {a b : Deg H} (e : a + F.deg (Dir.fast.by L.f) n = b) {v} :
    v ∈ (pencilSpan L N n).1 b ↔ ∃ p ∈ (N n).1 a, ∃ q ∈ (N n).1 a, (W.M n).act a b (L.x W n) p + (W.M n).act a b (L.y W n) q = v := by
  have key q : (W.M n).act a b ((W.Y n).all.of (F.deg (Dir.fast.by L.f) n) ((W.vertex F.fastAxis L.f 1).1 n)) q =
      (W.M n).act a b (L.y W n) q + L.skip n • (W.M n).act a b (L.x W n) q := by
    simp only [Leg.y, Steps.point, ← nsmul_eq_mul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul, map_sub, map_nsmul]; exact (sub_add_cancel ..).symm
  rw [pencilSpan, Pi.sup_apply, GradedSubmodules.sup_apply, Scalar.push_apply _ _ e, Scalar.push_apply _ _ e, Submodule.mem_sup]; constructor
  · rintro ⟨_, ⟨p, m, rfl⟩, _, ⟨q, k, rfl⟩, rfl⟩
    exact ⟨p + L.skip n • q, add_mem m (nsmul_mem k _), q, k, by erw [key, map_add, map_nsmul, add_right_comm, add_assoc]; rfl⟩
  · rintro ⟨p, m, q, k, rfl⟩
    exact ⟨_, ⟨p - L.skip n • q, sub_mem m (nsmul_mem k _), rfl⟩, _, ⟨q, k, rfl⟩, by erw [key, map_sub, map_nsmul]; exact sub_add_add_cancel ..⟩

theorem pencilSpan_monomials (n a) (j : ℕ) : ((pencilSpan L)^[j] Ker n).1 (a + j • F.deg (Dir.fast.by L.f) n) ≤
    ⨆ i ≤ j, ((Ker n).1 a).map ((W.M n).act a _ (L.x W n ^ (j - i) * L.y W n ^ i).1).hom := by
  set f := F.deg (Dir.fast.by L.f) n
  have mul {j : ℕ} {z : Subring.center ((W.Y n).all.Alg H)} (h : z.1 ∈ (W.Y n).all.deg H (j • f)) (y : Subring.center ((W.Y n).all.Alg H)) b v :
      (W.M n).act a b (y * z).1 v = (W.M n).act (a + j • f) b y ((W.M n).act a _ z v) := congr($((W.M n).act_mul _ _ h (add_comm ..)) v)
  induction j with
  | zero => rw [zero_smul, add_zero]; simp
  | succ j ih =>
    intro v m; rw [Function.iterate_succ_apply', mem_pencilSpan L (a := a + j • f) (by module)] at m
    obtain ⟨p, hp, q, hq, rfl⟩ := m
    have deg {i} (l : i ≤ j) : (L.x W n ^ (j - i) * L.y W n ^ i).1 ∈ (W.Y n).all.deg H (j • f) := by
      simpa only [← add_smul, Nat.sub_add_cancel l] using! SetLike.mul_mem_graded (SetLike.pow_mem_graded (j - i) (L.x_mem W n)) (SetLike.pow_mem_graded i (L.y_mem W n))
    refine add_mem (Submodule.mem_comap.1 (SetLike.le_def.1 (ih.trans ?_) hp)) (Submodule.mem_comap.1 (SetLike.le_def.1 (ih.trans ?_) hq)) <;>
      refine iSup₂_le fun i l => Submodule.map_le_iff_le_comap.2 fun v m => ?_
    all_goals rw [Submodule.mem_comap, Submodule.mem_comap]
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (by omega) ⟨v, m, by rw [Nat.sub_add_comm l, pow_succ', mul_assoc]; exact mul (deg l) _ _ v⟩)
    · exact Submodule.mem_iSup_of_mem (i + 1) (Submodule.mem_iSup_of_mem (by omega) ⟨v, m, by rw [Nat.add_sub_add_right, pow_succ', mul_left_comm]; exact mul (deg l) _ _ v⟩)

theorem big_pencilSpan {n} {a b : Deg H} (c : IsConvex (a - F.deg (Dir.fast.by L.f) n).1) (e : a + (K + k) • F.deg (Dir.fast.by L.f) n = b) :
    (L.big K k (L.small Ker) n).1 b = (((pencilSpan L)^[K + k] Ker ⊔ L.fibre ⊥ (range (K + 1))) n).1 b := by
  set f := F.deg (Dir.fast.by L.f) n
  let Fine (j : ℕ) (z : Subring.center ((W.Y n).all.Alg H)) := z.1 ∈ (W.Y n).all.deg H (j • f) ∧
    ∀ b, a + j • f = b → ∀ v ∈ (Ker n).1 a, (W.M n).act a b z v ∈ ((pencilSpan L)^[j] Ker n).1 b
  have mul {j : ℕ} {z : Subring.center ((W.Y n).all.Alg H)} (h : z.1 ∈ (W.Y n).all.deg H (j • f)) (y : Subring.center ((W.Y n).all.Alg H)) b v :
      (W.M n).act a b (y * z).1 v = (W.M n).act (a + j • f) b y ((W.M n).act a _ z v) := congr($((W.M n).act_mul _ _ h (add_comm ..)) v)
  have succ {j z} (h : Fine j z) (i : Option ℕ) : Fine (j + 1) (i.elim (L.x W n) (Steps.point (L.x W n) (L.y W n)) * z) :=
    ⟨succ_nsmul' f j ▸ SetLike.mul_mem_graded (by cases i; exacts [L.x_mem W n, point_mem (L.x_mem W n) (L.y_mem W n) _]) h.1, fun b e v m => by
      rw [mul h.1, Function.iterate_succ_apply', mem_pencilSpan L (a := a + j • f) (by rw [← e]; module)]
      obtain _ | i := i
      · exact ⟨_, h.2 _ rfl v m, 0, zero_mem _, by simp⟩
      refine ⟨_, neg_mem (nsmul_mem (h.2 _ rfl v m) i), _, h.2 _ rfl v m, ?_⟩
      simp only [Option.elim, Steps.point, ← nsmul_eq_mul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul, map_sub, map_nsmul, map_neg]; exact neg_add_eq_sub ..⟩
  have all (s : Finset ℕ) k : Fine (#s + k) ((∏ i ∈ s, Steps.point (L.x W n) (L.y W n) i) * L.x W n ^ k) := by
    induction k with
    | succ k ih => rw [pow_succ', mul_left_comm]; exact succ ih none
    | zero => induction s using Finset.cons_induction with
      | empty => exact ⟨by simpa using SetLike.one_mem_graded _, fun _ _ _ m => GradedSubmodules.act_mem _ m _ _⟩
      | cons i s _ ih => rw [prod_cons, card_cons, mul_assoc]; exact succ ih (some i)
  rw [Pi.sup_apply, GradedSubmodules.sup_apply]
  refine le_antisymm (fun v m => ?_) (sup_le (le_trans ?_ (L.big_mono (N := fun _ => Ker) (fun j => by rw [Leg.small, L.fibre_single]; exact le_sup_left) n b))
    ((L.big_eq.ge.trans' le_sup_right) n b))
  · obtain ⟨w, m, near⟩ := (mem_big e).1 m
    choose! x p y q eq using fun j l => Submodule.mem_sup.1 (m j l)
    have := add_mem near (((L.isSteady W n c).sum_mem_iff (w := y) (sub_add_cancel ..) e).2 fun j l => Submodule.mem_sup_right (q j l))
    rw [← sum_congr rfl fun j l => congrArg _ (eq j l)] at this
    simp only [map_add, sum_add_distrib, ← sub_sub, sub_add_cancel] at this
    exact Submodule.mem_sup.2 ⟨_, sum_mem fun j l => (by simpa only [card_erase_of_mem l, card_range] using! all ((range (K + 1)).erase j) k : Fine (K + k) _).2 b e _ (p j l),
      _, this, add_sub_cancel ..⟩
  subst e
  exact (pencilSpan_monomials L n a _).trans (iSup₂_le fun i l => Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_comap.2 (monomial_mem (A := Ker n) (L.x_mem W n) (L.y_mem W n) rfl l m))

theorem falls_of_small {m k C : ℝ} {u : ι → ℕ → ℝ} (p : 0 ≤ k) (l : k < m) (h : ∀ᶠ n in F.𝒰, ∀ i, u n i ∈ Set.Icc 0 (k ^ i * (C * W.unit n))) : Falls W m (-u · ·) := fun η q => by
  have m0 := p.trans_lt l
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p m0.le) ((div_lt_one m0).2 l)).mul_const C).eventually_le_const (by rwa [zero_mul] : _ < η)] with j small
  refine h.mono fun n h => .of_forall fun i => ?_
  have := W.pos n
  grw [← (h i).1, (h j).2, ← small, div_pow]; apply le_of_eq; ring

theorem dim_pencil (x : F.Axis) (one : x.r = 1) (t : ℚ≥0) (i : ℕ) {n} {a : Deg H} (c : IsConvex a.1) :
    Model.dim (W.M n) (a + F.deg (x.i.by (2 ^ (i + 1) * t)) n) = 2 * Model.dim (W.M n) (a + F.deg (x.i.by (2 ^ i * t)) n) - Model.dim (W.M n) a := by
  have := divides_vertex (W := W) x (2 ^ i * t) n
  generalize (fun j => (W.vertex x (2 ^ i * t) j).1 n) = z at this
  revert z; rw [one]; intro z h
  rw [← h.pencil (W.isTame.regular n) c (F.convex_deg ..), add_assoc a, ← F.deg_add, ← Pi.single_add, pow_succ', mul_assoc, two_mul, add_sub_cancel_left]

theorem dim_nonneg (n a) : 0 ≤ Model.dim (W.M n) a := ENNReal.toReal_nonneg

theorem exists_dim_le {a : ι → Deg H} (h : F.Below a) : ∃ C, ∀ᶠ n in F.𝒰, Model.dim (W.M n) (a n) ≤ C * W.unit n :=
  (W.bounded h).imp fun _ k => k.mono fun n k => (div_le_iff₀ (W.pos n)).1 (term_top (E := W) a n ▸ k ⊤ ⊥)

variable (W) (w : ℚ≥0)

def line : Ruler W (Fin 2) where
  e i := Dir.slow.by (2 ^ i * w)
  succ i := by rw [← Pi.single_add]; congr 1; ring
  z _ := W.vertex F.slowAxis _
  onto i c := vertex_onto F.slowAxis rfl _ c (by simp only [F.deg_by]; push_cast; module)
  dim {a} h := have ⟨C, b⟩ := exists_dim_le (W := W) h
    ((Falls.of_le (u := fun n i => Model.dim (W.M n) (a n) - Model.dim (W.M n) (a n + F.deg (Dir.slow.by (2 ^ i * w)) n)) (by simp)
      (h.choose_spec.mono fun n c i => by simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith [dim_pencil (W := W) F.slowAxis rfl w i (n := n) c.1])).add
      (falls_of_small (C := C) (u := fun n _ => Model.dim (W.M n) (a n)) zero_le_one (by simp) (b.mono fun n l _ => ⟨dim_nonneg n _, by simpa⟩))).congr (by intros; ring)

def plane : Ruler W (Fin 2 × Fin 2) where
  e i := Dir.fast.by (2 ^ i * L.f) + Dir.slow.by (2 ^ i * w)
  succ i := by rw [add_add_add_comm, ← Pi.single_add, ← Pi.single_add]; congr 2 <;> ring
  z _ j := (W.vertex F.fastAxis _ j.2).mul (W.vertex F.slowAxis _ j.1)
  onto {n a} i c := by
    have e : a + F.deg (Dir.fast.by (2 ^ (i + 1) * L.f)) n + F.deg (Dir.slow.by (2 ^ i * w)) n + F.deg (Dir.slow.by (2 ^ i * w)) n =
      a + F.deg (Dir.fast.by (2 ^ (i + 1) * L.f) + Dir.slow.by (2 ^ (i + 1) * w)) n := by simp only [F.deg_add, F.deg_by]; push_cast; module
    rw [← vertex_onto F.slowAxis rfl _ (a := a + F.deg _ n) (Divisors.add_mem c (F.convex_deg ..)) e, iSup_prod, Sub.iSup_apply, Sub.iSup_apply]
    refine iSup_congr fun j => ?_
    simp only [Scalar.push_mul, ← (Endo.gc_push _).l_iSup]
    rw [Scalar.push_apply _ _ e, Scalar.push_apply _ _ e, vertex_onto F.fastAxis rfl _ (a := a + F.deg (Dir.slow.by (2 ^ i * w)) n) (Divisors.add_mem c (F.convex_deg ..))
      (by simp only [F.deg_by]; push_cast; module), Pi.top_apply, GradedSubmodules.top_apply]
  dim {a} h := by
    have side (x : F.Axis) (one : x.r = 1) (t : ℚ≥0) : Falls W 4 fun n i => -Model.dim (W.M n) (a n + F.deg (x.i.by (2 ^ i * t)) n) := by
      obtain ⟨C, b⟩ := exists_dim_le (W := W) (h.add (F.below_deg (x.i.by t)))
      refine falls_of_small (C := C) zero_le_two (by norm_num) ((b.and h.choose_spec).mono fun n k i => ⟨dim_nonneg n _, ?_⟩)
      induction i with
      | zero => simpa using k.1
      | succ i ih => rw [dim_pencil x one t i k.2.1, pow_succ (2 : ℝ)]; linarith [show 0 ≤ Model.dim (W.M n) (a n) from dim_nonneg n _]
    let D n (s t : ℚ≥0) := Model.dim (W.M n) (a n + F.deg (Dir.fast.by s) n) + Model.dim (W.M n) (a n + F.deg (Dir.slow.by t) n) -
      Model.dim (W.M n) (a n + F.deg (Dir.fast.by s) n + F.deg (Dir.slow.by t) n)
    have := ((Falls.of_le (u := fun n i => D n (2 ^ i * L.f) (2 ^ i * w)) four_pos (h.choose_spec.mono fun n c i => by
      have p := dim_pencil (W := W) F.slowAxis rfl w i (n := n) (a := a n + F.deg (Dir.fast.by (2 ^ (i + 1) * L.f)) n) (Divisors.add_mem c.1 (F.convex_deg ..))
      have q := dim_pencil (W := W) F.fastAxis rfl L.f i (n := n) (a := a n + F.deg (Dir.slow.by (2 ^ i * w)) n) (Divisors.add_mem c.1 (F.convex_deg ..))
      simp only [add_right_comm (a n) (F.deg (Dir.slow.by _) n)] at q; simp only [D]
      linarith [dim_pencil (W := W) F.slowAxis rfl w i (n := n) c.1, dim_pencil (W := W) F.fastAxis rfl L.f i (n := n) c.1,
        show 0 ≤ Model.dim (W.M n) (a n) from dim_nonneg n _])).add (side F.fastAxis rfl L.f)).add (side F.slowAxis rfl w)
    rw [show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 by norm_num]
    exact this.congr fun n i => by simp only [D, F.deg_add, add_assoc]; ring

variable {W}

theorem scales_slow (h : W.plain.Formula g N) {a} (m : F.Near g a) (t) : Scales W (fun n => xs ((N n).1 (a n + F.deg (Dir.slow.by t) n)) ⊥) ((1 + t / g .slow) * exc g ↓N ↓⊥) := by
  have p := h.isDef.has.pos
  rw [← (isLinear h).excess_add_slow_of_isLinear (.bot p)]
  exact ((h.add _).isTame.tendsto (.bot (p.add _)) (p.add _) (m.near_add (F.near_deg (Dir.slow.by t)))).congr fun n => by simp [term_eq]

theorem rational_pencilSpan (h : W.plain.Formula g Ker) : (plane W L w).Rational g fun i => (pencilSpan L)^[2 ^ i] Ker := by
  refine ⟨h.isDef.has.pos, fun i j => ?_, fun a m η p => .of_forall fun j => ?_⟩
  · refine (Scalar.push_mul ..).trans_le ((Scalar.push_le _ _).trans ?_)
    beta_reduce; rw [show (2 : ℚ≥0) ^ i = (2 ^ i : ℕ) by simp, push_vertex, pow_succ, mul_two, Function.iterate_add_apply]; exact push_le_pencilSpan L _ _ _
  have k := formula_pencilSpan L h (2 ^ j); have near := m.near_add (F.near_deg (L.up (2 ^ j)))
  have lim (i : ℕ) := scales_slow k near (2 ^ i * w)
  generalize (g + L.up (2 ^ j)) .slow = s at lim
  have z := excess_nonneg₃ (g + L.up (2 ^ j)) ↓((pencilSpan L)^[2 ^ j] Ker) ↓⊥
  generalize exc (g + L.up (2 ^ j)) ↓((pencilSpan L)^[2 ^ j] Ker) ↓⊥ = x at lim z
  filter_upwards [(((line W w).rational k).falls near).le (r := w / s * x + η / 4) (η := w / s * x + η / 2) (by simp) lim
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (div_pos p four_pos)).eventually_ge_atTop x |>.frequently.mono fun i l => by
      simp only [Fintype.card_fin]; push_cast; linear_combination l) (by linarith),
    Tendsto.eventually_const_le (sub_lt_self _ (half_pos p)) (lim j)] with n far low
  filter_upwards [far, eventually_ge_atTop j] with i far l
  have step (b : Deg H) (i) : xs (((pencilSpan L)^[2 ^ (i + 1)] Ker n).1 (a n + F.deg (L.up (2 ^ (i + 1))) n + b)) ⊥ ≤ 2 * xs (((pencilSpan L)^[2 ^ i] Ker n).1 (a n + F.deg (L.up (2 ^ i)) n + b)) ⊥ := by
    have e : a n + F.deg (L.up (2 ^ i)) n + b + F.deg (L.up (2 ^ i)) n = a n + F.deg (L.up (2 ^ (i + 1))) n + b := by simp only [L.deg_up]; module
    refine (relLength_mono₂ (pencilSpan_le L Ker (a := 2 ^ i) (b := 2 ^ i) (by omega) n _) le_rfl).trans ?_
    rw [Pi.sup_apply, GradedSubmodules.sup_apply, (W.vertex F.fastAxis _ 0).push_apply _ e, (W.vertex F.fastAxis _ 1).push_apply _ e, show 2 ^ (i + 1) - 2 ^ i = 2 ^ i by rw [pow_succ, mul_two, Nat.add_sub_cancel], two_mul]
    exact (relLength_sup_le₂ ..).trans (add_le_add ((relLength_map_left ..).trans_le (relLength_mono₂ le_rfl bot_le)) ((relLength_map_left ..).trans_le (relLength_mono₂ le_rfl bot_le)))
  have anti := antitone_nat_of_succ_le (f := fun k => xs (((pencilSpan L)^[2 ^ k] Ker n).1 (a n + F.deg (L.up (2 ^ k)) n + F.deg (Dir.slow.by (2 ^ i * w)) n)) ⊥ / 2 ^ k)
    (fun k => by grw [step, pow_succ' (2 : ℝ), mul_div_mul_left _ _ two_ne_zero]) l
  have row i : (plane W L w).row a n i = a n + F.deg (L.up (2 ^ i)) n + F.deg (Dir.slow.by (2 ^ i * w)) n := by simp [Ruler.row, plane, Leg.up, F.deg_add, add_assoc]
  have u := W.pos n
  replace anti := anti.trans (div_le_div_of_nonneg_right far (by positivity)); rw [le_div_iff₀ u] at low
  rw [row, row, show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow, ← div_div]
  refine (div_le_div_of_nonneg_right anti (by positivity)).trans (le_trans ?_ (add_le_add (div_le_div_of_nonneg_right low (by positivity)) le_rfl))
  have one : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  simp only [Fintype.card_fin]; push_cast; rw [mul_div_assoc (2 ^ j : ℝ)]; generalize (w / s : ℝ) = c
  field_simp; nlinarith [mul_le_mul_of_nonneg_left one p.le]

end FormsAsCovers.Summit.Products.Generic
