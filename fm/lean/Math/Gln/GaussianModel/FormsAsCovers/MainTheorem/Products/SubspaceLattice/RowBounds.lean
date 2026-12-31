import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PowerFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {g : Point} {a b δ : ι → Deg H}

def Point.Pos (g : Point) : Prop := ∀ i, 0 < g i

theorem Point.Pos.add (h : g.Pos) (e) : (g + e).Pos := fun i => (h i).trans_le le_self_add

theorem Point.Pos.exists_le (h : g.Pos) : ∃ t > 0, ∀ i, t < g i := by
  obtain ⟨i, k⟩ := have : Nonempty Dir := ⟨.one⟩; Finite.exists_min g
  obtain ⟨t, p, l⟩ := exists_between (h i)
  exact ⟨t, p, fun j => l.trans_le (k j)⟩

namespace Frame

variable (F)

abbrev Null (f : ι → ℝ) : Prop := Tendsto f F.𝒰 (𝓝 0)

theorem exists_null : ∃ f : ι → ℝ, F.Null f ∧ ∀ n, 0 < f n :=
  let ⟨_, h⟩ := F.count; ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat.comp h, fun _ => Nat.one_div_pos_of_nat⟩

def Below (a : ι → Deg H) : Prop := ∃ K : ℝ, ∀ᶠ n in F.𝒰, IsConvex (a n).1 ∧ IsConvex (K • F.deg 1 n - a n).1

def Above (a : ι → Deg H) : Prop := ∃ μ > (0 : ℝ), ∀ᶠ n in F.𝒰, IsConvex (a n - μ • F.deg 1 n).1

theorem convex_sub {e : Point} {s t : ℝ} (h : ∀ i, s * g i ≤ t * e i) (n) : IsConvex (t • F.deg e n - s • F.deg g n).1 := by
  simp only [deg, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul, Submodule.coe_sum]
  exact (convex P).Convex.sum_mem fun i _ => Divisors.smul_mem (sub_nonneg.2 (h i)) (F.convex_dir i n)

theorem below_deg (g) : F.Below (F.deg g) :=
  let ⟨K, h⟩ := Finite.exists_le fun i => (g i : ℝ)
  ⟨K, .of_forall fun n => ⟨F.convex_deg g n, conv (F.convex_sub (g := g) (e := 1) (s := 1) (t := K) (by simpa) n)⟩⟩

@[simp] theorem deg_zero (n) : F.deg 0 n = 0 := by simp [deg]

variable {F}

theorem Below.add : F.Below a → F.Below b → F.Below (a + b) := fun ⟨K, h⟩ ⟨L, k⟩ =>
  ⟨K + L, (h.and k).mono fun _ c => ⟨Divisors.add_mem c.1.1 c.2.1, conv (Divisors.add_mem c.1.2 c.2.2)⟩⟩

theorem tiny_zero : F.Tiny 0 := by simpa [Near] using F.near_deg 0

theorem Tiny.neg (h : F.Tiny a) : F.Tiny (-a) := fun θ p => (h θ p).mono fun _ c => ⟨conv c.2, conv c.1⟩

theorem Tiny.congr (h : F.Tiny a) (e : ∀ n, b n = a n := by intro; (try simp [Frame.deg_add]) <;> abel) : F.Tiny b := funext e ▸ h

theorem Tiny.nsmul (h : F.Tiny a) (j : ℕ) : F.Tiny (j • a) := by
  induction j with
  | zero => simpa using tiny_zero
  | succ j k => exact succ_nsmul a j ▸ k.add h

theorem Tiny.below (h : F.Tiny δ) (c : ∀ n, IsConvex (δ n).1) : F.Below δ := ⟨1, (h 1 one_pos).mono fun n k => ⟨c n, k.2⟩⟩

theorem Tiny.above (h : F.Near g a) (p : g.Pos) : F.Above a := by
  obtain ⟨t, z, l⟩ := p.exists_le
  exact ⟨t / 2, by positivity, (h (t / 2) (by positivity)).mono fun n c =>
    conv (Divisors.add_mem c.1 (F.convex_sub (g := 1) (e := g) (s := t) (t := 1) (fun i => by simpa using (l i).le) n))⟩

theorem Above.isConvex : F.Above a → ∀ᶠ n in F.𝒰, IsConvex (a n).1 :=
  fun ⟨_, p, h⟩ => h.mono fun n c => conv (Divisors.add_mem c (Divisors.smul_mem p.le (F.convex_deg 1 n)))

theorem Tiny.near_below (h : F.Near g a) (p : g.Pos) : F.Below a :=
  let ⟨K, k⟩ := F.below_deg g
  ⟨K + 1, (h.above p).isConvex.and ((k.and (h 1 one_pos)).mono fun _ c => conv (Divisors.add_mem c.1.2 c.2.2))⟩

theorem Tiny.exists_convex (h : F.Tiny a) : ∃ δ, F.Tiny δ ∧ ∀ n, IsConvex (δ n).1 ∧ IsConvex (δ n + a n).1 := by
  obtain ⟨f, z, p⟩ := F.exists_null
  let S n := {θ : ℝ | 0 ≤ θ ∧ IsConvex (θ • F.deg 1 n + a n).1}
  have ne n : (S n).Nonempty := by
    obtain ⟨c, p, k⟩ := F.ample n
    obtain ⟨m, l⟩ := (Tests.Space.eventually_convex (a n)).exists
    have r := F.convex_sub (g := Dir.rest.by 1) (e := 1) (s := 1) (t := 1) (fun i => by cases i <;> simp) n
    rw [deg_by] at r
    exact ⟨m / c, by positivity, conv (Divisors.add_mem l (Divisors.smul_mem (c := m / c) (by positivity) (Divisors.add_mem k r))) (by
      simp [dir, Tests.Space.polar, smul_sub, smul_smul, p.ne', -nsmul_eq_mul]; module)⟩
  choose θ m l using fun n => exists_lt_of_csInf_lt (ne n) (lt_add_of_pos_right _ (p n))
  refine ⟨fun n => θ n • F.deg 1 n, fun t q => ?_, fun n => ⟨Divisors.smul_mem (m n).1 (F.convex_deg 1 n), (m n).2⟩⟩
  filter_upwards [h _ (half_pos q), z.eventually_lt_const (half_pos q)] with n c s
  have := csInf_le (s := S n) ⟨0, fun _ => And.left⟩ ⟨(half_pos q).le, c.1⟩
  exact ⟨conv (Divisors.smul_mem (add_nonneg q.le (m n).1) (F.convex_deg 1 n)), conv (Divisors.smul_mem (c := t - θ n) (by linarith [l n]) (F.convex_deg 1 n))⟩

theorem null_of_mul_le {f : ι → ℝ} {C : ℝ} (z : ∀ n, 0 ≤ f n) (h : ∀ m : ℕ, ∀ᶠ n in F.𝒰, m * f n ≤ C) : F.Null f :=
  tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (z n), fun ε p => by
    obtain ⟨m, l⟩ := exists_lt_nsmul p C
    exact (h m).mono fun _ k => lt_of_mul_lt_mul_left (k.trans_lt (nsmul_eq_mul m ε ▸ l)) m.cast_nonneg⟩

end Frame

theorem exists_upper (d : ℕ) {μ : ℝ} (p : 0 < μ) (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {X : Summit.Model P d} {Y : X.Over} {M : Y.Mod H} [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)]
    {h a b : Deg H}, Model.Over.IsRegular M → IsConvex h.1 → IsConvex (a - μ • h).1 → IsConvex (K • h - b).1 → IsConvex (b - a).1 →
      ∀ {N : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)}, (∀ a b x, (∀ y, Commute x y) → N a ≤ (N b).comap (M.act a b x).hom) → xs ⊤ (N b) ≤ C * xs ⊤ (N a) := by
  obtain ⟨m, l⟩ := exists_lt_nsmul p (d * K)
  refine ⟨(d + 1) ^ (m + 1), by positivity, fun reg c u v w _ N => relLength_top_le_pow_mul reg N m.succ_pos ?_ w⟩
  exact conv (Divisors.add_mem (Divisors.add_mem (Divisors.smul_mem (c := m + 1 + d) (by positivity) u) (Divisors.smul_mem d.cast_nonneg v))
    (Divisors.smul_mem (c := (m + 1 + d) * μ - d * K) (by rw [nsmul_eq_mul] at l; nlinarith [d.cast_nonneg (α := ℝ)]) c)) (by push_cast; module)

namespace Stage

variable (E : Stage F)

instance (n a) : IsLat (E.Y n).C ((E.M n).obj a) := (E.isTame.plain n).space a

variable {E} {N A N' A' : E.Sub} {n : ι}

theorem term_eq (a) (N A : E.Sub) (n) : term a N A n = xs ((N n).1 (a n)) ((A n).1 (a n)) / E.unit n := rfl

theorem term_nonneg (a) (N A : E.Sub) (n) : 0 ≤ term a N A n := div_nonneg (relLength_nonneg ..) (E.pos n).le

theorem term_mono (h : N ≤ N') (k : A' ≤ A) (a n) : term a N A n ≤ term a N' A' n := div_le_div_of_nonneg_right (relLength_mono₂ (h n _) (k n _)) (E.pos n).le

theorem term_top (a n) : term a (⊤ : E.Sub) ⊥ n = dim (E.M n) (a n) / E.unit n := by
  rw [← Model.reach_one]; simp [term, Model.reach, of_one]

theorem term_lower (N : E.Sub) (c : IsConvex (a n).1) (k : IsConvex (b n - a n).1) : term a N ⊥ n ≤ (d + 1) * term b N ⊥ n :=
  (div_le_div_of_nonneg_right (relLength_bot_le_succ_mul (E.isTame.regular n) (fun a b x _ => (N n).2 a b x) c k) (E.pos n).le).trans_eq (mul_div_assoc ..)

variable (E)

theorem exists_term_upper (g) {μ : ℝ} (p : 0 < μ) (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ (a b : ι → Deg H) {n}, IsConvex (a n - μ • F.deg g n).1 → IsConvex (K • F.deg g n - b n).1 →
    IsConvex (b n - a n).1 → ∀ N : E.Sub, term b ⊤ N n ≤ C * term a ⊤ N n :=
  (exists_upper (H := H) d p K).imp fun _ h => ⟨h.1, fun _ _ n u v w N =>
    (div_le_div_of_nonneg_right (h.2 (E.isTame.regular n) (F.convex_deg g n) u v w fun a b x _ => (N n).2 a b x) (E.pos n).le).trans_eq (mul_div_assoc ..)⟩

theorem exists_term_le (g) (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ (a : ι → Deg H) {n}, IsConvex (a n).1 → IsConvex (K • F.deg g n - a n).1 →
    term a (⊤ : E.Sub) ⊥ n ≤ C * term (F.deg g) (⊤ : E.Sub) ⊥ n := by
  obtain ⟨C, z, h⟩ := E.exists_term_upper g one_pos (|K| + 1)
  have o : IsConvex (0 : P → ℝ) := (convex P).Convex.zero_mem
  refine ⟨(d + 1) * C, by positivity, fun a n c k => (term_lower (b := (|K| + 1) • F.deg g) ⊤ c ?_).trans ?_⟩
  · exact conv (Divisors.add_mem k (Divisors.smul_mem (c := |K| + 1 - K) (by linarith [le_abs_self K]) (F.convex_deg g n)))
  · rw [mul_assoc]; gcongr
    exact h _ _ (conv o) (conv o) (conv (Divisors.smul_mem (abs_nonneg K) (F.convex_deg g n))) ⊥

theorem bounded (h : F.Below a) : ∃ C, ∀ᶠ n in F.𝒰, ∀ N A : E.Sub, term a N A n ≤ C := by
  obtain ⟨K, h⟩ := h
  obtain ⟨C, z, k⟩ := E.exists_term_le 1 K
  obtain ⟨B, b⟩ := E.isTame.bounded
  refine ⟨C * B, (h.and b).mono fun n c N A => (term_mono (E := E) le_top bot_le a n).trans ((k a c.1.1 c.1.2).trans ?_)⟩
  gcongr; rw [term_top, div_le_iff₀ (E.pos n)]; exact c.2

theorem null_face (z : g .slow = 0) : F.Null (term (F.deg g) (⊤ : E.Sub) ⊥) := by
  obtain ⟨K, h⟩ := Finite.exists_le fun i => (g i : ℝ)
  obtain ⟨C, -, k⟩ := E.exists_term_le (Function.update 1 .slow 0) K
  refine squeeze_zero (term_nonneg _ _ _) (fun n => k _ (F.convex_deg g n) ?_) (by simpa [term_top] using E.isTame.linear.const_mul C)
  exact conv (F.convex_sub (g := g) (e := Function.update 1 .slow 0) (s := 1) (t := K) (fun i => by cases i <;> simp [h, z]) n)

structure Central (δ : ι → Deg H) where
  z (n : ι) : Subring.center (E.Y n).Ring
  mem (n : ι) : (z n).1 ∈ (E.Y n).all.sec (δ n)

theorem exists_central (c : ∀ n, IsConvex (δ n).1) : ∃ x : E.Central δ, ∀ n, IsUnit (x.z n).1 := by
  choose z m u using fun n => (E.Y n).exists_central (c n)
  exact ⟨⟨z, m⟩, u⟩

namespace Central

variable {E} (x : E.Central δ)

def u (n : ι) : Shifted (E.M n) (δ n) := .central _ _ ((E.Y n).all.cen (δ n) (x.z n))

def push (N : E.Sub) : E.Sub := fun n => (x.u n).map (N n)

def ker : E.Sub := fun n => (x.u n).comap ⊥

theorem index (a n) : term a x.ker ⊥ n + term (a + δ) (⊤ : E.Sub) ⊥ n = term (a + δ) ⊤ (x.push ⊤) n + term a (⊤ : E.Sub) ⊥ n := by
  simp only [term_eq, ← add_div]; congr 1
  have := relLength_index ((x.u n).app (a n) (a n + δ n))
  rwa [← Submodule.map_top, ← GradedSubmodules.top_apply (M := E.M n) (a n), ← (x.u n).map_apply rfl] at this

theorem sum_index (a n) (m : ℕ) : ∑ j ∈ .range m, term (a + j • δ) x.ker ⊥ n + term (a + m • δ) (⊤ : E.Sub) ⊥ n =
    ∑ j ∈ .range m, term (a + (j + 1) • δ) ⊤ (x.push ⊤) n + term a (⊤ : E.Sub) ⊥ n := by
  induction m with
  | zero => simp
  | succ m h => rw [Finset.sum_range_succ, Finset.sum_range_succ, succ_nsmul δ m, ← add_assoc a]; linarith [x.index (a + m • δ) n]

variable (t : F.Tiny δ) (c : ∀ n, IsConvex (δ n).1) (inv : ∀ n, IsUnit (x.z n).1)
include t inv

theorem null_first : F.Null (term (F.deg 1) x.ker ⊥) := by
  obtain ⟨m, κ, p, h⟩ := E.isTame.tame
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (term_nonneg ..), fun ε q => ?_⟩
  have lim : Tendsto (fun θ : ℝ => m * θ ^ κ) (𝓝[>] 0) (𝓝 0) :=
    (((Real.continuous_rpow_const p.le).const_mul m).tendsto' _ _ (by simp [p.ne'])).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, l, i⟩ := ((lim.eventually_lt_const q).and (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [h, t θ i.1] with n k c
  have fin : elen ((E.M n).obj (F.deg 1 n)) ≠ ⊤ := Rk_finite ⊤ ⊥
  have := (k θ i).anti fin c.2 _ (x.mem n) (inv n)
  have e := Model.ker_eq (b := F.deg 1 n + δ n) (s := (x.z n).1) fin
  rw [add_sub_cancel_left] at e
  exact ((div_le_iff₀ (E.pos n)).2 (e.trans_le (by linarith))).trans_lt l

include c

theorem null_coker (up : F.Above a) (down : F.Below a) : F.Null (term a ⊤ (x.push ⊤)) := by
  obtain ⟨μ, p, l, up⟩ : ∃ μ > (0 : ℝ), 2 * μ ≤ 1 ∧ ∀ᶠ n in F.𝒰, IsConvex (a n - (2 * μ) • F.deg 1 n).1 := by
    obtain ⟨μ, p, h⟩ := up
    exact ⟨min μ 1 / 2, by positivity, by linarith [min_le_right μ 1],
      h.mono fun n c => conv (Divisors.add_mem c (Divisors.smul_mem (sub_nonneg.2 (min_le_left μ 1)) (F.convex_deg 1 n)))⟩
  obtain ⟨K, down⟩ := down
  obtain ⟨C, z, h⟩ := E.exists_term_upper 1 p K
  obtain ⟨B, bound⟩ := E.bounded (F.below_deg 1)
  have cj (j : ℕ) n : IsConvex (j • δ n).1 := (convex P).Convex.nsmul_mem (c n) j
  have low (j : ℕ) : ∀ᶠ n in F.𝒰, ∀ N : E.Sub, term (μ • F.deg 1 + j • δ) N ⊥ n ≤ (d + 1) * term (F.deg 1) N ⊥ n := (t.nsmul j μ p).mono fun n k N =>
    term_lower N (Divisors.add_mem (Divisors.smul_mem p.le (F.convex_deg 1 n)) (cj j n))
      (conv (Divisors.add_mem k.2 (Divisors.smul_mem (sub_nonneg.2 l) (F.convex_deg 1 n))))
  refine Frame.null_of_mul_le (C := C * (1 + (d + 1) * B)) (term_nonneg _ _ _) fun m => ?_
  have sum := tendsto_finsetSum (.range m) fun j _ => squeeze_zero' (.of_forall (term_nonneg _ _ _)) ((low j).mono fun _ k => k x.ker)
    (by simpa using (x.null_first t inv).const_mul (d + 1 : ℝ))
  filter_upwards [up, down, bound, low m, sum.eventually_lt_const (u := 1) (by simp),
    (Finset.range m).eventually_all.2 fun j _ => t.nsmul (j + 1) μ p] with n u v b lm s all
  have := (Finset.range m).card_nsmul_le_sum _ _ fun j k => h (μ • F.deg 1 + (j + 1) • δ) a (conv (cj (j + 1) n)) v.2
    (conv (Divisors.add_mem u (all j k).2)) (x.push ⊤)
  rw [Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ z)
  linarith [x.sum_index (μ • F.deg 1) n m, term_nonneg (μ • F.deg 1) (⊤ : E.Sub) ⊥ n, lm ⊤, mul_le_mul_of_nonneg_left (b ⊤ ⊥) (d.cast_add_one_pos (α := ℝ)).le]

theorem null_ker (up : F.Above a) (down : F.Below a) : F.Null (term a x.ker ⊥) := by
  obtain ⟨B, bound⟩ := E.bounded down
  have cj (j : ℕ) n : IsConvex (j • δ n).1 := (convex P).Convex.nsmul_mem (c n) j
  refine Frame.null_of_mul_le (C := (d + 1) * (1 + B)) (term_nonneg _ _ _) fun m => ?_
  have sum := tendsto_finsetSum (.range m) fun j _ => x.null_coker t c inv (a := a + (j + 1) • δ)
    (up.imp fun _ h => ⟨h.1, h.2.mono fun n k => conv (Divisors.add_mem k (cj (j + 1) n))⟩) (down.add ((t.nsmul _).below (cj _)))
  filter_upwards [up.isConvex, bound, sum.eventually_lt_const (u := 1) (by simp)] with n u b s
  have := (Finset.range m).card_nsmul_le_sum _ _ fun j _ => term_lower (b := a + j • δ) x.ker u (conv (cj j n))
  rw [Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [x.sum_index a n m, term_nonneg (a + m • δ) (⊤ : E.Sub) ⊥ n, b ⊤ ⊥]

end Central

end Stage

end FormsAsCovers.Summit.Products.Lat
