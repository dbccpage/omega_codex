import Gln.GaussianModel.RankTwo.Foundations.Cuts.Dimension
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Separation

noncomputable section
namespace RankTwoForms.Descent.Rectangles
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Samp
variable {K : Lin} [Tensor K] {P : Type} {w v : Weight P} {F G R V V' : Samp K P} {κ Λ Λ' μ t t' x c ε ε' : ℝ}

structure Level (w : Weight P) (F : Samp K P) : Prop where
  pos : 0 < w F.rank
  hasRank : F.HasRank w (w F.rank)

def dim (w v : Weight P) (κ : ℝ) (F : Samp K P) (Λ : ℝ) : ℝ := F.hull v (κ * Λ) / (κ * w F.rank)

def Wide (w : Weight P) (R V : Samp K P) (t ε : ℝ) : Prop := R.HasCut w V (t / w V.rank) (w R.rank) ε

theorem rankLE_of_le (h : F.RankLE w x) (l : v ≤ w) : F.RankLE v x :=
  le_antisymm ((l _ (by fun_prop) fun _ => posPart_nonneg _).trans h.le) (F.surplus_nonneg v x)

namespace Level

theorem mean_mul (g : Level w G) (F : Samp K P) : w (F * G).rank = w F.rank * w G.rank := g.hasRank.mean_mul F

theorem of_hasRank [w.IsMean] (h : F.HasRank w x) (p : 0 < x) : Level w F := by constructor <;> simpa [h.mean_eq]

theorem one [w.IsMean] : Level w (1 : Samp K P) := of_hasRank .one one_pos

theorem mul (f : Level w F) (g : Level w G) : Level w (F * G) := by
  constructor <;> rw [g.mean_mul]
  exacts [mul_pos f.pos g.pos, f.hasRank.mul g.hasRank]

theorem pow [w.IsMean] (f : Level w F) (n : ℕ) : Level w (F ^ n) := of_hasRank (f.hasRank.pow n) (pow_pos f.pos n)

theorem cell (f : Level w F) (l : v ≤ w) : F.HasRank v (w F.rank) :=
  ⟨rankLE_of_le f.hasRank.le l, le_antisymm ((l _ (by fun_prop) fun _ => posPart_nonneg _).trans (le_of_eq f.hasRank.ge)) (F.shortfall_nonneg v _)⟩

theorem hull_eq (f : Level w F) (k : 0 < κ) (v : Weight P) (Λ : ℝ) : F.hull v (κ * Λ) = κ * w F.rank * dim w v κ F Λ :=
  (mul_div_cancel₀ _ (mul_pos k f.pos).ne').symm

theorem dim_le (f : Level w F) (k : 0 < κ) (l : v ≤ w) (Λ : ℝ) : dim w v κ F Λ ≤ v.mass * Λ := by
  rw [dim, div_le_iff₀ (mul_pos k f.pos)]
  grw [hull_le_mul, (f.cell l).mean_eq]; linarith

theorem le_dim_iff (f : Level w F) (k : 0 < κ) (l : v ≤ w) : v.mass * Λ - ε ≤ dim w v κ F Λ ↔ F.deficit v (κ * Λ) ≤ ε * κ * w F.rank := by
  rw [dim, le_div_iff₀ (mul_pos k f.pos), deficit, (f.cell l).mean_eq]
  constructor <;> intro <;> linarith

theorem le_dim [w.IsMean] (f : Level w F) (k : 0 < κ) (l : v ≤ w) (h : Λ - ε ≤ dim w w κ F Λ) (p : 0 ≤ Λ := by positivity) :
    v.mass * Λ - ε ≤ dim w v κ F Λ :=
  (f.le_dim_iff k l).2 ((F.deficit_le_of_le l).trans ((f.le_dim_iff k le_rfl).1 (by simpa using h)))

end Level

theorem dim_nonneg (k : 0 < κ) (p : 0 ≤ Λ := by positivity) : 0 ≤ dim w v κ F Λ := div_nonneg (F.hull_nonneg v) (mul_nonneg k.le (F.mean_rank_nonneg w))

theorem dim_mono (k : 0 < κ) (l : Λ ≤ Λ') : dim w v κ F Λ ≤ dim w v κ F Λ' := by have := F.mean_rank_nonneg w; unfold dim; gcongr

theorem hasCut_cell [w.IsMean] (h : R.HasCut w V t x ε) (u : Level w V) (l : v ≤ w) (e : ε ≤ ε' * v.mass) (p : 0 ≤ ε' := by positivity) :
    R.HasCut v V t x ε' := by
  have := h.generates.pos; have := u.pos
  obtain ⟨k, Y, s, c, g⟩ := h
  have := c.pos
  refine ⟨rankLE_of_le k l, Y, s, (c.of_weight (r := 1) fun f b p => by simpa using l f b p).mono le_rfl ?_, g.pos, p, rankLE_of_le g.rankLE l,
    ((l _ (by fun_prop) fun _ => posPart_nonneg _).trans g.shortfall_le).trans ?_⟩
  · rw [(u.cell l).mean_eq]; linear_combination x * w V.rank * e
  · rw [Weight.IsMean.mass_eq (w := w)]; linear_combination s * x * e

section
variable [Complete K] [IsRich K]

theorem dim_le_mul (k : 0 < κ) (l : v ≤ w) (f : Level w F) (g : Level w G) (Λ : ℝ) (p : 0 ≤ Λ := by positivity) :
    dim w v κ F Λ ≤ dim w v κ (G * F) Λ := by
  have h := (g.cell l).ge.mul_hull_le (Λ := κ * Λ) F
  rw [f.hull_eq k, (g.mul f).hull_eq k, f.mean_mul] at h
  exact le_of_mul_le_mul_left (by linarith) (mul_pos k (mul_pos g.pos f.pos))

theorem Level.multLE (f : Level w F) (k : 0 < κ) (h : dim w v κ F μ ≤ dim w v κ F Λ + (μ - Λ) * ε) (lt : Λ < μ) (p : 0 ≤ μ := by positivity) :
    F.MultLE v (κ * μ) (ε * w F.rank) :=
  have := f.pos
  multLE_of_hull (Λ := κ * Λ) (by rw [f.hull_eq k, f.hull_eq k]; linear_combination κ * w F.rank * h) (by gcongr)

theorem Wide.newton [w.IsMean] (h : Wide w R V t ε) (k : 0 < κ) (l : v ≤ w) (r : Level w R) (u : Level w V) (f : Level w F) (Λ Λ' : ℝ)
    (p : 0 ≤ Λ := by positivity) (p' : 0 ≤ Λ' := by positivity) (t0 : 0 ≤ t := by positivity) :
    dim w v κ F Λ + t * dim w v κ (F * V) Λ' ≤ dim w v κ (R * F) (Λ + t * Λ') + ε * (Λ + 2 * t * Λ') := by
  have := h.generates.nonneg; have := r.pos; have := u.pos; have := f.pos
  obtain m | m := v.mass_nonneg.eq_or_lt
  · grw [f.dim_le k l, (f.mul u).dim_le k l, ← dim_nonneg k, ← m]; simp; positivity
  have n := (hasCut_cell h u l (div_mul_cancel₀ ε m.ne').ge).newton (u.cell l).le (f.cell l).le (κ * Λ) (κ * Λ')
  rw [show κ * Λ + t / w V.rank * w V.rank * (κ * Λ') = κ * (Λ + t * Λ') by field_simp, f.hull_eq k, (f.mul u).hull_eq k, (r.mul f).hull_eq k,
    u.mean_mul, f.mean_mul] at n
  refine le_of_mul_le_mul_left (a := κ * w R.rank * w F.rank) ?_ (by positivity)
  convert n using 1 <;> field_simp

end

def block (V : Samp K P) (δ a : ℝ) : Samp K P := V ^ ⌊a / δ⌋₊

variable (K P) in
structure Fibres where
  w : Weight P
  [isMean : w.IsMean]
  Deg (F : Samp K P) (a b : ℝ) : Prop
  level {F a b} : Deg F a b → Level w F
  nonneg {F a b} : Deg F a b → 0 ≤ a ∧ 0 ≤ b
  mono {F a b a' b'} : Deg F a b → a ≤ a' → b ≤ b' → Deg F a' b'
  one : Deg 1 0 0
  mul {F G a b a' b'} : Deg F a b → Deg G a' b' → Deg (F * G) (a + a') (b + b')
  (V V' : ℝ × ℝ → Samp K P)
  size (p) : (V p).size = 1 ∧ (V' p).size = 1
  rank (p z) : (V p).rank z = 1 / 2 ∧ (V' p).rank z = 1 / 2
  deg {p} : 0 < p.1 → 0 < p.2 → Deg (V p) p.1 (p.1 / p.2) ∧ Deg (V' p) (p.1 / p.2) p.1

attribute [instance] Fibres.isMean

abbrev curryNhdsZeroAtTop : Filter (ℝ × ℝ) := (𝓝[>] 0).curry atTop

theorem eventually_fst_mem_Ioc_and_lt_snd (e : 0 < ε) (c : ℝ) : ∀ᶠ p in curryNhdsZeroAtTop, p.1 ∈ Set.Ioc 0 ε ∧ c < p.2 :=
  eventually_curry_iff.2 (Eventually.mono (Ioc_mem_nhdsGT e) fun _ h => (eventually_gt_atTop c).mono fun _ k => ⟨h, k⟩)

namespace Fibres
variable (B : Fibres K P) {p : ℝ × ℝ} {a b a' b' A : ℝ}

abbrev swap : Fibres K P where
  w := B.w
  Deg F a b := B.Deg F b a
  level := B.level
  nonneg h := (B.nonneg h).symm
  mono h a b := B.mono h b a
  one := B.one
  mul := B.mul
  V := B.V'
  V' := B.V
  size p := (B.size p).symm
  rank p z := (B.rank p z).symm
  deg a b := (B.deg a b).symm

abbrev fst (p : ℝ × ℝ) (a : ℝ) : Samp K P := block (B.V p) p.1 a

abbrev snd (p : ℝ × ℝ) (a : ℝ) : Samp K P := block (B.V' p) p.1 a

@[simp] theorem size_fst : (B.fst p a).size = 1 := by simp [block, B.size]

theorem mean_fst : B.w (B.fst p a).rank = (1 / 2) ^ ⌊a / p.1⌋₊ := by
  simpa using (HasRank.of_forall (w := B.w) (X := B.fst p a) (x := (1 / 2) ^ ⌊a / p.1⌋₊) (by simp [block, B.rank])).mean_eq

theorem level_fst (p a) : Level B.w (B.fst p a) := (Level.of_hasRank (.of_forall fun z => (B.rank p z).1) (by simp)).pow _
theorem level_snd (p a) : Level B.w (B.snd p a) := B.swap.level_fst p a

theorem pow (h : B.Deg F a b) (n : ℕ) : B.Deg (F ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using B.one
  | succ n ih => simpa [add_mul, pow_succ] using B.mul ih h

theorem deg_fst (a0 : 0 ≤ a) (e : 0 < ε) : ∀ᶠ p in curryNhdsZeroAtTop, B.Deg (B.fst p a) a ε := by
  filter_upwards [eventually_fst_mem_Ioc_and_lt_snd one_pos (a / ε)] with p ⟨⟨h, _⟩, k⟩
  have r : 0 < p.2 := k.trans_le' (by positivity)
  have n : ⌊a / p.1⌋₊ * p.1 ≤ a := (le_div_iff₀ h).1 (Nat.floor_le (by positivity))
  exact B.mono (B.pow (B.deg h r).1 _) n (by grw [← mul_div_assoc, n]; exact (div_le_comm₀ e r).1 k.le)

theorem deg_snd (a0 : 0 ≤ a) (e : 0 < ε) : ∀ᶠ p in curryNhdsZeroAtTop, B.Deg (B.snd p a) ε a := B.swap.deg_fst a0 e

theorem thin_fst (a0 : 0 < a) (e : 0 < ε) : ∀ᶠ p in curryNhdsZeroAtTop, B.w (B.fst p a).rank ≤ ε := by
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one e one_half_lt_one
  filter_upwards [eventually_fst_mem_Ioc_and_lt_snd (ε := a / (n + 1)) (by positivity) 0] with p ⟨⟨p0, k⟩, _⟩
  rw [mean_fst]
  exact (pow_le_pow_of_le_one (by simp) one_half_lt_one.le (Nat.le_floor (by linarith [(le_div_comm₀ p0 (by positivity)).1 k]))).trans h.le

structure Flat (p : ℝ × ℝ) (A ε : ℝ) (T : Samp K P) (κ : ℝ) : Prop where
  pos : 0 < κ
  deg : B.Deg T ε ε
  low : ∀ a ∈ Set.Icc 0 A, ∀ b ∈ Set.Icc 0 A, a * b - ε ≤ dim B.w B.w κ (T * B.fst p a * B.snd p b) (a * b)

def HasWideGeneratingCuts : Prop := ∀ t > 0, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ p in curryNhdsZeroAtTop, ∃ R, B.Deg R (t + ε) 1 ∧ Wide B.w R (B.fst p a) (t / a) ε

variable {B}

theorem Flat.swap {T} (h : B.Flat p A ε T κ) : B.swap.Flat p A ε T κ :=
  ⟨h.pos, h.deg, fun a m b n => by rw [mul_comm a, mul_right_comm]; exact h.low b n a m⟩

end Fibres
end RankTwoForms.Descent.Rectangles
