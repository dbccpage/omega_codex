import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.WeakConvergenceOfLaws
import Gln.GaussianModel.Foundations.Laurent.Series.Completion

noncomputable section
namespace QuaternionForms.Limit
open GaussianFoundations.Laurent Set Function Filter Topology

variable {ι : Type} {U : Ultrafilter ι} {E : ι → Type} [∀ i, VField (E i)] {s r : ℝ}

theorem exists_diag [GaussianFoundations.Unbounded (U : Filter ι)] {a : ℕ → ∀ i, E i} (t : ∀ n, Tight U (a n))
    (h : ∀ s, ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ᶠ i in U, rks s (a n i - a m i) < ε) :
    ∃ m : ι → ℕ, Tight U (fun i => a (m i) i) ∧ ∀ s, ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ i in U, rks s (a n i - a (m i) i) ≤ ε := by
  let P (c : ℕ × ℚ × ℕ) (i m) := rks c.1 (a c.2.2 i - a m i) < c.2.1
  obtain ⟨m, k⟩ := GaussianFoundations.exists_diagonal (l := U.1) (p := fun c : {c // ∀ᶠ m in atTop, ∀ᶠ i in U, P c i m} => P c) fun S =>
    let ⟨m, e⟩ := (S.eventually_all.2 fun c _ => c.2).exists; (S.eventually_all.2 e).mono fun _ e => ⟨m, e⟩
  have e (s ε) (p : ε > 0) : ∀ᶠ n in atTop, ∀ᶠ i in U, rks s (a n i - a (m i) i) ≤ ε :=
    let ⟨q, p, l⟩ := exists_rat_btwn p
    (h ⌈s⌉₊ q p).mono fun n h => (k ⟨(⌈s⌉₊, q, n), h⟩).mono fun _ h => (rks_mono _ (Nat.le_ceil s)).trans (lt_trans h l).le
  refine ⟨m, .of_near (fun ε p => ?_) ((lies_pi.2 fun n => (t n).lies).of fun g e => funext fun i => congrFun₂ e (m i) i), e⟩
  obtain ⟨n, e⟩ := (e 0 ε p).exists
  exact ⟨a n, 0, t n, e.mono fun _ e => by rwa [rks_sub_comm]⟩

variable (U E) in
def tights : Subring (∀ i, E i) := ⟨⟨⟨⟨{a | Tight U.1 a}, Tight.mul⟩, Tight.one⟩, Tight.add, Tight.zero⟩, Tight.neg⟩

variable (U E) in
def Fam : Type := tights U E

namespace Fam

instance instRing : Ring (Fam U E) := inferInstanceAs (Ring (tights U E))
def get (a : Fam U E) : ∀ i, E i := a.1
instance : CoeFun (Fam U E) fun _ => ∀ i, E i := ⟨get⟩
def mk (a : ∀ i, E i) (t : Tight U a) : Fam U E := ⟨a, t⟩

variable (a b : Fam U E) {i : ι}

theorem tight : Tight U a.get := a.2
instance : SMul 𝔖 (Fam U E) := ⟨fun g a => mk _ (a.tight.smul g)⟩
@[ext] theorem ext {a b : Fam U E} (h : ∀ i, a i = b i) : a = b := Subtype.ext (funext h)
@[simp] theorem get_mk (a : ∀ i, E i) (t : Tight U a) : (mk a t).get = a := rfl
@[simp] theorem get_zero : (0 : Fam U E) i = 0 := rfl
@[simp] theorem get_one : (1 : Fam U E) i = 1 := rfl
@[simp] theorem get_add : (a + b) i = a i + b i := rfl
@[simp] theorem get_sub : (a - b) i = a i - b i := rfl
@[simp] theorem get_mul : (a * b) i = a i * b i := rfl
@[simp] theorem get_smul (g : 𝔖) : (g • a) i = g • a i := rfl

instance : MulSemiringAction 𝔖 (Fam U E) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by ext; simp
  smul_mul _ _ _ := by ext; simp

theorem lies_iff {S} {a : Fam U E} : Lies S a ↔ Lies S a.get := by simp only [Lies, Fam.ext_iff, funext_iff]; rfl

theorem get_apart {a b : Fam U E} (h : a ⫫ b) (i) : a i ⫫ b i :=
  h.imp fun _ h => ⟨Family.lies_apply (lies_iff.1 h.1) i, Family.lies_apply (lies_iff.1 h.2) i⟩

theorem choice (s : ℝ) {P : ∀ i, E i → Prop} (h : ∀ i, ∃ x, P i x) (k : ∀ (g : 𝔖) i x, g • a i = a i → P i x → P i (g • x))
    (l : ∀ i x, P i x → s ≤ v x) : ∃ b : Fam U E, ∀ i, P i (b i) :=
  let ⟨b, o, h⟩ := Family.choice a.tight.lies h k; ⟨mk b (.of_v (fun i => l i _ (h i)) o), h⟩

def rk (s : ℝ) (a : Fam U E) : ℝ := limUnder U fun i => rks s (a i)

theorem tendsto_rk (s : ℝ) : Tendsto (fun i => rks s (a i)) U (𝓝 (rk s a)) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => rks s (a i))
    (univ_mem' (f := U.1) fun i => ⟨rks_nonneg s (a i), rks_le_one ..⟩)).imp fun _ => And.right

theorem rk_le {a : Fam U E} (h : ∀ᶠ i in U, rks s (a i) ≤ r) : rk s a ≤ r := le_of_tendsto (a.tendsto_rk s) h
theorem rk_nonneg (s : ℝ) : 0 ≤ rk s a := ge_of_tendsto' (a.tendsto_rk s) (by simp)
theorem rk_mono (h : s ≤ r) : rk s a ≤ rk r a := le_of_tendsto_of_tendsto' (a.tendsto_rk s) (a.tendsto_rk r) fun _ => rks_mono _ h

theorem rk_le_add {a b c : Fam U E} {t : ℝ} (h : ∀ i, rks t (c i) ≤ rks s (a i) + rks r (b i)) : rk t c ≤ rk s a + rk r b :=
  le_of_tendsto_of_tendsto' (c.tendsto_rk t) ((a.tendsto_rk s).add (b.tendsto_rk r)) h

theorem rk_add_le (s : ℝ) : rk s (a + b) ≤ rk s a + rk s b := rk_le_add fun _ => rks_add_le ..
theorem rk_mul_le (s r : ℝ) : rk (s + r) (a * b) ≤ rk s a + rk r b := rk_le_add fun _ => rks_mul_le ..
theorem rk_le_sub (s : ℝ) : rk s a ≤ rk s (a - b) + rk s b := by simpa using rk_add_le (a - b) b s
theorem exists_rk_le (p : 0 < r) : ∃ s, rk s a ≤ r := (a.tight.small r p).imp fun _ h => rk_le (h.mono fun _ => le_of_lt)

def rank : ℝ := ⨆ s, rk s a

theorem rk_le_rank (s : ℝ) : rk s a ≤ a.rank := le_ciSup (f := (rk · a)) ⟨1, forall_mem_range.2 fun _ => rk_le (by simp)⟩ s

theorem tendsto_rank {a : Fam U E} (h : ∀ i, rks 0 (a i) = ‖a i‖) : Tendsto (fun i => ‖a i‖) U (𝓝 a.rank) := by
  have t := (a.tendsto_rk 0).congr h
  rwa [← (a.rk_le_rank 0).antisymm (ciSup_le fun s => le_of_tendsto_of_tendsto' (a.tendsto_rk s) t fun _ => rks_le_rank ..)]

theorem tendsto_rank_idem {a : Fam U E} (h : a * a = a) : Tendsto (fun i => ‖a i‖) U (𝓝 a.rank) :=
  tendsto_rank fun i => rks_idem (Fam.ext_iff.1 h i) le_rfl

variable (U E) in
def const : Subring (Fam U E) :=
  ⟨⟨⟨⟨{a | ∀ i, a i ∈ consts (E i)}, fun h k i => mul_mem (h i) (k i)⟩, fun _ => one_mem _⟩, fun h k i => add_mem (h i) (k i), fun _ => zero_mem _⟩,
    fun h i => neg_mem (h i)⟩

theorem tendsto_rank_const {a : Fam U E} (h : a ∈ const U E) : Tendsto (fun i => ‖a i‖) U (𝓝 a.rank) := tendsto_rank fun i => rks_const (h i) le_rfl

theorem exists_fraction : ∃ a ∈ const U E, 0 < a.rank ∧ a.rank < 1 := by
  obtain ⟨a, h⟩ := choice (0 : Fam U E) 0 (P := fun i x => x ∈ consts (E i) ∧ ‖x‖ = 1 / 2)
    (fun i => let ⟨c, h⟩ := exists_idempotent (Const (E i)) (r := 1 / 2) (by simp) (by norm_num); ⟨c, c.mem, h.2⟩)
    (fun g _ _ _ h => ⟨CField.smul_const g h.1, by simp [h]⟩) fun _ _ h => v_const_nonneg h.1
  have e : a.rank = 1 / 2 := tendsto_nhds_unique (tendsto_rank_const fun i => (h i).1) (by simp [h])
  exact ⟨a, fun i => (h i).1, by norm_num [e]⟩

theorem swaps (g : 𝔖) (T : Set Site) (x : ℕ → Fam U E) (c : T.Countable) (f : ∀ s ∈ T, g s = s) :
    ∃ θ ∈ const U E, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ := by
  have : Nominal (Fam U E) := ⟨fun a => lies_iff.2 a.tight.lies⟩
  obtain ⟨S, d, l⟩ := exists_lies (x, g • x)
  obtain ⟨θ, o, h⟩ := Family.choice_on (d.union c) (fun i => CField.swaps_const g T (x · i) c f) fun k e i θ ⟨m, u, o, h⟩ => by
    have p := l.fixed fun s m => e s (.inl m)
    refine ⟨CField.smul_const k m, by simpa, ?_, fun n => ?_⟩
    · simpa only [k.image_compl, GaussianFoundations.Site.image_of_fix fun s m => e s (.inr m)] using o.image k
    · have a : k • x n i = x n i := congrArg (·.1 n i) p
      have b : k • g • x n i = g • x n i := congrArg (·.2 n i) p
      simpa [a, b] using congrArg (k • ·) (h n)
  obtain ⟨V, -, d, q⟩ := o.exists_countable
  have w i := within_const (h i).1 (h i).2.1
  exact ⟨mk θ (.of_v (fun i => (w i).le) o), fun i => (h i).1,
    isUnit_iff_exists.2 ⟨mk _ (.of_v (fun i => (w i).inv) (Family.lies_of o (by simp +contextual))),
      ext fun i => Ring.mul_inverse_cancel _ (w i).unit, ext fun i => Ring.inverse_mul_cancel _ (w i).unit⟩,
    lies_iff.2 ((Family.lies_of_countable (d.mono inter_subset_left) fun i => (Family.lies_apply q i).inter (h i).2.2.1).mono inter_subset_right),
    fun n => ext fun i => (h i).2.2.2 n⟩

variable (U E) in
def preField : PreField (Fam U E) where
  rank := rank
  one := tendsto_nhds_unique (tendsto_rank_idem (mul_one 1)) (by simp)
  add_le a b := ciSup_le fun s => by grw [rk_add_le, rk_le_rank, rk_le_rank]
  mul_le_left a b := ciSup_le fun s => le_of_forall_pos_le_add fun ε p => by
    obtain ⟨r, h⟩ := b.exists_rk_le p
    rw [← sub_add_cancel s r]; grw [rk_mul_le, h, rk_le_rank]
  mul_le_right a b := ciSup_le fun s => le_of_forall_pos_le_add fun ε p => by
    obtain ⟨r, h⟩ := a.exists_rk_le p
    rw [← add_sub_cancel r s, add_comm _ ε]; grw [rk_mul_le, h, rk_le_rank]
  add {e f} a b c d := tendsto_nhds_unique (tendsto_rank_idem (by simp [mul_add, add_mul, *])) <|
    ((tendsto_rank_idem a).add (tendsto_rank_idem b)).congr fun i => by rw [Fam.ext_iff] at a b c d; exact (rank_add (a i) (b i) (c i) (d i)).symm
  regular a ε p := by
    obtain ⟨s, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self a.rank p)
    obtain ⟨b, h⟩ := a.choice (-s) (fun i => exists_splits s (a i)) (fun g _ _ e h => e ▸ h.smul g) fun _ _ h => h.inv
    refine ⟨b, ext fun i => (h i).quasi, lt_of_le_of_lt (ciSup_le fun r => ?_) (sub_lt_comm.1 l)⟩
    grw [← a.rk_le_rank (max r s)]
    exact le_of_tendsto_of_tendsto' (tendsto_rk _ r) ((a.tendsto_rk _).sub (a.tendsto_rk s)) fun i => ((h i).rks_rest r).le
  lies a := lies_iff.2 a.tight.lies
  commute h := ext fun i => (get_apart h i).commute
  tensor {e f} a b h := tendsto_nhds_unique (tendsto_rank_idem (IsIdempotentElem.mul_of_commute (ext fun i => (get_apart h i).commute) a b)) <|
    ((tendsto_rank_idem a).mul (tendsto_rank_idem b)).congr fun i => (get_apart h i).rank_mul.symm
  exists_fraction := exists_fraction.imp fun _ => And.right
  swaps g T x c f := (swaps g T x c f).imp fun _ => And.right

end Fam
end QuaternionForms.Limit
