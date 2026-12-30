import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ExtensionsAndSums

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open ZeroObject

variable {r : ℕ} {ι : Type*} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {t : ∀ i, (L i).Cx → ℝ} {η η' : ι → ℝ → ℝ} {M M' : ∀ i, (L i).Mod} {Q : ∀ i, (L i).Cx} {x e ε : ℝ}

variable (𝒰) in
structure IsModulus (η : ι → ℝ → ℝ) : Prop where
  nonneg (i : ι) : ∀ θ ∈ Set.Icc 0 1, 0 ≤ η i θ
  small : ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰, η i θ ≤ ε

theorem IsModulus.add (a : IsModulus 𝒰 η) (b : IsModulus 𝒰 η') : IsModulus 𝒰 fun i => η i + η' i :=
  ⟨fun i θ m => add_nonneg (a.1 i θ m) (b.1 i θ m), fun ε p => ((a.2 _ (half_pos p)).and (b.2 _ (half_pos p))).mono fun _ k =>
    (k.1.and k.2).mono fun _ l => (add_le_add l.1 l.2).trans_eq (add_halves ε)⟩

theorem IsModulus.smul (a : IsModulus 𝒰 η) (p : 0 < x) : IsModulus 𝒰 fun i => x • η i :=
  ⟨fun i θ m => mul_nonneg p.le (a.1 i θ m), fun _ q => (a.2 _ (div_pos q p)).mono fun _ k => k.mono fun _ => (le_div_iff₀' p).1⟩

theorem IsDeep.has (q : IsDeep 𝒰 Q) : ∀ᶠ i in 𝒰, (L i).κ.Has (L i).h (Q i) := (q 1 one_pos).exists.choose_spec.mono fun _ => And.left

theorem IsDeep.modulus (q : IsDeep 𝒰 Q) : IsModulus 𝒰 fun i θ => (L i).κ.gauge (L i).h θ (Q i) :=
  ⟨fun _ _ m => Kind.gauge_nonneg m.1, fun ε p => (q ε p).mono fun _ k => k.mono fun _ => And.right⟩

theorem IsModulus.deep (a : IsModulus 𝒰 η) (q : ∀ᶠ i in 𝒰, (L i).κ.Has (L i).h (Q i) ∧ (L i).κ.Under (L i).h (η i) (Q i)) : IsDeep 𝒰 Q := fun ε p => by
  filter_upwards [a.2 ε p, Icc_mem_nhdsGT one_pos] with θ k m
  filter_upwards [k, q] with i k q using ⟨q.1, (q.2 θ m).trans k⟩

theorem IsDeep.isFit (q : IsDeep 𝒰 Q) (N : ℕ) : IsFit 𝒰 N (fun i => coh 0 (Q i)) ∧ ∃ m, ∀ᶠ i in 𝒰, ∀ n ≤ N, Tests.Mods.row (Q i) (n • (L i).h) ≤ m := by
  obtain ⟨θ, k, (p : 0 < θ)⟩ := ((q 1 one_pos).and self_mem_nhdsWithin).exists
  have : ∀ᶠ i in 𝒰, ∀ n ≤ N, Tests.Mods.row (Q i) (n • (L i).h) ≤ cost r N * (1 / θ) := k.mono fun i k n l =>
    (row_le (L i).ample.nef (K := N) ((Dom.of_abs (L i).ample.nef (x := n) (by simpa)).congr rfl) _).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀' p).2 ((le_add_of_nonneg_left (thin_nonneg ..)).trans k.2)) (cost_twist_constant_pos ..).le)
  exact ⟨⟨_, (this.and k).mono fun i k n m => ⟨(len_le_row ..).trans (k.1 n (mem_Icc.1 m).2), k.2.1.inverts _⟩⟩, _, this⟩

theorem IsDeepTest.bounds (test : IsDeepTest 𝒰 t) (a : IsModulus 𝒰 η) (p : 0 < ε) : ∀ᶠ i in 𝒰, (L i).κ.Bounds (L i).h (t i) (η i) ε := by
  have worst i : ∃ X : (L i).Cx, ((L i).κ.Has (L i).h X ∧ (L i).κ.Under (L i).h (η i) X) ∧ (|t i X| ≤ size (L i).h X + ε → (L i).κ.Bounds (L i).h (t i) (η i) ε) := by
    by_cases b : (L i).κ.Bounds (L i).h (t i) (η i) ε
    · exact ⟨0, ⟨.zero (isZero_zero _), fun θ m => (Kind.gauge_zero (isZero_zero _)).trans_le (a.1 i θ m)⟩, fun _ => b⟩
    · by_contra! n; exact b fun X x u => (n X ⟨x, u⟩).1
  choose Q q b using worst
  exact (test.bound (a.deep (.of_forall q)) ε p).mono b

theorem tendsto_limUnder {f : ι → ℝ} (p : ∀ i, 0 ≤ f i) (b : ∀ᶠ i in 𝒰, f i ≤ x) : Tendsto f 𝒰 (𝓝 (limUnder 𝒰 f)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) (b.mono fun i l => ⟨p i, l⟩)).imp fun _ => And.right)

variable (𝒰 t) in
structure Family (a b o N : ℕ) (C : ℝ) where
  σ (i : ι) : Stability (L i).Cx
  w (i : ι) : IsWindow (L i).A (L i).h a b N C (σ i)
  order : 1 ≤ a ∧ a ≤ b ∧ b ≤ N ∧ 1 ≤ o ∧ o + r ≤ N
  big : 10 ^ 12 ≤ C
  small : ∀ᶠ i in 𝒰, (L i).κ.Small (L i).A ((2 * C)⁻¹ • (L i).h)
  test : IsDeepTest 𝒰 t
  z : Fin (r + 1) → ℝ
  weights : ∑ n, |z n| ≤ C
  charge (i : ι) (X : (L i).Cx) : (σ i).proj 0 X = ∑ n, z n * X.obj.chi ((n.1 + o) • (L i).h)

namespace Family
variable {a b o N : ℕ} {C : ℝ} (F : Family 𝒰 t a b o N C)

abbrev s (i : ι) : Setup (L i).A (L i).c.R := ⟨(L i).h, a, b, N, C, F.σ i, (L i).κ, t i, F.w i, F.big⟩

include F in
theorem C_pos : 0 < C := F.big.trans_lt' (by simp)

include F in
theorem four : 0 < 4 * C := mul_pos four_pos F.C_pos

theorem good : ∀ᶠ i in 𝒰, (F.s i).Good := (F.small.and F.test.add).mono fun _ k => ⟨k.1, k.2⟩

theorem bounds (m : IsModulus 𝒰 η) (p : 0 < ε) : ∀ᶠ i in 𝒰, (F.s i).Bounds (η i) ε := F.test.bounds ((((m.add m).smul F.four).add m).smul F.four) p

def values (M : ∀ i, (L i).Mod) : Set ℝ := {x | ∃ η, IsModulus 𝒰 η ∧ ∀ᶠ i in 𝒰, ∃ p : (F.s i).Probe (η i) (M i), x ≤ p.value}

def top (M : ∀ i, (L i).Mod) : ℝ := sSup (F.values M)

theorem nonempty (M) : (F.values M).Nonempty :=
  ⟨0, 0, ⟨fun _ _ _ => le_rfl, fun _ p => .of_forall fun _ => .of_forall fun _ => p.le⟩, F.good.mono fun i _ => ((F.s i).exists_zero (fun _ _ => le_rfl) _).imp fun _ => Eq.ge⟩

variable (𝒰 N) in
def Bdd (M : ∀ i, (L i).Mod) : Prop := ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, len ((M i).obj (n • (L i).h)) ≤ m

theorem _root_.FormsAsCovers.Summit.Robustness.Ranks.IsFit.bdd (m : IsFit 𝒰 N M) : Bdd 𝒰 N M := m.imp fun _ k => k.mono fun _ k n m => (k n m).1

theorem _root_.FormsAsCovers.Summit.Robustness.Ranks.IsFit.inverts (m : IsFit 𝒰 N M) (k : a ∈ Icc 1 N) : ∀ᶠ i in 𝒰, (L i).κ.Inverts (M i) (a • (L i).h) :=
  m.elim fun _ l => l.mono fun _ l => (l a k).2

include F in
theorem mem : a ∈ Icc 1 N ∧ b ∈ Icc 1 N ∧ ∀ n : Fin (r + 1), n.1 + o ∈ Icc 1 N := by have := F.order; simp only [mem_Icc]; exact ⟨by omega, by omega, fun n => by omega⟩

theorem le_top (m : Bdd 𝒰 N M) (k : x ∈ F.values M) : x ≤ F.top M := by
  obtain ⟨m, l⟩ := m; have := F.C_pos
  refine le_csSup ⟨C ^ 3 * (C + 1) * m + 4 * 1, fun x ⟨η, d, k⟩ => ?_⟩ k
  obtain ⟨i, ⟨⟨p, k⟩, l⟩, _, b⟩ := ((k.and l).and (F.good.and (F.bounds d one_pos))).exists
  grw [k, (F.s i).value_le_len b p, ← l a F.mem.1]

theorem upper (m : Bdd 𝒰 N M) (d : IsModulus 𝒰 η) (p : 0 < ε) : ∀ᶠ i in 𝒰, ∀ p : (F.s i).Probe (η i) (M i), p.value ≤ F.top M + ε :=
  (𝒰.em _).resolve_right fun k => (lt_add_of_pos_right _ p).not_ge (F.le_top m ⟨η, d, k.mono fun _ n => (not_forall.1 n).imp fun _ => le_of_not_ge⟩)

theorem lower (M) (p : 0 < ε) : F.top M - ε ∈ F.values M :=
  let ⟨_, ⟨η, d, k⟩, l⟩ := exists_lt_of_lt_csSup (F.nonempty M) (sub_lt_self (F.top M) p)
  ⟨η, d, k.mono fun _ => .imp fun _ => l.le.trans⟩

theorem top_ext {T : ∀ i, ShortComplex (L i).Mod} (t : ∀ᶠ i in 𝒰, (T i).ShortExact) (u : Bdd 𝒰 N fun i => (T i).X₁) (v : Bdd 𝒰 N fun i => (T i).X₃)
    (inv : ∀ᶠ i in 𝒰, (L i).κ.Inverts (T i).X₃ (a • (L i).h)) : F.top (fun i => (T i).X₂) ≤ F.top (fun i => (T i).X₁) + F.top fun i => (T i).X₃ := le_of_forall_pos_le_add fun (ε : ℝ) p => by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨η, d, k⟩ := F.lower (fun i => (T i).X₂) p
  obtain ⟨i, ⟨⟨⟨p, k⟩, t, inv⟩, _⟩, u, v⟩ := (((k.and (t.and inv)).and F.good).and ((F.upper u (d.smul F.four) p).and (F.upper v (d.smul F.four) p))).exists
  obtain ⟨p₁, p₃, e⟩ := (F.s i).exists_split t (fun y m => have := inv y m; inferInstance) p
  linarith only [u p₁, v p₃, e, k]

theorem top_sum (m : Bdd 𝒰 N fun i => M i ⊞ M' i) : F.top M + F.top M' ≤ F.top fun i => M i ⊞ M' i := le_of_forall_sub_le fun ε p => by
  obtain ⟨⟨η, d, k⟩, η', d', k'⟩ := And.intro (F.lower M (half_pos p)) (F.lower M' (half_pos p))
  refine F.le_top m ⟨_, d.add d', ?_⟩
  filter_upwards [k, k', F.good] with i ⟨p, k⟩ ⟨q, l⟩ _ using ((F.s i).exists_sum p q).imp fun u e => by linarith only [k, l, e]

theorem top_near (f : ∀ i, M i ⟶ M' i) (u : Bdd 𝒰 N M) (v : Bdd 𝒰 N M') (inv : ∀ᶠ i in 𝒰, (L i).κ.Inverts (M i) (a • (L i).h) ∧ (L i).κ.Inverts (M' i) (a • (L i).h))
    (near : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ e) : |F.top M - F.top M'| ≤ C ^ 3 * (C + 2) * e := le_of_forall_pos_le_add fun ε p => by
  have p : 0 < ε / 6 := by positivity
  have := F.C_pos
  obtain ⟨⟨η, d, k⟩, η', d', k'⟩ := And.intro (F.lower M p) (F.lower M' p)
  refine (eventually_const (f := (𝒰 : Filter ι))).1 ?_
  filter_upwards [k, k', F.good, inv, near, F.upper v d p, F.upper u (d'.smul F.four) p, F.bounds (d'.smul F.four) p] with i ⟨q, k⟩ ⟨q', k'⟩ _ inv near v u bound
  obtain ⟨w, l⟩ := (F.s i).exists_pull (f i) inv.1 inv.2 bound q'
  have l' := (F.s i).value_map q (f i)
  have x := near a F.mem.1
  dsimp only [s] at l l'
  grw [x, near b F.mem.2.1] at l
  grw [show len ((M i).obj (a • (L i).h)) - rank ((f i).app (a • (L i).h)) ≤ e by linarith only [x, isoError_eq ((f i).app (a • (L i).h)), rank_le_tgt ((f i).app (a • (L i).h))]] at l'
  have := mul_nonneg (pow_pos this 3).le ((isoError_nonneg _).trans x)
  exact abs_sub_le_iff.2 ⟨by linarith only [k, l', v (q.map (f i)), this, p], by linarith only [k', l, u w]⟩

def form (x : ℕ → ℝ) : ℝ := C ^ 3 * (C + 1) * x a - C ^ 3 * x b + 5050 * C * ∑ n, F.z n * x (n.1 + o)

theorem abs_sum_le {x y : ℕ → ℝ} (l : ∀ n ∈ Icc 1 N, |x n - y n| ≤ e) : |∑ n, F.z n * x (n.1 + o) - ∑ n, F.z n * y (n.1 + o)| ≤ C * e := by
  have := (abs_nonneg _).trans (l a F.mem.1)
  grw [← sum_sub_distrib, abs_sum_le_sum_abs, ← mul_le_mul_of_nonneg_right F.weights this, sum_mul]
  exact sum_le_sum fun n _ => by grw [← mul_sub, abs_mul, l _ (F.mem.2.2 n)]

def limit (_ : Family 𝒰 t a b o N C) (M : ∀ i, (L i).Mod) (n : ℕ) : ℝ := limUnder 𝒰 fun i => len ((M i).obj (n • (L i).h))

theorem tendsto_len {n} (m : Bdd 𝒰 N M) (k : n ∈ Icc 1 N) : Tendsto (fun i => len ((M i).obj (n • (L i).h))) 𝒰 (𝓝 (F.limit M n)) :=
  m.elim fun _ l => tendsto_limUnder (fun _ => len_nonneg _) (l.mono fun _ l => l n k)

theorem tendsto_form (m : Bdd 𝒰 N M) : Tendsto (fun i => F.form fun n => len ((M i).obj (n • (L i).h))) 𝒰 (𝓝 (F.form (F.limit M))) :=
  (((F.tendsto_len m F.mem.1).const_mul _).sub ((F.tendsto_len m F.mem.2.1).const_mul _)).add
    ((tendsto_finsetSum _ fun n _ => (F.tendsto_len m (F.mem.2.2 n)).const_mul _).const_mul _)

theorem form_ext {T : ∀ i, ShortComplex (L i).Mod} (t : ∀ᶠ i in 𝒰, (T i).ShortExact) (u : Bdd 𝒰 N fun i => (T i).X₁) (m : Bdd 𝒰 N fun i => (T i).X₂)
    (v : Bdd 𝒰 N fun i => (T i).X₃) : F.form (F.limit fun i => (T i).X₂) = F.form (F.limit fun i => (T i).X₁) + F.form (F.limit fun i => (T i).X₃) :=
  tendsto_nhds_unique_of_eventuallyEq (F.tendsto_form m) ((F.tendsto_form u).add (F.tendsto_form v)) <| t.mono fun i t => by
    simp only [form, len_short t, mul_add, sum_add_distrib]; ring

def value (M : ∀ i, (L i).Mod) : ℝ := F.top M - F.form (F.limit M)

theorem value_near (f : ∀ i, M i ⟶ M' i) (u : IsFit 𝒰 N M) (v : IsFit 𝒰 N M') (near : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, isoError ((f i).app (n • (L i).h)) ≤ e) :
    |F.value M - F.value M'| ≤ (2 * C ^ 3 * (C + 2) + 5050 * C ^ 2) * e := by
  have c := F.C_pos
  have h₁ := F.top_near f u.bdd v.bdd ((u.inverts F.mem.1).and (v.inverts F.mem.1)) near
  have h₂ : |F.form (F.limit M) - F.form (F.limit M')| ≤ C ^ 3 * (C + 1) * e + C ^ 3 * e + 5050 * C * (C * e) :=
    le_of_tendsto ((F.tendsto_form u.bdd).sub (F.tendsto_form v.bdd)).abs <| near.mono fun i near => by
      have l n m := (abs_len_sub_le _).trans (near n m)
      unfold form
      grw [add_sub_add_comm, sub_sub_sub_comm, ← mul_sub, ← mul_sub, ← mul_sub, abs_add_le, abs_sub, abs_mul, abs_mul (C ^ 3) (_ - _), abs_mul (5050 * C), l a F.mem.1, l b F.mem.2.1,
        F.abs_sum_le l, abs_of_pos, abs_of_pos, abs_of_pos] <;> positivity
  grw [value, value, sub_sub_sub_comm, abs_sub, h₁, h₂]; linarith only

theorem value_narrow (q : IsDeep 𝒰 Q) (narrow : ∀ i, (F.σ i).Between (-(1 / 5)) (1 / 5) (Q i)) (reg : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, irreg (Q i) (n • (L i).h) ≤ e) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, |F.value (fun i => coh 0 (Q i)) - t i (Q i)| ≤ (C ^ 3 * (C + 1) + 10 ^ 6 * C ^ 2) * e + ε := by
  have p : 0 < ε / 6 := by positivity
  have c := F.C_pos; have m := (q.isFit N).1.bdd
  obtain ⟨η, d, k⟩ := F.lower (fun i => coh 0 (Q i)) p
  filter_upwards [k, F.good, q.has, reg, F.bounds (d.add q.modulus) p, F.test.bounds (q.modulus.smul F.four) p, F.upper m (q.modulus.smul F.four) p,
    Metric.tendsto_nhds.1 (F.tendsto_form m) _ p] with i ⟨u, k⟩ _ has reg b₁ b₂ top lim
  have h₁ : u.value ≤ _ := (F.s i).value_le (narrow i) has (fun θ m => le_add_of_nonneg_left (d.1 i θ m)) reg b₁
    { u with deep := fun θ m => le_add_of_le_of_nonneg (u.deep θ m) (Kind.gauge_nonneg m.1) }
  obtain ⟨v, h₂⟩ := (F.s i).le_value (narrow i) has (fun _ _ => le_rfl) reg b₂
  have h₃ := abs_le.1 (F.abs_sum_le fun n m => (Frame.abs_chi_le ..).trans (reg n m))
  have pos := (Frame.irreg_nonneg ..).trans (reg a F.mem.1)
  simp only [Setup.ν, Setup.lengths, F.charge] at h₁ h₂
  rw [Real.dist_eq, abs_lt, form] at lim
  rw [abs_le, value]
  constructor <;> linarith only [h₁, h₂, k, top v, lim.1, lim.2, p, mul_le_mul_of_nonneg_left h₃.1 c.le, mul_le_mul_of_nonneg_left h₃.2 c.le,
    mul_nonneg (sq_nonneg C) pos, show 0 ≤ C ^ 3 * (C + 1) * e by positivity]

end Family

end FormsAsCovers.Summit.Robustness.Ranks
