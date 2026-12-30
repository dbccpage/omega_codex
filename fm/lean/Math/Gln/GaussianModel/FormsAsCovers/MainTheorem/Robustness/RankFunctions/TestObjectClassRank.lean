import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.TestObjectsInClass

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Values

open Ranks hiding Setup Family
open Ranks.Family (Bdd rankExtensionConstantCost)
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open ZeroObject

variable {r : ℕ} {ι : Type*} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {t : ∀ i, (L i).Cx → ℝ} {η η' : ι → ℝ → ℝ} {M M' : ∀ i, (L i).Mod} {Q : ∀ i, (L i).Cx} {x e ε : ℝ}

variable (𝒰 t) in
structure Family (a b o N : ℕ) (C : ℝ) where
  σ (i : ι) : Stability (L i).Cx
  w (i : ι) : IsWindow (L i).A (L i).h a b N C (σ i)
  order : 1 ≤ a ∧ a ≤ b ∧ b ≤ N ∧ 1 ≤ o ∧ o + r ≤ N
  big : 10 ^ 12 ≤ C
  small : ∀ᶠ i in 𝒰, (L i).κ.Small (L i).A ((2 * C)⁻¹ • (L i).h)
  lies (i : ι) : (L i).Cx → Prop
  closed (i : ι) : IsClass (σ i) (lies i)
  add : ∀ᶠ i in 𝒰, (L i).κ.IsAdditive (L i).h (t i)
  near {η η' : ι → ℝ → ℝ} {ε : ℝ} : IsModulus 𝒰 η → IsModulus 𝒰 η' → 0 < ε →
    ∀ᶠ i in 𝒰, Setup.Near (A := (L i).A) ⟨(L i).h, a, b, N, C, σ i, (L i).κ, t i, w i, big, lies i, closed i⟩ (η i) (η' i) ε
  z : Fin (r + 1) → ℝ
  weights : ∑ n, |z n| ≤ C
  charge (i : ι) (X : (L i).Cx) : (σ i).proj 0 X = ∑ n, z n * X.obj.chi ((n.1 + o) • (L i).h)

namespace Family
variable {a b o N : ℕ} {C : ℝ} (F : Family 𝒰 t a b o N C)

abbrev s (i : ι) : Setup (L i).A (L i).c.R := ⟨(L i).h, a, b, N, C, F.σ i, (L i).κ, t i, F.w i, F.big, F.lies i, F.closed i⟩

include F in
theorem C_pos : 0 < C := F.big.trans_lt' (by simp)

include F in
theorem four : 0 < 4 * C := mul_pos four_pos F.C_pos

theorem good : ∀ᶠ i in 𝒰, (F.s i).Good := (F.small.and F.add).mono fun _ k => ⟨k.1, k.2⟩

theorem bounds (m : IsModulus 𝒰 η) (p : 0 < ε) : ∀ᶠ i in 𝒰, (F.s i).Bounds (η i) ε := F.near ((m.add m).smul F.four) m (mul_pos two_pos p)

def values (M : ∀ i, (L i).Mod) : Set ℝ := {x | ∃ η, IsModulus 𝒰 η ∧ ∀ᶠ i in 𝒰, ∃ p : (F.s i).Probe (η i) (M i), x ≤ p.value}

def top (M : ∀ i, (L i).Mod) : ℝ := sSup (F.values M)

theorem nonempty (M) : (F.values M).Nonempty :=
  ⟨0, 0, ⟨fun _ _ _ => le_rfl, fun _ p => .of_forall fun _ => .of_forall fun _ => p.le⟩, F.good.mono fun i _ => ((F.s i).exists_zero (fun _ _ => le_rfl) _).imp fun _ => Eq.ge⟩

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

theorem value_narrow (q : IsDeep 𝒰 Q) (lies : ∀ᶠ i in 𝒰, F.lies i (Q i)) (narrow : ∀ i, (F.σ i).Between (-(1 / 5)) (1 / 5) (Q i)) (reg : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, irreg (Q i) (n • (L i).h) ≤ e) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, |F.value (fun i => coh 0 (Q i)) - t i (Q i)| ≤ (C ^ 3 * (C + 1) + 10 ^ 6 * C ^ 2) * e + ε := by
  have p : 0 < ε / 6 := by positivity
  have c := F.C_pos; have m := (q.isFit N).1.bdd
  obtain ⟨η, d, k⟩ := F.lower (fun i => coh 0 (Q i)) p
  filter_upwards [k, F.good, q.has, reg, F.bounds (d.add q.modulus) p, F.near (q.modulus.smul F.four) q.modulus p, F.upper m (q.modulus.smul F.four) p,
    Metric.tendsto_nhds.1 (F.tendsto_form m) _ p, lies] with i ⟨u, k⟩ _ has reg b₁ b₂ top lim lies
  have h₁ : u.value ≤ _ := (F.s i).value_le (narrow i) has ⟨fun θ m => le_add_of_nonneg_left (d.1 i θ m), lies⟩ reg b₁
    { u with deep := ⟨fun θ m => le_add_of_le_of_nonneg (u.deep.1 θ m) (Kind.gauge_nonneg m.1), u.deep.2⟩ }
  obtain ⟨v, h₂⟩ := (F.s i).le_value (narrow i) has ⟨fun _ _ => le_rfl, lies⟩ reg b₂
  have h₃ := abs_le.1 (F.abs_sum_le fun n m => (Frame.abs_chi_le ..).trans (reg n m))
  have pos := (Frame.irreg_nonneg ..).trans (reg a F.mem.1)
  simp only [Setup.ν, Setup.lengths, F.charge] at h₁ h₂
  rw [Real.dist_eq, abs_lt, form] at lim
  rw [abs_le, value]
  constructor <;> linarith only [h₁, h₂, k, top v, lim.1, lim.2, p, mul_le_mul_of_nonneg_left h₃.1 c.le, mul_le_mul_of_nonneg_left h₃.2 c.le,
    mul_nonneg (sq_nonneg C) pos, show 0 ≤ C ^ 3 * (C + 1) * e by positivity]

theorem deep_cut (q : IsDeep 𝒰 Q) (θ) : IsDeep 𝒰 (fun i => (F.σ i).lo θ (Q i)) ∧ IsDeep 𝒰 fun i => (F.σ i).hi θ (Q i) :=
  have k := (q.has.and F.small).mono fun i k => (F.w i).has_cut k.2 ((F.σ i).cuts θ _) k.1
  have u i := (F.w i).under_cut (κ := (L i).κ) ((F.σ i).isExt θ (Q i)) ((F.σ i).below_lo ..).mono ((F.σ i).above_hi ..) fun _ _ => le_rfl
  ⟨(q.modulus.smul F.four).deep (k.mono fun i k => ⟨k.1, (u i).1⟩), (q.modulus.smul F.four).deep (k.mono fun i k => ⟨k.2, (u i).2⟩)⟩

def Holds (Q : ∀ i, (L i).Cx) : Prop := ∀ᶠ i in 𝒰, F.lies i (Q i)

variable {F} in
theorem Holds.cut (h : F.Holds Q) (θ : ℝ) (l : |θ| ≤ 1 / 5 := by norm_num [abs_le]) : F.Holds (fun i => (F.σ i).lo θ (Q i)) ∧ F.Holds fun i => (F.σ i).hi θ (Q i) :=
  eventually_and.1 <| Eventually.mono h fun i => (F.closed i).cut l

theorem value_rows (q : IsDeep 𝒰 Q) (o : F.Holds Q) (reg : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, irreg (Q i) (n • (L i).h) ≤ e) (p : 0 < ε) :
    ∀ᶠ i in 𝒰, |F.value (fun i => coh 0 (Q i)) - t i (Q i)| ≤ rankExtensionConstantCost r N C * e + ε := by
  have p : 0 < ε / 3 := by positivity
  have c := F.C_pos; have := cost_twist_constant_pos r N
  obtain ⟨q₁, hi⟩ := F.deep_cut q (1 / 5)
  obtain ⟨lo, q₀⟩ := F.deep_cut q₁ (-(1 / 5))
  obtain ⟨o₁, high⟩ := o.cut (1 / 5)
  obtain ⟨low, o₀⟩ := o₁.cut (-(1 / 5))
  have bound {Z : ∀ i, (L i).Cx} (z : IsDeep 𝒰 Z) (o : F.Holds Z) : ∀ᶠ i in 𝒰, |t i (Z i)| ≤ size (L i).h (Z i) + ε / 3 := by
    filter_upwards [F.near z.modulus z.modulus p, z.has, o, F.add] with i near has o add
    have e : IsExt 0 (Z i) (Z i) := .zero_id (isZero_zero _) _
    have u : (F.s i).Under _ (Z i) := ⟨fun _ _ => le_rfl, o⟩
    have := near e (.zero (isZero_zero _)) has u.zero u
    dsimp only at this
    rwa [show t i 0 = 0 by linarith only [add e (.zero (isZero_zero _)) has has], sub_zero] at this
  have small {Z : ∀ i, (L i).Cx} (z : IsDeep 𝒰 Z) (o : F.Holds Z) (m : ∀ᶠ i in 𝒰, (F.σ i).mass (Z i) ≤ C * e) :
      ∀ᶠ i in 𝒰, |t i (Z i)| ≤ C * (C * e) + ε / 3 ∧ ∀ n ∈ Icc 1 N, Tests.Mods.row (Z i) (n • (L i).h) ≤ cost r N * C * (C * e) :=
    (m.and (bound z o)).mono fun i k => ⟨by grw [k.2, (F.w i).le_mass, k.1], fun n m => by grw [(F.w i).row_le (mem_Icc.1 m).2, k.1]⟩
  have s₁ := small hi high (reg.mono fun i k => (F.w i).hi_le fun n m => pos_le_irreg.trans (k n m))
  have s₀ := small lo low (reg.mono fun i k => ((F.σ i).mass_iso ((F.σ i).loLoIso (by norm_num) _)).trans_le ((F.w i).lo_le fun n m => neg_le_irreg.trans (k n m)))
  have h₁ := F.value_near (fun i => cohMap ((F.σ i).loι (1 / 5) (Q i))) (q₁.isFit N).1 (q.isFit N).1
    (s₁.mono fun i k n m => (isoError_le_row ((F.σ i).isTri ..) _).trans (mul_le_mul_of_nonneg_left (k.2 n m) zero_le_two))
  have h₀ := F.value_near (fun i => cohMap ((F.σ i).hiπ (-(1 / 5)) ((F.σ i).lo (1 / 5) (Q i)))) (q₁.isFit N).1 (q₀.isFit N).1 (s₀.mono fun i k n m =>
    (isoError_le_row ((F.σ i).isTri ..).rot.choose_spec _).trans (mul_le_mul_of_nonneg_left ((Tests.Mods.row_shift ..).trans_le (k.2 n m)) zero_le_two))
  have h₂ := F.value_narrow (e := e + 2 * (cost r N * C * (C * e))) q₀ o₀ (fun i => (F.σ i).between_slice ..) ((reg.and (s₁.and s₀)).mono fun i k n m => by
    linarith only [k.1 n m, k.2.1.2 n m, k.2.2.2 n m, (irreg_near ((F.σ i).isExt (1 / 5) (Q i)) (n • (L i).h)).2,
      (irreg_near ((F.σ i).isExt (-(1 / 5)) ((F.σ i).lo (1 / 5) (Q i))).rot (n • (L i).h)).1.trans_eq (congrArg _ (Tests.Mods.row_shift ..))]) p
  filter_upwards [s₁, s₀, h₂, F.add, q.has, q₁.has, q₀.has, lo.has, hi.has] with i ⟨s₁, _⟩ ⟨s₀, _⟩ h₂ add q q₁ q₀ lo hi
  rw [add ((F.σ i).isExt ..) q₁ q hi, add ((F.σ i).isExt ..) lo q₁ q₀, rankExtensionConstantCost]
  rw [abs_le] at h₀ h₁ h₂ s₀ s₁ ⊢
  exact ⟨by linarith only [h₀.1, h₁.2, h₂.1, s₀.2, s₁.2], by linarith only [h₀.2, h₁.1, h₂.2, s₀.1, s₁.1]⟩

theorem isRank {K : ℕ} (le : N ≤ K) (near : 2 * C ^ 3 * (C + 2) + 5050 * C ^ 2 ≤ K) : IsRank 𝒰 K F.value := by
  have sub := Icc_subset_Icc_right (a := 1) le
  have fit {M : ∀ i, (L i).Mod} (m : IsFit 𝒰 K M) : IsFit 𝒰 N M := m.imp fun _ k => k.mono fun _ k n m => k n (sub m)
  refine ⟨fun {T} t m v => ?_, fun {M M'} u v => ?_, fun {M M' η} f u v l => ?_⟩
  · have u : Bdd 𝒰 N fun i => (T i).X₁ := (fit m).bdd.imp fun _ k => (k.and t).mono fun i k n m => have := k.2.mono_f; (len_le_of_mono ((T i).f.app _)).trans (k.1 n m)
    unfold value; linarith only [F.top_ext t u (fit v).bdd ((fit v).inverts F.mem.1), F.form_ext t u (fit m).bdd (fit v).bdd]
  · have m : Bdd 𝒰 N fun i => M i ⊞ M' i := let ⟨_, u⟩ := (fit u).bdd; let ⟨_, v⟩ := (fit v).bdd
      ⟨_, (u.and v).mono fun i k n m => (len_sum ..).trans_le (add_le_add (k.1 n m) (k.2 n m))⟩
    have t := Eventually.of_forall (f := 𝒰) fun i => (ShortComplex.Splitting.ofHasBinaryBiproduct (M i) (M' i)).shortExact
    unfold value; linarith only [F.top_ext t (fit u).bdd (fit v).bdd ((fit v).inverts F.mem.1), F.form_ext t (fit u).bdd m (fit v).bdd, F.top_sum m]
  · exact (F.value_near f (fit u) (fit v) (l.mono fun i l n m => (single_le_sum (f := fun n : ℕ => isoError ((f i).app (n • (L i).h)))
      (fun _ _ => isoError_nonneg _) (sub m)).trans l)).trans (mul_le_mul_of_nonneg_right near ((sum_nonneg fun _ _ => isoError_nonneg _).trans l.exists.choose_spec))

end Family

end FormsAsCovers.Summit.Robustness.Values
