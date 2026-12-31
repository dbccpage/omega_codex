import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Defs

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set MeasureTheory Real Maass.Degree

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {α : Type*} {X : α → Sys Ω} {d : α → ℝ} {s : Multiset α} {Λ e σ η : ℝ} (l : 0 < Λ)
  (x : ∀ a ∈ s, (X a).Over k F ∧ h.tilt (X a) Λ ≤ d a ∧ d a * (1 - e) ≤ h.tilt (X a) (Λ / 2))
include l x

theorem exists_law : ∃ θ μ M, h.HasLaw (s.map X).prod Λ θ μ ∧ Spread μ M (Λ * M) ∧ |M - (s.map d).sum| ≤ 9 * e * (s.map d).sum ∧
    1 + θ ≤ exp (2 * e * (s.map d).sum / Λ) := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, _, 0, h.hasLaw_one Λ, ⟨integrable_dirac (by simp), integrable_dirac (by simp), by simp, by simp⟩, by simp⟩
  | cons a s ih =>
    obtain ⟨⟨x, hi, lo⟩, k⟩ := Multiset.forall_mem_cons.1 x
    obtain ⟨θ', ν, M', z, sp', near, small⟩ := ih k
    obtain ⟨θ, μ, y, b, mean, err⟩ := h.exists_hasLaw x l.le
    have := y.finite; have := z.finite
    obtain ⟨M, p, le, i, sp⟩ := exists_spread l.le y.nonneg b
    have mono := h.tilt_mono (X a) (half_pos l).le (half_le_self l.le)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨_, _, M + M', y.mul z, mul_add Λ M M' ▸ sp.conv sp', ?_, ?_⟩
    · have ⟨u, v⟩ := abs_le.1 y.mass
      have u : M - M * θ ≤ h.tilt (X a) Λ - Λ * θ := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left u p]) x.pos
      have v : h.tilt (X a) Λ - Λ * θ ≤ M + M * θ := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left v p]) x.pos
      have := mul_le_mul_of_nonneg_right le y.error_nonneg
      rw [abs_le] at near ⊢; constructor <;> linarith [near.1, near.2]
    · have := z.error_nonneg
      have u : θ ≤ 2 * e * d a / Λ := (le_div_iff₀ l).2 (by linarith)
      calc _ = (θ + 1) * (1 + θ') := by ring
        _ ≤ _ := by rw [mul_add (2 * e), add_div, exp_add]; grw [add_one_le_exp θ, small, u]

theorem even_multiset (t : η ≤ 1) (ls : Λ ≤ σ) (mean : 9 * e * (s.map d).sum ≤ σ) (var : Λ * ((s.map d).sum + σ) ≤ σ ^ 2)
    (small : exp (2 * e * (s.map d).sum / Λ) ≤ 1 + η) : h.Even (s.map X).prod (s.map d).sum (5 * σ) η := by
  obtain ⟨θ, μ, M, z, sp, near, k⟩ := exists_law l x
  have := z.finite
  have s0 := l.trans_le ls
  have z := z.mono le_rfl (η' := η) (by linarith)
  have b : h.Block (s.map X).prod M (σ * (1 + η)) Λ η := ⟨μ, z, (sp.integral_abs s0 (le_trans (by gcongr; linarith [le_of_abs_le near]) var)).trans
    (by linarith [mul_le_mul_of_nonneg_left z.mass_le s0.le])⟩
  exact (b.shift _).even (by nlinarith [z.error_nonneg, near.trans mean]) (by linarith) le_rfl

end

abbrev far : Filter ℕ := hyperfilter ℕ

theorem of_seq {p : ℝ → Prop} (h : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ far (𝓝 0) → (∀ n, ¬p (δ n)) → False) : ∀ᶠ δ in 𝓝[>] 0, p δ := by
  by_contra! n
  obtain ⟨δ, t, k⟩ := exists_seq_forall_of_frequently (n.and_eventually eventually_mem_nhdsWithin)
  exact h δ (fun n => (k n).2) ((t.mono_right nhdsWithin_le_nhds).mono_left Nat.hyperfilter_le_atTop) fun n => (k n).1

theorem exists_limit {f : ℕ → ℝ} {a b : ℝ} (h : ∀ᶠ n in far, f n ∈ Icc a b) : ∃ c ∈ Icc a b, Tendsto f far (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f) h

theorem exists_limit_le {f g : ℕ → ℝ} {b : ℝ} (t : Tendsto g far (𝓝 b)) (h : ∀ n, f n ∈ Icc 0 (g n)) : ∃ c ∈ Icc 0 b, Tendsto f far (𝓝 c) := by
  obtain ⟨c, m, k⟩ := exists_limit ((t.eventually_le_const (lt_add_one b)).mono fun n l => show f n ∈ Icc 0 _ from ⟨(h n).1, (h n).2.trans l⟩)
  exact ⟨c, ⟨m.1, le_of_tendsto_of_tendsto' k t fun n => (h n).2⟩, k⟩

theorem small {ε : ℝ} (e : 0 < ε := by positivity) : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioc 0 ε := Ioc_mem_nhdsGT e

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E) {ε : ℝ}

theorem degree_nonneg (s : Multiset Member) (i) : 0 ≤ (s.map (·.scale i)).sum := Multiset.sum_nonneg <| Multiset.forall_mem_map_iff.2 fun m _ => (m.pos i).le

theorem le_tilt (i) (p : 0 < ε) : ∀ᶠ Λ in atTop, ∀ m, m.scale i * (1 - ε) ≤ ((surface S j).height i).tilt (sys ⊤ (fn S j (S.member m))) (Λ * m.scale i) := by
  obtain ⟨e, k⟩ := exists_change S j
  filter_upwards [S.le_tilt_formula S.formula_coord (by norm_num [S.rk_coord]) i p, eventually_ge_atTop 0] with Λ h z m
  rw [← k, ← e.sys_member]
  exact (S.degree_coord ▸ h m).trans (e.tilt_sys i (S.over_sys m) (mul_nonneg z (m.pos i).le)).ge

theorem eventually_even (i) {H : ℝ} (p : 0 ≤ H) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ s : Multiset Member, (∀ m ∈ s, m.scale i ≤ δ) → (s.map (·.scale i)).sum ≤ H →
    ((surface S j).height i).Even (prod S j s) (s.map (·.scale i)).sum ε ε := by
  obtain ⟨σ, s0, rfl⟩ : ∃ σ > 0, 5 * σ = ε := ⟨ε / 5, by positivity, by ring⟩
  obtain ⟨Λ, ⟨l, ls⟩, -, lv⟩ := ((small s0).and (small (ε := σ ^ 2 / (H + σ)))).exists
  obtain ⟨η, ⟨h0, h1⟩, -, he⟩ := ((small one_pos).and (small e)).exists
  obtain ⟨θ, t0, t⟩ := exists_small (fun θ => max (9 * θ * H - σ) (exp (2 * θ * H / Λ) - (1 + η))) (b := 0) (by simp [s0, h0])
  obtain ⟨c, k, c0⟩ := ((le_tilt S j i t0).and (eventually_gt_atTop 0)).exists
  simp only [max_lt_iff, sub_neg] at t
  filter_upwards [eventually_le_nhds (by positivity : 0 < Λ / 2 / c)] with δ d s m b
  refine Height.Even.mono (even_multiset (e := θ) l (fun a u => ?_) h1 ls (by grw [b, t.1]) (by grw [b]; rwa [← le_div_iff₀ (by positivity)]) (by grw [b, t.2])) le_rfl he
  have x : Degrees S j a.scale (sys ⊤ (fn S j (S.member a))) := by simpa [prod] using Degrees.prod (S := S) (j := j) {a}
  exact ⟨x.over, x.tilt i _ l.le, (k a).trans (Height.tilt_mono _ _ (mul_pos c0 (a.pos i)).le ((le_div_iff₀' c0).1 ((m a u).trans d)))⟩

variable {S j} {δ ζ : ℕ → ℝ} {s : ℕ → Multiset Member} {a : Fin 2 → ℝ} {b : ℕ → Fin 2 → ℝ} {X : ℕ → Sys (Fun E)} {e : ℝ}

theorem even_prod (t : Tendsto δ far (𝓝 0)) (h : ∀ n, ∀ m ∈ s n, ∀ i, m.scale i ≤ δ n) (d : ∀ i, Tendsto (fun n => ((s n).map (·.scale i)).sum) far (𝓝 (a i))) :
    (surface S j).family.Even (fun n => prod S j (s n)) a := by
  refine Varieties.Over.even_of_tendsto (d := fun n i => ((s n).map (·.scale i)).sum) (.of_forall fun _ => over_prod ..) d fun i ε e => ?_
  filter_upwards [t.eventually (eventually_even S j i (H := |a i| + 1) (by positivity) e), (d i).eventually_le_const ((le_abs_self _).trans_lt (lt_add_one _))] with n k l
  simpa [Variety.family] using k _ (fun m u => h n m u i) l

theorem even_plain (t : Tendsto δ far (𝓝 0)) (z : Tendsto ζ far (𝓝 e)) (d : ∀ i, Tendsto (b · i) far (𝓝 (a i))) (h : ∀ n, Plain (ζ n) (δ n) (b n) (s n)) :
    ∃ c, (surface S j).family.Even (fun n => prod S j (s n)) c ∧ ∀ i, |c i - a i| ≤ e := by
  choose c _ k using fun i => exists_limit_le ((d i).add z) fun n => ⟨degree_nonneg (s n) i, (h n).sum_le i⟩
  exact ⟨c, even_prod t (fun n => (h n).scale_le) k, fun i => le_of_tendsto_of_tendsto' ((k i).sub (d i)).abs z fun n => (h n).degree i⟩

theorem even_exact (t : Tendsto δ far (𝓝 0)) (z : Tendsto ζ far (𝓝 0)) (d : ∀ i, Tendsto (b · i) far (𝓝 (a i))) (h : ∀ n, Plain (ζ n) (δ n) (b n) (s n)) :
    (surface S j).family.Even (fun n => prod S j (s n)) a := by
  obtain ⟨c, x, k⟩ := even_plain (S := S) (j := j) t z d h
  rwa [← funext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (k i))]

theorem rational_of_degrees (h : ∀ n, Degrees S j (b n) (X n)) (l : ∀ i, Tendsto (b · i) far (𝓝 (a i))) :
    (surface S j).family.Rational X ∧ ∀ i, (surface S j).family.deg X i ≤ a i :=
  have o : (surface S j).family.Over X := .of_forall fun n => (h n).over
  o.rational fun i Λ => le_of_forall_gt_imp_ge_of_dense fun _ c => o.tilt_le Λ.cast_nonneg <|
    ((l i).eventually_le_const c).mono fun n k => by simpa [Variety.family] using ((h n).tilt i Λ Λ.cast_nonneg).trans k

theorem even_under (t : Tendsto δ far (𝓝 0)) (d : ∀ i, Tendsto (b · i) far (𝓝 (a i))) (h : ∀ n, Under S j (δ n) (b n) (X n)) :
    ∃ Y c, (surface S j).family.Even Y c ∧ (surface S j).family.Incl X Y ∧ ∀ i, c i ≤ a i := by
  choose D s u m l i r using h
  choose c p k using fun i => exists_limit_le (d i) fun n => ⟨degree_nonneg (s n) i, l n i⟩
  have ⟨x, z⟩ := rational_of_degrees u fun _ => t
  have y := (x.even_zero fun i => (z i).antisymm (Varieties.deg_nonneg ..)).mul (even_prod t m k)
  refine ⟨_, _, y, ?_, fun i => by simpa using (p i).2⟩
  choose C N A _ le e f using i
  have f : (D * fun n => prod S j (s n)) = fun n => sys (N n) (A n) := (funext f).symm
  have o := f ▸ y.over
  rw [f, ← funext e]
  refine Varieties.incl_sys (.of_forall le) o (by simp) (tendsto_const_nhds.congr' (o.mono fun n o => ?_))
  have := (congrArg Sys.rank (e n)).trans ((r n).trans (congrArg Sys.rank (congrFun f n)))
  simp only [Sys.rank_sys] at this
  exact ((div_eq_one_iff_eq (Sys.over_sys.1 o).2.2.ne').2 this).symm

end Cuts

namespace Under
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {δ δ' ζ : ℝ}
  {a b : Fin 2 → ℝ} {X Y : Sys (Fun E)} {s : Multiset Member}

theorem «over» : Under S j δ a X → X.Over (surface S j).const (surface S j).field
  | ⟨_, s, d, _, _, i, r⟩ => have o := d.over.mul (over_prod S j s); i.over o (r ▸ o.pos)

theorem nonneg (h : Under S j δ a X) (i) : 0 ≤ a i := let ⟨_, s, _, _, l, _⟩ := h; (Cuts.degree_nonneg s i).trans (l i)

theorem mono (h : Under S j δ a X) (l : δ ≤ δ') (k : ∀ i, a i ≤ b i) : Under S j δ' b X :=
  let ⟨D, s, d, m, u, i⟩ := h; ⟨D, s, d.mono fun _ => l, fun a b i => (m a b i).trans l, fun i => (u i).trans (k i), i⟩

protected theorem mul (h : Under S j δ a X) (k : Under S j δ' b Y) : Under S j (δ + δ') (fun i => a i + b i) (X * Y) := by
  obtain ⟨⟨D, s, d, m, l, i, r⟩, D', s', d', m', l', i', r'⟩ := And.intro h k
  refine ⟨_, s + s', d.mul d', fun a b i => ?_, fun i => by simpa using add_le_add (l i) (l' i), ?_⟩
  · obtain b | b := Multiset.mem_add.1 b
    exacts [by linarith [m a b i, d'.nonneg 0], by linarith [m' a b i, d.nonneg 0]]
  rw [prod_add, mul_mul_mul_comm, Sys.rank_mul, r, r']
  exact ⟨i.mul i' (d.over.mul (over_prod ..)).source, (Sys.rank_mul ..).symm⟩

theorem of_degrees (h : Degrees S j (fun _ => δ) X) : Under S j δ 0 X := ⟨X, 0, h, by simpa using .refl h.over.source⟩

theorem of_plain (h : Plain ζ δ a s) (p : 0 ≤ δ) : Under S j δ (fun i => a i + ζ) (prod S j s) :=
  ⟨1, s, Degrees.one.mono fun _ => p, h.scale_le, h.sum_le, by simpa using .refl (over_prod ..).source⟩

theorem degrees (h : Under S j δ a X) : Degrees S j (fun i => δ + a i) X := by
  have ⟨D, s, d, _, l, u, r⟩ := h
  have y := d.mul ((Degrees.prod s).mono l)
  exact ⟨h.over, fun i Λ p => (le_of_mul_le_mul_left (by simpa only [r] using Height.tilt_isSub ((surface S j).height i) u y.over p) y.over.pos).trans (y.tilt i Λ p)⟩

end RankTwoForms.Heights.Under
