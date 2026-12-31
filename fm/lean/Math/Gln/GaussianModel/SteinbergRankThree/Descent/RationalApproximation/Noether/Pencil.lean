import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Intersection
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.InjectiveMultiplication

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

theorem exists_growsAt {Ω : Lin} [Tensor Ω] [Complete Ω] {k₀ k E : SubField Ω} {F : Sys Ω} {ε m : ℝ} (h₀ : k₀.Rich) (h : k.Rich) (le : k₀ ≤ k) (o : E ≤ old k₀)
    (f : F.Over k₀ E) (e : 0 < ε) (m0 : 0 ≤ m) : ∃ U : Sys Ω, U.IsSub k₀ F ∧ U.rank = F.rank ∧ U.size ≤ (m + 1) * U.rank ∧ GrowsAt k ε m F 1 (sys ⊥ ⊥) U ∧
      ∀ V G : Sys Ω, G.Over k₀ E → V.IsSub k₀ G → ∃ M, IsSquare k (V * U) (G * U) (V * F) M ∧ M.IsSub k₀ (G * F) ∧ GrowsAt k ε m F G V M := by
  obtain ⟨N, A, rfl⟩ := F.exists_rep
  obtain ⟨n, a, w⟩ := Sys.over_sys.1 f
  obtain ⟨U, S, u, g⟩ := exists_isSample h₀ le n (o a) (mul_pos e w) m0
  have ⟨oN, oA, oU⟩ := g.on
  refine ⟨sys U A, Sys.isSub_sys u g.le A, by simp [g.excessEqExcess], by simpa [g.excessEqExcess] using g.rk_le, ?_, ?_⟩
  · simpa [Sys.one_def] using g.growsAt (Y₀ := ⊥) (Y₁ := ⊤) (B := ⊥) h e.le m0 w (by simp) (Class.bot _) (Class.top _) (Class.bot _) (Class.bot _) (Class.top _) bot_le
  rintro _ _ o ⟨V, G, B, v, l, rfl, rfl⟩
  obtain ⟨V, G, B, oV, oG, oB, v, l, a, b⟩ : ∃ V' G' B', On Sᶜ V' ∧ On Sᶜ G' ∧ On Sᶜ B' ∧ k₀ V' ∧ V' ≤ G' ∧ sys V B = sys V' B' ∧ sys G B = sys G' B' := by
    obtain ⟨T, t, a, b, c⟩ := Site.exists_large ((eventually_on V).and ((eventually_on G).and (eventually_on B)))
    obtain ⟨σ, d⟩ := Site.exists_disjoint t g.countable
    exact ⟨_, _, _, On.compl (On.image a σ) d, On.compl (On.image b σ) d, On.compl (On.image c σ) d, by simp [v, l]⟩
  obtain ⟨c, -, p⟩ := Sys.over_sys.1 (b ▸ o)
  have mul {X Y} (x : On Sᶜ X) (y : On S Y) := sys_mul_of_disjoint disjoint_compl_left x oB y oA
  have lU := g.le
  rw [a, b, mul oV oU, mul oG oU, mul oV oN, mul oG oN]
  exact ⟨_, ⟨_, _, _, _, ⟨le (k₀.inf v u), le (k₀.inf c u), le (k₀.inf v n), by gcongr, by gcongr⟩, rfl, rfl, rfl, rfl⟩,
    Sys.isSub_sys (Class.sup _ (k₀.inf c u) (k₀.inf v n)) (sup_le (by gcongr) (by gcongr)) _, g.growsAt h e.le m0 w p oV oG oB (le v) (le c) l⟩

theorem GrowsAt.mono {Ω : Lin} [Tensor Ω] {k : SubField Ω} {F S S₀ W : Sys Ω} {ε δ m : ℝ} (h : GrowsAt k ε m F S S₀ W) (le : ε ≤ δ) : GrowsAt k δ m F S S₀ W :=
  fun M _ _ _ o t l l' => have := (M * S).rank_nonneg; have := F.rank_nonneg
    have ⟨P, z, a, b, c, d⟩ := h o t l l'; ⟨P, z, a, b, by grw [← le]; exact c, by grw [← le]; exact d⟩

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω (Fin 2))

structure Smaller (k E : ∀ n, SubField (Ω n)) : Prop where
  rich (n) : (k n).Rich
  le (n) : k n ≤ 𝓕.const n
  old (n) : E n ≤ old (k n)
  box {a : Fin 2 → ℝ} : 0 ≤ a → ∃ X, 𝓕.Box X a ∧ ∀ᶠ n in 𝓕.𝒰, (X n).Over (k n) (E n)

structure Pencil (i : Fin 2) (l m : ℝ) (F U : ∀ n, Sys (Ω n)) : Prop where
  pos : 0 < m
  box : 𝓕.Box F (Pi.single i l)
  gen : Gen 𝓕 U F
  size : ∀ᶠ n in 𝓕.𝒰, (U n).size ≤ (m + 1) * (U n).rank
  grows : Grows 𝓕 m F 1 (fun _ => sys ⊥ ⊥) U

structure IsPencilSum (l₀ l₁ m : ℝ) (F U G V M : ∀ n, Sys (Ω n)) : Prop where
  left : Pencil 𝓕 0 l₀ m F U
  right : Pencil 𝓕 1 l₁ m G V
  square : Square 𝓕 (V * U) (G * U) (V * F) M
  gen : Gen 𝓕 M (G * F)
  grows : Grows 𝓕 m F G V M

def Sharp (X : ∀ n, Sys (Ω n)) (a : Fin 2 → ℝ) : Prop := ∀ ⦃T b σ⦄, 𝓕.Even T b → 0 < σ → ∀ i, SlopesLe 𝓕 (T * X) i σ (b i + a i)

variable {𝓕} {X Y Z F U S S₀ W : ∀ n, Sys (Ω n)} {k E : ∀ n, SubField (Ω n)} {i : Fin 2} {a b : Fin 2 → ℝ} {m t c l l₀ l₁ σ ρ ε Λ : ℝ}

theorem sharp_of_even (z : 𝓕.Even Z a) : Sharp 𝓕 Z a := fun _ _ _ t s i _ p => ((t.mul z).sub s p).imp_right (· i)

theorem Sharp.mul (x : Sharp 𝓕 X a) (y : 𝓕.Even Y b) : Sharp 𝓕 (X * Y) (a + b) := fun _ _ _ t s i => by
  convert x (t.mul y) s i using 1
  · ac_rfl
  · simp; ring

theorem Gen.sharp (g : Gen 𝓕 (X * Y) Z) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Even Z a) : Sharp 𝓕 X a := fun T b σ t s i P p => by
  have r := ((t.rational.mul x).of_share s p).1
  have d := (sharp_of_even z t (half_pos s) i (P * Y) <| by
    filter_upwards [p, g.sub, y.over, t.over, z.over, g.share.eventually_const_le one_half_lt_one] with n p g y t z half
    rw [le_div_iff₀ z.pos] at half
    simp only [Pi.mul_apply, Sys.rank_mul] at p g half ⊢
    exact ⟨(p.1.mul_right y.source).trans (mul_assoc (T n) .. ▸ g.mul_left t.source), by
      linarith [mul_le_mul_of_nonneg_right p.2 y.pos.le, mul_le_mul_of_nonneg_right half (mul_pos s t.pos).le]⟩).2
  exact ⟨r, by linarith [deg_mul r y i, 𝓕.deg_nonneg Y i]⟩

variable [∀ n, Complete (Ω n)]

theorem Smaller.exists_isPencilSum (h : Smaller 𝓕 k E) (p₀ : 0 ≤ l₀) (p₁ : 0 ≤ l₁) (m0 : 0 < m) :
    ∃ F U G V M, IsPencilSum 𝓕 l₀ l₁ m F U G V M ∧ ∀ᶠ n in 𝓕.𝒰, (M n).Over (k n) (E n) := by
  obtain ⟨j, top⟩ := 𝓕.unbounded.out
  have mono {n} {X Y : Sys (Ω n)} : X.IsSub (k n) Y → X.IsSub (𝓕.const n) Y := fun ⟨C, N, A, c, e⟩ => ⟨C, N, A, h.le n c, e⟩
  have grows {F S S₀ W : ∀ n, Sys (Ω n)} (g : ∀ᶠ n in 𝓕.𝒰, GrowsAt (𝓕.const n) (1 / (j n + 1)) m (F n) (S n) (S₀ n) (W n)) : Grows 𝓕 m F S S₀ W := fun ε e => by
    filter_upwards [g, (Stable.tendsto_inv top).eventually_le_const e] with n g using g.mono
  have pencil (i) {l} (p : 0 ≤ l) : ∃ F U, Pencil 𝓕 i l m F U ∧ ∀ᶠ n in 𝓕.𝒰, (F n).Over (k n) (E n) ∧ (U n).IsSub (k n) (F n) ∧
      ∀ V G : Sys (Ω n), G.Over (k n) (E n) → V.IsSub (k n) G → ∃ M, IsSquare (𝓕.const n) (V * U n) (G * U n) (V * F n) M ∧ M.IsSub (k n) (G * F n) ∧
        GrowsAt (𝓕.const n) (1 / (j n + 1)) m (F n) G V M := by
    obtain ⟨F, f, o⟩ := h.box (Pi.single_nonneg (i := i).2 p)
    obtain ⟨U, u⟩ := Filter.skolem.1 (o.mono fun n o => exists_growsAt (ε := 1 / (j n + 1)) (h.rich n) (𝓕.term n).rich (h.le n) (h.old n) o (by positivity) m0.le)
    refine ⟨F, U, ⟨m0, f, ⟨⟨?_, f.even.over, (Alike.refl f.even.over).share.congr' ?_⟩, ?_⟩, ?_, grows ?_⟩, ?_⟩ <;>
      filter_upwards [u, o, f.even.over] with n ⟨s, r, size, g, sectionSystem⟩ o f
    exacts [(mono s).over f (r ▸ f.pos), by rw [r], mono s, size, g, ⟨o, s, sectionSystem⟩]
  obtain ⟨F, U, f, u⟩ := pencil 0 p₀
  obtain ⟨G, V, g, v⟩ := pencil 1 p₁
  obtain ⟨M, w⟩ := Filter.skolem.1 ((u.and v).mono fun n ⟨u, v⟩ => u.2.2 _ _ v.1 v.2.1)
  obtain ⟨lo, hi⟩ := (g.gen.1.mul f.gen.1).between (w.mono fun n w => ⟨w.1.isSub.1.trans w.1.isSub.2, mono w.2.1⟩)
  refine ⟨F, U, G, V, M, ⟨f, g, ⟨lo.1, w.mono fun _ => And.left⟩, hi, grows (w.mono fun _ w => w.2.2)⟩, ?_⟩
  filter_upwards [u, v, w, hi.left] with n u v w o using w.2.1.over (v.1.mul u.1) o.pos

theorem hull_lt (x : 𝓕.Rational X) (s : 0 < σ) (l : 0 < Λ) (h : 𝓕.vol (𝓕.cls X) < σ ^ 2 * Λ) : 𝓕.hull X Λ < σ * Λ := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ((hull_pow_le x l.le).trans_lt ?_)
  simp only [volume_eq_vol (.cls X), Fintype.card_fin, Nat.add_one_sub_one, pow_one]
  linarith [mul_lt_mul_of_pos_right h l]

theorem Grows.eventually_le (g : Grows 𝓕 m F S S₀ W) (f : 𝓕.Box F (Pi.single i l)) (x : 𝓕.Rational S) (w : 𝓕.Over W)
    (p : Stable.Piece 𝓕 S₀ (fun n => (S₀ n).rank / (S n).rank) ρ) (sharp : Sharp 𝓕 S a) (m0 : 0 < m) (mt : m ≤ t) (lt : t * a i < l) (l0 : 0 ≤ Λ) :
    ∀ᶠ Λ' in atTop, m * 𝓕.hull S Λ + (t - m) * (ρ * 𝓕.hullOver .univ S₀ Λ) ≤ 𝓕.hull W Λ' + 1 := by
  obtain ⟨σ, s, small⟩ := Degree.exists_small (fun σ => max σ (max (2 * t * Λ * σ) (t * (σ + a i) - (1 - σ) * l + 1))) (b := 1) (by simpa)
  simp only [max_lt_iff] at small
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (r := (σ * σ) ^ 2) (by positivity)).eventually_gt_atTop (𝓕.vol (𝓕.cls (S * F)))] with Λ' l' high
  refine (g.hull_le (c := σ + a i) f x.over w p ((eventually_width_le_of_mem .univ s).mono fun T thin P h => ?_) m0 mt s s.le small.1.le (by linarith) l0 l'
    (hull_lt (x.mul f.even.rational) (by positivity) l' high)).trans (by linarith)
  exact (sharp T.even s i P h).imp_right fun _ => by linarith [thin i (by simp)]

namespace Pencil

theorem piece : Stable.Piece 𝓕 (S * fun _ => sys ⊥ ⊥) (fun n => (S n * sys ⊥ ⊥).rank / (S n).rank) 0 := ⟨by simp, by simp⟩

variable (p : Pencil 𝓕 i l m F U)
include p

theorem rational : 𝓕.Rational U := p.gen.incl.rational p.gen.left p.box.even.rational

theorem deg_le (j) : 𝓕.deg U j ≤ Pi.single (M := fun _ => ℝ) i l j := p.box.even.deg_eq ▸ p.gen.incl.deg_le p.gen.left p.box.even.rational j

theorem hull_le (x : 𝓕.Over S) (l : 0 ≤ Λ) : 𝓕.hull (S * U) Λ ≤ (m + 1) * 𝓕.hull S (Λ / (m + 1)) := by
  have m0 := p.pos
  refine le_of_tendsto_of_tendsto ((Alike.refl (x.mul p.gen.left)).tendsto l) (((Alike.refl x).tendsto (by positivity)).const_mul _)
    (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [T.over.mul x, p.gen.left, p.size] with n o u size
  have := T.κ_pos n
  simp only [Pi.mul_apply, ← mul_assoc (T.sys n)] at o ⊢
  generalize T.sys n * S n = X at o ⊢
  obtain ⟨Y, y, e, -⟩ := Sys.exists_minimiser (Λ := Λ / (m + 1) * T.κ n) o.source (by positivity)
  have := sub_nonneg.2 y.size_le; have := o.pos; have := u.pos
  grw [Sys.rank_mul, (y.mul_right u.source).cost_raw_le_size_sub_add_mul_rank (by positivity), e, Sys.size_mul, Sys.size_mul, ← sub_mul, size, Sys.rank_mul]
  exact le_of_eq (by field_simp)

theorem le_vol (x : Full 𝓕 S) (l : 0 ≤ Λ) : 𝓕.hull (S * U) Λ ≤ (m + 1) * 𝓕.vol (𝓕.cls S) := by
  have := p.pos
  grw [p.hull_le x.rational.over l, x.hull (by positivity), min_le_left]

theorem vol_le (x : Full 𝓕 S) (sharp : Sharp 𝓕 S a) (lt : m * a i < l) : ∀ᶠ Λ in atTop, m * 𝓕.vol (𝓕.cls S) ≤ 𝓕.hull (S * U) Λ + 1 := by
  have g := p.grows.mul_left x.rational.over
  rw [mul_one] at g
  exact (g.eventually_le p.box x.rational (x.rational.over.mul p.gen.left) piece sharp p.pos le_rfl lt x.pos.le).mono (by simp [x.hull x.pos.le])

omit p in
theorem uniform (𝓕 : Varieties Ω (Fin 2)) (c : ℝ) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ r in atTop, ∀ D, ∀ᶠ L in atTop, ∀ ⦃i m q S F U⦄, Pencil 𝓕 i (r * m) m F U → 0 < q →
    𝓕.Rational S → 𝓕.deg S i ≤ c → 𝓕.vol (𝓕.cls (S * F)) ≤ D * (m * q) → m * (𝓕.hull S (Λ * q) - ε * q) ≤ 𝓕.hull (S * U) (L * (m * q)) := by
  obtain ⟨σ, s, small⟩ := Degree.exists_small (fun σ => 2 * Λ * σ) (b := ε) (by simpa)
  filter_upwards [eventually_gt_atTop (2 * ((1 + c) / σ))] with r long D
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (r := (2⁻¹ * σ) ^ 2) (by positivity)).eventually_gt_atTop D] with L l' high i m q S F U p q0 x d v
  have g := p.grows.mul_left x.over
  rw [mul_one] at g
  have mq := mul_pos p.pos q0
  have := g.hull_le (c := (1 + c) / σ) (θ := 2⁻¹) p.box x.over (x.over.mul p.gen.left) piece ((eventually_width_le_of_mem .univ one_pos).mono fun T thin P h =>
      ((T.rational.mul x).of_share s h).imp_right fun h => by grw [h i, deg_mul T.rational x, T.even.deg_eq, thin i (by simp), d])
    p.pos le_rfl s (by norm_num) (by norm_num) (by linarith [mul_lt_mul_of_pos_right long p.pos]) (mul_nonneg l q0.le) (mul_pos l' mq)
    (hull_lt (x.mul p.box.even.rational) (by positivity) (mul_pos l' mq) (v.trans_lt ((mul_lt_mul_of_pos_right high mq).trans_eq (mul_assoc ..))))
  linarith [mul_lt_mul_of_pos_right small mq]

end Pencil
end SteinbergRankThree.Descent.Noether
