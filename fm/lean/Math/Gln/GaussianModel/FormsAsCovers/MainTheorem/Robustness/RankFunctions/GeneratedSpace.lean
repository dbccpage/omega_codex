import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Relations

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory Finset
open RamanujanBound (GrMod)
open Submodule (span)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Summit.Model.Over (mem_step)
open Free (comb)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

variable {G : Degrees H} {n : Deg H → ℕ} {v g : Deg H} {ω : ℝ}

set_option maxHeartbeats 800000 in
open Free Submodule ENNReal in
theorem exists_gen {ι κ m : Type} [Fintype ι] [Fintype κ] [Fintype m] [Algebra ℚ K] (w : ι → κ → m → K) {n : ℕ} (z : 0 < n) {ε : ℝ≥0∞} (p : ε ≠ 0) {V : Submodule Kᵐᵒᵖ (m → K)}
    (mem : ∀ a j, w a j ∈ V) : ∃ (Z : Submodule Kᵐᵒᵖ (ι → K)) (y : κ → K), Rk ⊤ Z ≤ n * Rk V ⊥ ∧ ∀ c ∈ Z, Rk (span Kᵐᵒᵖ (.range fun j => comb (w · j) (ev <| c ·))) ⊥ ≤
      Rk (span Kᵐᵒᵖ (.range fun a => comb (w a) fun j => od (y j * corner K n))) ⊥ + ε := by
  obtain ⟨T, cT, lies⟩ := exists_lies (w, od (corner K n))
  simp only [lies_prod] at lies
  have cA : (T ∩ .range even).Countable := cT.mono Set.inter_subset_left
  obtain ⟨y, Z, co, h⟩ := exists_kernel w z p mem (lying K (T ∩ .range even)ᶜ) fun c => (lies_range_odd_oddEmbedding c).mono fun _ o e => disjoint_halves.notMem_of_mem_left e.2 o
  obtain ⟨W, img⟩ := Mx.exists_eq_img (saturated_iff_fg.1 (Rk.closed_closure Z))
  obtain ⟨g, fg, ev'⟩ := exists_into cA (Nominal.lies fun p : ι × ι => W p.1 p.2) even
  choose B e using fun a => Rate.exists_ev ((ev'.mono (Set.union_subset (fun _ m => m.1.2) le_rfl)).apply a)
  have rk : Mx.rk (.of (B ⟨·, ·⟩)) = Mx.rk W := by
    rw [← Weak.Action.rk_map ev, ← Weak.Action.rk_map (MulSemiringAction.toRingHom 𝔖 K g) W]; exact congrArg _ (Matrix.ext fun _ _ => e _)
  obtain ⟨u, onto⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : ι × ι => W p.1 p.2)
  obtain ⟨_, ⟨θ, rfl⟩, off, swap⟩ := OpField.swaps g _ u cA fg
  replace e (a) : ev (B a) = θ * W a.1 a.2 * ↑θ⁻¹ := by obtain ⟨k, (q : _ = W _ _)⟩ := onto ⟨a, rfl⟩; rw [← q, swap, θ.mul_inv_cancel_right, q, e]; rfl
  obtain ⟨γ, fγ, od'⟩ := exists_into (x := fun j => (y j).1) cT (lies_pi.2 fun j => (y j).2) odd
  choose v k using fun j => exists_oddEmbedding_eq ((od'.mono (Set.union_subset (fun t m => (TestsBoundedBy.even_or_odd t).resolve_left (m.2 ⟨m.1, ·⟩)) le_rfl)).apply j)
  refine ⟨Mx.img (.of (B ⟨·, ·⟩)), v, by rwa [Mx.Rk_top_img, rk, ← Mx.Rk_top_img, ← img, Rk.closure_right], ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (Rk.triangle ..).trans ((add_le_add (le_trans (Rk.mono_left ?_) ((Rk.closure_left ..).trans_le (h θ off))) (le_trans (le_of_eq ?_) (Rk_copy_le γ⁻¹ _))).trans_eq (add_comm ..))
  · refine span_le.2 (Set.range_subset_iff.2 fun j => ?_)
    have le : Rk.closure Z ≤ (Rk.closure (⨆ j, Z.map (comb (op θ.1 • w · j)))).comap (comb (op θ.1 • w · j)) := by
      rw [← Rk.closure_comap]; exact Rk.closure_mono (map_le_iff_le_comap.1 (le_iSup_of_le j le_rfl))
    refine Set.mem_of_eq_of_mem ?_ (mem_comap.1 (@le (W *ᵥ fun i => θ⁻¹.1 * ev (x i)) (img.ge ⟨_, Mx.lin_apply ..⟩)))
    simp only [Free.comb_apply, ← mul_smul, ← op_mul]
    exact sum_congr rfl fun i _ => congrArg (op · • _) (by simp [mulVec, dotProduct, e, mul_sum, mul_assoc])
  rw [← Set.range_comp]
  refine congrArg (fun f => Rk (span Kᵐᵒᵖ (.range f)) ⊥) (funext fun a => eq_inv_smul_iff.2 (funext fun i => ?_))
  have this (j) : γ • w a j i = w a j i := congr($(lies.1.fixed fγ) a j i)
  simp [smul_sum, k, this, lies.2.fixed fγ]

def Generated (R : Rows K (ample H) n Y.all.sec) : Prop := ∀ ⦃a b g : Deg H⦄ ⦃x⦄, ample H a → IsConvex (a - d • g).1 → a + g = b → Y.all.IsChart g x →
  Mx.img (R.act b b 1) ≤ ⨆ i, Mx.img (R.act a b (x i))

theorem ex_step {A : Type} [Ring A] {sec : (P → ℝ) → AddSubgroup A} {R : Rows K G n sec} {x : Fin (d + 1) → A} {U V} (m : ∀ i, x i ∈ sec ↑(b - a))
    (l : Mx.img (R.act b b 1) ≤ ⨆ i, Mx.img (R.act a b (x i))) (k : ∀ i, ∀ v ∈ U, R.act a b (x i) *ᵥ v ∈ V) : ex (Mx.img (R.act b b 1)) V ≤ (d + 1) * ex (Mx.img (R.act a a 1)) U := by
  refine (ex_mono l le_rfl).trans ((Products.Rough.ex_iSup_le ..).trans ((sum_le_card_nsmul _ _ (ex (Mx.img (R.act a a 1)) U) fun i _ => ?_).trans_eq (by simp)))
  rw [← R.mul_one (m i), Mx.img_mul]
  exact (ex_mono le_rfl (Submodule.map_le_iff_le_comap.2 (k i))).trans (ex_map_le (Mx.lin (R.act a b (x i))) ..)

theorem Generated.growth {R : Rows K (ample H) n Y.all.sec} (gen : Generated R) {k : ℕ} (c : IsConvex v.1) (low : ample H (b - ((d + 1) * k) • v))
    (l : ∀ j < k, R.Kernels (b - (j + 1) • v) v ω) : k * (R.dim (b + v) - R.dim b) ≤ (d + 1) * (R.dim b + k * ω) := by
  obtain ⟨z, mem, unit⟩ := Y.exists_central c
  have up {j a} (l : j ≤ (d + 1) * k) (e : b - j • v = a) : ample H a := by convert ample_ray low c ((d + 1) * k - j) using 1; rw [← e, sub_nsmul _ l]; abel
  have coker a : ex (Mx.img (R.act (a + v) _ 1)) (Mx.img (R.act a (a + v) z)) = R.dim (a + v) - Mx.rk (R.act a (a + v) z) :=
    ex_of_le ((congrArg _ (R.one_mul (mem_step mem a))).ge.trans (Mx.img_mul_le ..))
  have key j (m : j ∈ range k) : R.dim (b + v) - R.dim b ≤ (d + 1) * (R.dim (b - j • v) - R.dim (b - (j + 1) • v) + ω) := by
    rw [mem_range] at m
    obtain ⟨x, chart, -⟩ := Summit.Near.exists_chart_eq Y ⟨_, convex_nsmul c (j + 1)⟩
    have sec {a b : Deg H} (e : b - a = (j + 1) • v) i : (x i).1 ∈ Y.all.sec ↑(b - a) := e ▸ Y.mem_of_isChart chart i
    have := ex_step (R := R) (a := b - (j + 1) • v + v) (b := b + v) (U := Mx.img (R.act (b - (j + 1) • v) _ z)) (V := Mx.img (R.act b _ z)) (sec (by abel))
      (gen (g := (j + 1) • v) (up (j := j) (by nlinarith) (by module)) (Weak.isConvex_of_ample (up (j := j + d * (j + 1)) (by nlinarith) (by module))) (by abel) chart) <| by
        rintro i _ ⟨w, rfl⟩
        exact ⟨R.act _ b (x i) *ᵥ w, by rw [Mx.lin_apply, Mx.lin_apply, mulVec_mulVec, mulVec_mulVec, R.mul (up (j := 0) zero_le (by simp)) (sec (by abel) i) (mem_step mem _),
          R.mul (up (j := j) (by nlinarith) (by module)) (mem_step mem _) (sec (by abel) i), Subring.mem_center_iff.1 z.2]⟩
    rw [coker, coker, congrArg R.dim (show b - (j + 1) • v + v = b - j • v by module)] at this
    exact (sub_le_sub_left (R.rk_le_left (mem_step mem b)) _).trans (this.trans (by gcongr _ * ?_; linarith only [l j m z mem unit]))
  have := sum_le_sum key
  rw [← mul_sum, sum_add_distrib, sum_range_sub' fun j => R.dim (b - j • v)] at this
  simp only [sum_const, card_range, nsmul_eq_mul, zero_smul, sub_zero] at this
  exact this.trans (by gcongr; exact sub_le_self _ (R.dim_nonneg _))

theorem Generated.thick {R : Rows K (ample H) n Y.all.sec} (gen : Generated R) (g : ample H a) {ε : ℝ} (p : 0 < ε)
    (ker : ∀ ω > 0, ∃ δ > (0 : ℝ), ∀ x ∈ Set.Icc (-δ) δ, ∀ θ ∈ Set.Ioc 0 δ, R.Kernels (a + x • 𝐡) (θ • 𝐡) ω) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ b ∈ [a, a - θ • 𝐡], R.dim (b + θ • 𝐡) ≤ R.dim b + ε ∧ R.Kernels b (θ • 𝐡) ε := by
  obtain ⟨ω, ω0, small⟩ := exists_pos_mul_lt p (2 * (d + 1))
  obtain ⟨δ, δ0, ker⟩ := ker ω ω0
  obtain ⟨k, large⟩ := exists_lt_nsmul ω0 (R.dim a + ω)
  rw [nsmul_eq_mul] at large
  have k0 : (0 : ℝ) < k := by nlinarith [R.dim_nonneg a]
  have lim {c : ℝ} (p : 0 < c) : Tendsto (c * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul p (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, (lim (c := k + 1) (by positivity)).eventually (Ioc_mem_nhdsGT δ0), (lim (c := (d + 1) * k + 1) (by positivity)).eventually ((ample H).down g)]
    with θ (z : 0 < θ) ⟨_, l⟩ low
  replace ker (j : ℕ) (m : j ≤ k + 1) {b} (e : a + (-(j * θ)) • 𝐡 = b) : R.Kernels b (θ • 𝐡) ω :=
    have : (j : ℝ) ≤ k + 1 := mod_cast m; e ▸ ker _ ⟨by nlinarith, by nlinarith [j.cast_nonneg (α := ℝ)]⟩ θ ⟨z, by nlinarith⟩
  have c : IsConvex (θ • 𝐡).1 := Divisors.smul_mem z.le H.2
  have main (j : ℕ) (m : j ≤ 1) {b} (e : a + (-(j * θ)) • 𝐡 = b) (size : R.dim b ≤ R.dim a + ω) : R.dim (b + θ • 𝐡) ≤ R.dim b + ε ∧ R.Kernels b (θ • 𝐡) ε := by
    refine ⟨?_, fun s i u => (ker j (by omega) e s i u).trans (by gcongr; nlinarith [d.cast_nonneg (α := ℝ)])⟩
    have := gen.growth (b := b) (k := k) c (by convert ample_ray low c (1 - j) using 1; rw [← e, sub_nsmul _ m, Summit.Model.Over.lower]; module)
      fun i _ => ker (j + (i + 1)) (by omega) (by rw [← e]; push_cast; module)
    grw [show R.dim b + k * ω ≤ k * (2 * ω) by linarith, mul_left_comm, mul_le_mul_iff_right₀ k0] at this
    linarith only [this, small]
  obtain ⟨s, m, u⟩ := Y.exists_central c
  simpa using And.intro (main 0 zero_le (b := a) (by simp) (by linarith)) (main 1 le_rfl (b := a - θ • 𝐡) (by module) ((ker 1 (by omega) (by module) s m u).trans
    (add_le_add_left ((R.rk_le_right (mem_step m _)).trans_eq (by simp)) _)))

section
variable (R : Rows K G n Y.all.sec) (up : ∀ {a}, ample H a → G (a + e)) {Q : ∀ a, Matrix (Fin (n a)) (Fin (n a)) K}
  (st : ∀ {a b : Deg H} {s}, s ∈ Y.all.sec ↑(b - a) → Q b * (R.act a b s * Q a) = R.act a b s * Q a)

theorem mem_shift {A : Type} [Ring A] {sec : (P → ℝ) → AddSubgroup A} {s} (m : s ∈ sec ↑(b - a)) (e : Deg H) : s ∈ sec ↑(b + e - (a + e)) := by rwa [add_sub_add_right_eq_sub]

open Classical in
def part : Rows K (ample H) (fun a => n (a + e)) Y.all.sec where
  act a b s := if ample H a ∧ ample H b then R.act (a + e) (b + e) s * Q (a + e) else 0
  add m l := by split_ifs <;> simp [R.add (mem_shift m e) (mem_shift l e), Matrix.add_mul]
  mul {a b c s t} g m l := by
    by_cases p : ample H a <;> by_cases q : ample H c <;> simp [p, q, g]
    rw [Matrix.mul_assoc, st (mem_shift m e), ← Matrix.mul_assoc, R.mul (up g) (mem_shift m e) (mem_shift l e)]
  off _ h := ite_eq_right h
  one := R.one

variable {R up st}

theorem part_act (p : ample H a) (q : ample H b) (s) : (part R up st).act a b s = R.act (a + e) (b + e) s * Q (a + e) := ite_eq_left ⟨p, q⟩

theorem kernels_part (k : R.Kernels (a + e) v ω) (g : ample H a) (c : IsConvex v.1) : (part R up st).Kernels a v ω := fun s m u => by
  have := Summit.Model.rk_frobenius (R.act (a + e) (a + e + v) s) (R.act _ _ 1) (Q (a + e))
  rw [R.mul_one (mem_step m _)] at this
  rw [Rows.dim, part_act g g, part_act g ((ample H).add g c), congrArg (fun b => Mx.rk (R.act (a + e) b s * Q (a + e))) (add_right_comm a v e)]
  linarith only [this, show Mx.rk _ ≤ _ from k s m u]

theorem part_smul (o : ∀ a i j, Lies (.range odd) (Q a i j)) {s} {γ : 𝔖} (h : R.act (a + e) (b + e) (γ • s) = spare γ • R.act _ _ s) :
    (part R up st).act a b (γ • s) = spare γ • (part R up st).act a b s := by
  unfold part; dsimp only; split_ifs; swap; simp
  ext i j; simp [h, mul_apply, smul_sum, fun i j => (o (a + e) i j).fixed (g := spare γ) (by simp)]

theorem part_const {s} {x : K} (h : R.act (a + e) (a + e) s = x • R.act _ _ 1) : (part R up st).act a a s = x • (part R up st).act a a 1 := by
  unfold part; dsimp only; split_ifs <;> simp [h]

theorem rk_cols {α : Type} [Fintype α] (y : α → K) (x : K) : Mx.rk (.of fun j (_ : α) => y j * x) ≤ ‖x‖ := by
  let u : Matrix α Unit K := .of fun j _ => y j
  let w : Matrix Unit α K := .of fun _ _ => 1
  rw [show (Matrix.of fun j _ => y j * x) = u * diagonal (fun _ : Unit => x) * w by ext; simp [mul_apply, u, w]]
  exact (Mx.rk_mul_le_left ..).trans ((Mx.rk_mul_le_right ..).trans (by simp))

set_option maxHeartbeats 400000 in
theorem gen_part [Algebra ℚ K] (o : ∀ a i j, Lies (.range odd) (Q a i j)) (hall : Hall R (a + e) v ω) (g : ample H a) (c : IsConvex v.1) (eq : a + v = b) {ε} (p : 0 < ε) :
    Gen (part R up st) a b (ω + ε) (R.dim (a + e + v)) := hall.large.mono fun _ hall ι _ s fixed N Λ ρ m pos z lt => by
  subst eq
  rw [add_sub_cancel_left] at m
  choose Ξ k using fun i j => exists_oddEmbedding_eq (o (a + e) i j)
  obtain ⟨Z, y, co, large⟩ := exists_gen (fun i j k => (R.act (a + e) (a + e + v) (s i) * Q (a + e)) k j) pos (ENNReal.ofReal_pos.2 p).ne' (V := Mx.img (R.act _ (a + e + v) 1))
    fun i j => by rw [← R.one_mul (mem_step (m i) _), Matrix.mul_assoc]; exact Mx.img_mul_le _ _ (Mx.col_mem ..)
  obtain ⟨x, mem, l⟩ := hall fixed (.of Ξ) m z (co.trans_lt (by
    rwa [Mx.Rk_img, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul N.cast_nonneg, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg N.cast_nonneg (Mx.rk_nonneg _))]))
  refine ⟨.of fun j _ => y j * corner K N, ?_, ?_⟩
  · exact (rk_cols y _).trans_eq corner_spec.2
  rw [show (Matrix.of Ξ).map od = Q (a + e) from Matrix.ext k] at l
  simp only [Rows.dim, part_act g g, part_act g ((ample H).add g c)]
  rw [congrArg (fun b => Mx.rk (.of fun k (p : ι × _) => (R.act (a + e) b (s p.1) * Q (a + e) * (Matrix.of fun j (_ : Fin (n (a + e))) => y j * corner K N).map od) k p.2))
    (add_right_comm a v e), add_comm ω, ← add_assoc]
  refine l.trans (add_le_add_left ((ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg _) p.le)).1 ?_) _)
  rw [ENNReal.ofReal_add (Mx.rk_nonneg _) p.le, ← Mx.Rk_img, ← Mx.Rk_img, Mx.img_eq_span]
  refine le_of_eq_of_le (congrArg (fun f => Rk (span Kᵐᵒᵖ (.range f)) ⊥) (funext₂ fun j k => ?_)) ((large x mem).trans
    (add_le_add_left (Rk.mono_left (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))) _))
  · have this i l := ((lies_ev (x i)).apart (o (a + e) l j) disjoint_halves).commute.eq
    simpa [mul_apply, Matrix.sum_apply, sum_mul, mul_assoc, this] using sum_comm
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin (n (a + e)))
  · simp
  exact Set.mem_of_eq_of_mem (funext fun k => by simp only [Free.comb_apply, Finset.sum_apply]; rfl) (Mx.col_mem _ (i, j))

end

theorem lies_move {S} {x : K} (l : Lies S x) : Lies (even '' S) (ev x) := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨γ, k⟩ := Site.exists_extend c even.injective.injOn
  rw [show ev x = _ from move_eq even l k]
  exact (l.image γ).mono ((Set.image_congr k).trans_subset (Set.image_mono sub))

namespace Bed
variable (Γ : Bed H 𝕋) (e)

def spanned (a : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ (Fin (Γ.n a) → 𝕋.base.C) :=
  ⨅ (T : Matrix (Fin (Γ.n a)) _ 𝕋.base.C) (_ : ∀ s ∈ Y.all.sec ↑(a - e), T * Γ.R.act e a s = 0), Mx.ker T

variable {e}

theorem mem_spanned {w} : w ∈ Γ.spanned e a ↔ ∀ T : Matrix (Fin (Γ.n a)) _ 𝕋.base.C, (∀ s ∈ Y.all.sec ↑(a - e), T * Γ.R.act e a s = 0) → T *ᵥ w = 0 := by
  simp only [spanned, Submodule.mem_iInf, Mx.mem_ker]

theorem act_mem {s} (m : s ∈ Y.all.sec ↑(a - e)) (w) : Γ.R.act e a s *ᵥ w ∈ Γ.spanned e a := Γ.mem_spanned.2 fun T z => by rw [mulVec_mulVec, z s m, zero_mulVec]

theorem saturated : Saturated (Γ.spanned e a) := Gauge.Closed.iInf fun _ => .iInf fun _ => (saturated_iff_fg.2 Submodule.fg_bot).comap _

theorem spanned_le {U} (c : Saturated U) (l : ∀ s ∈ Y.all.sec ↑(a - e), ∀ w, Γ.R.act e a s *ᵥ w ∈ U) : Γ.spanned e a ≤ U := fun w m => by
  obtain ⟨p, i, rfl⟩ := Mx.saturated_iff_img.1 c
  refine ⟨w, Eq.symm ?_⟩
  simpa [sub_mulVec, sub_eq_zero] using Γ.mem_spanned.1 m (1 - p) fun s m => Summit.Model.mulVec_ext fun v => by
    obtain ⟨u, k⟩ := l s m v
    rw [← mulVec_mulVec, ← k, Mx.lin_apply, mulVec_mulVec, one_sub_mul, i, sub_self, zero_mulVec, zero_mulVec]

theorem spanned_mem {s w} (m : s ∈ Y.all.sec ↑(b - a)) (i : w ∈ Γ.spanned e a) : Γ.R.act a b s *ᵥ w ∈ Γ.spanned e b := by
  by_cases g : Γ.G a; swap; simp [Γ.R.off s (g ·.1)]
  exact Γ.spanned_le (Γ.saturated.comap (Mx.lin (Γ.R.act a b s))) (fun t n v => by simpa [Γ.R.mul g n m] using Γ.act_mem (Y.all.mul_mem_sub n m) v) i

variable (e a) in
theorem exists_odd : ∃ Q : Matrix _ (Fin (Γ.n a)) _, (∀ i j, Lies (.range odd) (Q i j)) ∧ Mx.img Q = Γ.spanned e a ∧ ∀ w ∈ Γ.spanned e a, Q *ᵥ w = w := by
  have turn (γ : 𝔖) {w} (m : w ∈ Γ.spanned e a) : spare γ • w ∈ Γ.spanned e a := Γ.mem_spanned.2 fun T z => by
    let φ := MulSemiringAction.toRingHom 𝔖 𝕋.base.C (spare γ)
    obtain ⟨T, (rfl : T.map φ = _)⟩ := MulAction.surjective (spare γ) T
    refine (push_mulVec φ T w).symm.trans ((congrArg _ (Γ.mem_spanned.1 m T fun s m => ?_)).trans (map_zero _))
    exact (smul_eq_zero_iff_eq (spare γ)).1 ((Matrix.map_mul (f := φ)).trans ((congrArg _ (Γ.smul γ m).symm).trans (z _ (Y.hasSwaps.copy γ m))))
  obtain ⟨Q, o, k⟩ := Summit.Model.Shows.exists_odd (ι := (Γ.spanned e a).subtype) (Summit.Model.exists_shows (by simp)).choose_spec fun c w => by
    obtain ⟨W, img⟩ := Mx.exists_eq_img (saturated_iff_fg.1 (Γ.saturated (e := e) (a := a)))
    obtain ⟨⟨S, cS, l⟩, T, cT, t⟩ := And.intro (exists_lies c) (exists_lies fun i j => W i j)
    obtain ⟨γ, dis⟩ := Site.exists_disjoint (cT.preimage even.injective) cS
    obtain ⟨u, eq⟩ := img.le (turn γ⁻¹ w.2)
    have apart i j : Commute (ev c) (spare γ • W i j) := (Lies.apart (lies_move l) (((t.apply i).apply j).image (spare γ)) (Set.disjoint_left.2 (by
      rintro _ ⟨s, m, rfl⟩ ⟨x, n, e⟩
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := TestsBoundedBy.even_or_odd x
      exacts [Set.disjoint_left.1 dis m ⟨x, n, by simpa using e⟩, disjoint_halves.ne_of_mem ⟨s, rfl⟩ ⟨x, rfl⟩ (by simpa using e.symm)]))).commute
    refine ⟨⟨_, turn γ (img.ge ⟨((spare γ)⁻¹ • ev c) • u, rfl⟩)⟩, funext fun i => ?_⟩
    rw [map_inv, eq_inv_smul_iff] at eq
    simp [← eq, mulVec, dotProduct, smul_sum, mul_sum, (apart _ _).left_comm]
  exact ⟨Q, fun i j => (o.apply i).apply j, (Γ.saturated (by simpa using k.dense)).antisymm fun w m => ⟨w, k.fix ⟨w, m⟩⟩, fun w m => k.fix ⟨w, m⟩⟩

set_option maxHeartbeats 1000000 in
theorem exists_space (good : Γ.G e) (c : IsConvex e.1) {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel M' ι) (p : M' ⟶ M) :
    ∃ (A : Space H 𝕋) (Z : Rel (M.twist e) A.R), Generated A.R ∧ ∀ ⦃a⦄, ample H a → Rk (A.whole a) (Z.image ⊤ a) = 0 ∧ Rk (bwd (Z.row a) ⊥) ⊥ = 0 ∧
      (Products.GradedSubmodules.map p (Products.GradedSubmodules.gen (a := e) ⊤)).1 (a + e) ≤ bwd (Z.row a) ⊤ ∧ A.R.dim a ≤ Γ.R.dim (a + e) ∧
      ∀ ⦃v ω⦄, IsConvex v.1 → Hall Γ.R (a + e) v ω → A.R.Kernels a v ω ∧ ∀ ε > 0, Gen A.R a (a + v) (ω + ε) (Γ.R.dim (a + e + v)) := by
  choose Q o img fix using Γ.exists_odd (e := e)
  have up {a} (g : ample H a) : Γ.G (a + e) := add_comm e a ▸ Γ.G.add good (Weak.isConvex_of_ample g)
  have st {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : Q b * (Γ.R.act a b s * Q a) = Γ.R.act a b s * Q a := Summit.Model.mulVec_ext fun w => by
    simpa only [← mulVec_mulVec] using! fix b _ (Γ.spanned_mem m ((img a).le ⟨w, rfl⟩))
  have gen : Generated (part Γ.R up st) := by
    rintro a _ g x p low rfl chart _ ⟨w, rfl⟩
    by_cases q : ample H (a + g); swap; simp [Rows.off _ _ (q ·.2)]
    rw [Mx.lin_apply, part_act q q, ← mulVec_mulVec]
    refine Γ.spanned_le ((saturated_iff_fg.2 (Submodule.fg_iSup _ fun _ => Mx.fg_img _)).comap (Mx.lin (Γ.R.act _ _ 1))) (fun s m u => ?_) ((img _).le ⟨w, rfl⟩)
    obtain ⟨t, n, rfl⟩ := Summit.Near.exists_sum_chart chart low (s := s) (by convert m using 2; push_cast; module)
    replace n i : t i ∈ Y.all.sec ↑(a + e - e) := by simpa using n i
    have k i := mem_shift (mem_step (Y.mem_of_isChart chart i) a) e
    rw [Submodule.mem_comap, Mx.lin_apply, mulVec_mulVec, Γ.R.one_mul m, Γ.R.sum fun i => Y.all.mul_mem_sub (n i) (k i), sum_mulVec]
    exact Submodule.sum_mem_iSup fun i => ⟨Γ.R.act e _ (t i) *ᵥ u, by rw [Mx.lin_apply, part_act p q, ← mulVec_mulVec, fix _ _ (Γ.act_mem (n i) u), mulVec_mulVec, Γ.R.mul (up p) (n i) (k i)]⟩
  have hall {a} (g : ample H a) ω (p : ω > 0) : ∃ δ > (0 : ℝ), ∀ x ∈ Set.Icc (-δ) δ, ∀ θ ∈ Set.Ioc 0 δ, ample H (a + x • 𝐡) ∧ Hall Γ.R (a + x • 𝐡 + e) (θ • 𝐡) ω := by
    obtain ⟨δ, δ0, k⟩ := Γ.hall ((ample H).add g c) ω p
    obtain ⟨η, low, z, l⟩ := (((ample H).down g).and (Ioc_mem_nhdsGT δ0)).exists
    refine ⟨η, z, fun x m θ i => ⟨?_, add_right_comm a e _ ▸ k x ⟨by linarith [m.1], m.2.trans l⟩ θ ⟨i.1, i.2.trans l⟩⟩⟩
    convert (ample H).add (v := (x + η) • 𝐡) low (Divisors.smul_mem (by linarith [m.1]) H.2) using 1; rw [Summit.Model.Over.lower]; module
  have thick {a ε} (g : ample H a) (p : 0 < ε) := gen.thick g p fun ω p => (hall g ω p).imp fun _ => .imp_right fun k x m θ i =>
    kernels_part (k x m θ i).2.unit (k x m θ i).1 (Divisors.smul_mem i.1.le H.2)
  let A : Space H 𝕋 := {
    n := _, R := part Γ.R up st
    smul γ m := part_smul o (Γ.smul γ (mem_shift m e))
    const _ _ := part_const (Γ.const ..)
    upper g p := (thick g p).mono fun _ k => k _ (.head _)
    lower g p := (thick g p).mono fun _ k => by simpa only [sub_add_cancel] using k _ (.tail _ (.head _))
    gen {a ε} g p := by
      obtain ⟨δ, δ0, k⟩ := hall g _ (half_pos p)
      filter_upwards [Ioc_mem_nhdsGT δ0] with θ i
      specialize k (-θ) ⟨neg_le_neg i.2, by linarith [i.1]⟩ θ i
      rw [show a + -θ • 𝐡 = a - θ • 𝐡 by module] at k
      exact ⟨_, add_halves ε ▸ gen_part o k.2 k.1 (Divisors.smul_mem i.1.le H.2) (sub_add_cancel ..) (half_pos p)⟩ }
  let S a : Submodule 𝕋.base.Cᵐᵒᵖ (M'.obj (a + e)) := (A.whole a).comap (ι (a + e))
  have mem {a w} (g : ample H a) : w ∈ S a ↔ ι _ w ∈ Γ.spanned e (a + e) := by
    change _ ∈ Mx.img ((part Γ.R up st).act a a 1) ↔ _
    rw [part_act g g, Mx.img_mul, img]
    exact ⟨fun ⟨_, m, k⟩ => k ▸ Γ.spanned_mem (Γ.R.one _) m, fun m => ⟨_, m, (of.shows (up g)).fix w⟩⟩
  let Z : Rel (M.twist e) A.R := ⟨fun a => (S a).map (.prod (p.app _).hom (ι _)), by
      rintro a _ _ ⟨w, ⟨u, k⟩, ⟨⟩⟩; exact (congrArg _ k.symm).trans (((mulVec_mulVec ..).trans (congrArg (· *ᵥ u) (A.R.mul_one (A.R.one a)))).trans k),
    by
      rintro a b s _ _ g g' m ⟨w, i, ⟨⟩⟩
      have k := of.comm (up g) (up g') (mem_shift m e) w
      rw [add_sub_add_right_eq_sub] at k
      refine ⟨_, (mem g').2 (k ▸ Γ.spanned_mem (mem_shift m e) ((mem g).1 i)), Prod.ext (Products.Rough.hom_act p ..) (k.symm.trans ?_)⟩
      change _ = (part Γ.R up st).act a b s *ᵥ ι _ w
      rw [part_act g g', ← mulVec_mulVec, fix _ _ ((mem g).1 i)]⟩
  refine ⟨A, Z, gen, fun a g => ⟨?_, ?_, ?_, by rw [Rows.dim, part_act (R := Γ.R) g g]; exact Mx.rk_mul_le_left .., fun v ω c k => ⟨kernels_part (up := up) (st := st) k.unit g c, fun _ => gen_part (up := up) (st := st) o k g c rfl⟩⟩⟩
  · refine le_zero_iff.1 ((Rk.anti_right (Y' := A.whole a ⊓ (ι _).range) ?_).trans ((Rk.self_inf ..).trans_le ((Rk.mono_left ?_).trans_eq (of.shows (up g)).dense)))
    · rintro _ ⟨m, w, rfl⟩; exact mem_fwd.2 ⟨_, trivial, w, m, rfl⟩
    rw [Space.whole, part_act (R := Γ.R) g g]; exact Mx.img_mul_le _ _
  · refine le_zero_iff.1 ((Rk.mono_left (X' := (ι (a + e)).ker.map (p.app _).hom) fun w m => ?_).trans ((Rk.map_bot ..).trans_le ((Rk.anti_right bot_le).trans_eq (of.shows (up g)).ker)))
    obtain ⟨_, z, u, -, ⟨⟩⟩ := mem_relationPreimage_iff.1 m
    exact ⟨u, z, rfl⟩
  rintro _ ⟨w, m, rfl⟩
  refine mem_relationPreimage_iff.2 ⟨_, trivial, w, (iSup₂_le fun x m => ?_ : _ ≤ S a) m, rfl⟩
  rintro _ ⟨u, -, rfl⟩
  rw [mem g, ← Tests.Filtration.of_value m]
  exact of.comm good (up g) (Tests.Filtration.value_mem m) u ▸ Γ.act_mem (Tests.Filtration.value_mem m) _

end Bed

end FormsAsCovers.Summit.Robustness.Values
