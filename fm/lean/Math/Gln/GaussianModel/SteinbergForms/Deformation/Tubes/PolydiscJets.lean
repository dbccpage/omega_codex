import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.LogarithmicCoordinates

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Pair MvPowerSeries Submodule
open SteinbergRankThree (ordLen)
open Maass (Scale)
open Fintype (card)
open scoped Pointwise

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {χ : Germ ι ι Cl} {J : ℕ} {τ : Tub 𝕜 ι} {w : ι → ℝ} {σ : Scale}
  {κ θ t u : ℝ}

theorem ordLen_cube (𝕜 : Coef) (n : Type) [Fintype n] (D : ℕ) : ordLen (𝕜.cube n 1) (𝕜.cube n (ℓ ^ D)) = card n * D := by
  classical
  have : (1 : ℝ) < ℓ := one_lt_ell
  have m := mem_int'.1 (pow_mem (natCast_mem 𝕜.int ℓ) D)
  rw [← columns_one, ← columns_smul_one m.1, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_one,
    SteinbergRankThree.ordLen_diagonal (fun _ => one_mem _) (fun _ => m.1) (fun _ => pow_ne_zero _ ell_ne) fun _ => m.2.trans norm_one.ge]
  simp [Real.logb_pow, this]

theorem tendsto_rows [Nonempty ι] (σ : Scale) (hw : ∀ i, 0 < w i) (ν : α → ℝ) :
    Tendsto (fun i : σ => (card (Σ a, low w (ν a * σ.N i)) / σ.N i ^ card ι : ℝ)) σ.𝒰 (𝓝 (vol w * ∑ a, (ν a)⁺ ^ card ι)) := by
  simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine tendsto_finsetSum _ fun a _ => ?_
  obtain p | p := lt_or_ge 0 (ν a)
  · rw [posPart_eq_self.2 p.le]; exact tendsto_card_low' hw (tendsto_N σ) (tendsto_order ..) p
  have (i : σ) : low w (ν a * σ.N i) = ∅ := Finset.eq_empty_of_forall_notMem fun d m =>
    ((mem_low hw).1 m).not_ge ((mul_nonpos_of_nonpos_of_nonneg p (Nat.cast_nonneg _)).trans (weight_nonneg hw d))
  simp [this, posPart_eq_zero.2 p]

namespace Straight

variable (h : Straight τ χ J) (m : ∀ i, τ.T i ∈ τ.E)

include h m

theorem coeff_mem (hw : ∀ i, 0 < w i) (p : 0 ≤ κ) (l : ∀ i, w i ≤ κ * J) {f D} (n : f ∈ τ.cut w D t) {d : ι →₀ ℕ} (k : d.weight w < t - κ * D) :
    coeff d (χ.pull f) ∈ 𝕜 ∧ ‖coeff d (χ.pull f)‖ ≤ ‖(ℓ : Cl) ^ D‖ := by
  have a : χ.pull f ∈ cut ⟨integralSeries₃ ι 𝕜, χ.pull ∘ τ.T⟩ w D t := cut_le (N := (cut ⟨integralSeries₃ ι 𝕜, χ.pull ∘ τ.T⟩ w D t).comap (χ.pull.restrictScalars _).toLinearMap)
    (fun g m => by simpa [int_smul] using smul_mem_cut (τ := ⟨integralSeries₃ ι 𝕜, χ.pull ∘ τ.T⟩) (w := w) (D := D) (t := t) (h.mem g m))
    (fun a l g m => by simpa [mon] using mon_mem_cut (τ := ⟨integralSeries₃ ι 𝕜, χ.pull ∘ τ.T⟩) (D := D) l (h.mem g m)) n
  replace a := cut_le_cut (τ := ⟨integralSeries₃ ι 𝕜, X⟩) (τ' := ⟨integralSeries₃ ι 𝕜, χ.pull ∘ τ.T⟩) p rfl X_mem_integralSeries (fun i => h.mem _ (m i))
    (fun i => ⟨J, l i, mem_sup.2 ⟨X i, subset_span ⟨i, rfl, rfl⟩, _, h.near i, add_sub_cancel ..⟩⟩) a
  refine cut_le (N := (𝕜.cube Unit (ℓ ^ D)).comap (.pi fun _ => (coeff d).restrictScalars _))
    (fun g m => (cube_eq_smul ..).ge ⟨fun _ => coeff d g, fun _ => by simpa using mem_int'.1 (m d), rfl⟩) (fun a l g _ _ => ?_) a ()
  have : ¬a ≤ d := fun n => by obtain ⟨e, rfl⟩ := exists_add_of_le n; rw [map_add] at k; linarith [weight_nonneg hw e]
  simp [mon_X, coeff_monomial_mul, this]

theorem mon_near (p : 0 < J) (a) : ∃ g ∈ integralSeries₃ ι 𝕜, χ.pull (mon τ.T a) + (ℓ : 𝕜.int) ^ 1 • g = mon X a := by
  induction a using induction_single with
  | zero => exact ⟨0, by simp⟩
  | succ i a k =>
    obtain ⟨g, n, e⟩ := k
    obtain ⟨f, q, E⟩ := (mem_smul_pointwise_iff_exists ..).1 (h.near i)
    obtain ⟨J, rfl⟩ := Nat.exists_add_one_eq.2 p
    refine ⟨X i * g - (ℓ : MvPowerSeries ι Cl) ^ J * f * χ.pull (mon τ.T a), sub_mem (mul_mem (X_mem_integralSeries i) n) (mul_mem (mul_mem (pow_mem (natCast_mem ..) _) q) (h.mem _ (mon_mem m a))), ?_⟩
    simp only [mon_add, mon_single, map_mul, map_pow, ell_smul] at *; linear_combination X i * e - χ.pull (mon τ.T a) * E

end Straight

variable (𝕜 χ) in
def jets {R : Type} (e : R → α × (ι →₀ ℕ)) : (α → MvPowerSeries ι Cl) →ₗ[𝕜.int] R → Cl :=
  .restrictScalars (S := Cl) _ (.pi fun j => coeff (e j).2 ∘ₗ χ.pull.toLinearMap ∘ₗ .proj (e j).1)

variable (𝕜 χ w) in
abbrev plain (t : α → ℝ) (Θ : Set (α → MvPowerSeries ι Cl)) (D : ℕ) : Configuration₂ 𝕜 (Option α) :=
  ⟨(Σ a, low w (t a)) → Cl, 𝕜.cube _ 1, 𝕜.cube _ (ℓ ^ D), fun b => (span 𝕜.int (part b '' Θ)).map (jets 𝕜 χ fun r => (r.1, r.2.1)), 1⟩

theorem cube_le (𝕜 : Coef) (n : Type) [Fintype n] (D : ℕ) : 𝕜.cube n (ℓ ^ D) ≤ 𝕜.cube n 1 := (cube_eq_smul ..).trans_le (smul_le_self_of_tower ..)

theorem Straight.onto (s : Straight τ χ J) (h : ∀ i, τ.T i ∈ τ.E) (j : 0 < J) (t : α → ℝ) : 𝕜.cube (Σ a, low w (t a)) 1 ≤
    (Submodule.pi .univ fun _ => τ.E.toSubmodule).map (jets 𝕜 χ fun r => (r.1, r.2.1)) ⊔ (ℓ : 𝕜.int) • 𝕜.cube _ 1 := by
  refine columns_one.ge.trans (columns_le.2 fun r => ?_)
  obtain ⟨g, m, E⟩ := s.mon_near h j r.2
  refine mem_sup.2 ⟨_, mem_map_of_mem (r := Pi.single r.1 (mon τ.T r.2)) (le_comap_single_pi (fun _ => τ.E.toSubmodule) (mon_mem h _)), _,
    smul_mem_pointwise_smul (fun y => if y.1 = r.1 then coeff y.2.1 g else 0) _ _ fun y => by dsimp only; split; exacts [by simpa using mem_int'.1 (m _), by simp], funext fun y => ?_⟩
  obtain ⟨a, d⟩ := r; obtain ⟨b, d'⟩ := y
  obtain rfl | n := eq_or_ne b a
  · simpa [jets, Matrix.one_apply, mon_X, coeff_monomial] using congrArg (coeff d'.1) E
  · simp [jets, n]

theorem Straight.near_plain (s : Straight τ χ J) (h : τ.IsTube) (j : 0 < J) (hw : ∀ i, 0 < w i) (k : 0 ≤ κ) (l : ∀ i, w i ≤ κ * J) {Θ} (m : HasIntegralCoeffs 𝕜 Θ) {ν t : α → ℝ} {D : ℕ} {i : σ}
    (b : ∀ a, t a ≤ ν a * σ.N i - κ * D) :
    (sys w ν (fun _ => τ) Θ u D i).Near (plain 𝕜 χ w t (Θ i) D) (∑ a, τ.len w D (ν a * σ.N i) - card (Σ a, low w (t a)) * D) := by
  rw [← ordLen_cube 𝕜]
  refine Configuration₂.Hom.near_sub (c' := plain 𝕜 χ w t (Θ i) D) (f := jets 𝕜 χ fun r => (r.1, r.2.1)) ⟨(valid_sys (fun _ => h) m).2, cube_le _ _ _, ?_, ?_, fun _ => rfl⟩ ?_
    (thin_sys hw (fun _ => h) D i)
  · exact Submodule.map_le_iff_le_comap.2 fun y m r => (mem_int'.1 (s.mem _ (m r.1 trivial) r.2)).imp_right (·.trans norm_one.ge)
  · exact Submodule.map_le_iff_le_comap.2 fun y m r => s.coeff_mem h.mem hw k l (m r.1 trivial) (((mem_low hw).1 r.2.2).trans_le (b _))
  · dsimp only; rw [cube_eq_smul]; exact le_sup_pow_smul (s.onto h.mem j t) D

theorem near_restrict (hw : ∀ i, 0 < w i) {p : Fibre σ (Option α)} [IsEmpty p.Rel] {u D i} {Θ : Set (α → MvPowerSeries ι Cl)} {s t : α → ℝ} (v : (p.conf 𝕜 u D i).Valid)
    (e : p.Row i ≃ Σ a, {d : ι →₀ ℕ // d.weight w < s a}) (l : ∀ a, t a ≤ s a)
    (gen : ∀ b, 𝕜.columns (p.gen b i) = span 𝕜.int ((fun f j => if ∀ a ∈ b, a = (e j).1 then coeff (e j).2.1 (χ.pull (f (e j).1)) else 0) '' Θ)) :
    (p.conf 𝕜 u D i).Near (plain 𝕜 χ w t Θ D) (card (Σ a, low w (s a)) * D - card (Σ a, low w (t a)) * D) := by
  rw [← ordLen_cube 𝕜 (Σ a, low w (t a)), ← Fintype.card_congr (e.trans (.sigmaCongrRight fun a => .subtypeEquivRight fun _ => (mem_low hw).symm))]
  let g (r : Σ a, low w (t a)) := e.symm ⟨r.1, r.2, ((mem_low hw).1 r.2.2).trans_le (l _)⟩
  have inj : Function.Injective g := e.symm.injective.comp fun _ _ h => Sigma.subtype_ext congr($h.1) congr($h.2.1)
  refine Configuration₂.Hom.near_sub (c' := plain 𝕜 χ w t Θ D) (f := .funLeft _ _ g) ⟨v.2, cube_le _ _ _, Submodule.map_le_iff_le_comap.2 fun _ m r => m (g r), ?_, fun b => congrArg (· ⊔ _) ?_⟩
    (fun y m => mem_sup_left ⟨Function.extend g y 0, fun r => ?_, funext (inj.extend_apply _ _)⟩) ((thin_cube 𝕜 (p.Row i) D).mono le_rfl le_sup_left)
  · dsimp only; rw [iSup_of_empty, sup_bot_eq]; exact Submodule.map_le_iff_le_comap.2 fun _ m r => m (g r)
  · simp only [gen, map_span, Set.image_image]; congr! 2 with y; ext r
    rw [LinearMap.funLeft_apply, e.apply_symm_apply]; change _ = coeff r.2.1 (χ.pull (part b y r.1)); rw [part_apply]; split_ifs <;> simp
  · classical rw [Function.extend_def]; split; exacts [m _, by simp]

theorem Orders.close_plain [Nonempty ι] (o : Orders ι α) {x : Series ι α} {p : Fibre σ (Option α)} (P : x.IsPlain p χ o.w o.ν t u) (pos : 0 < u) (z : 0 ≤ θ) (k : 0 ≤ κ)
    (j : 0 < J) (l : ∀ i, o.w i ≤ κ * J) : ∀ᶠ 𝕜 in atTop, ∀ τ : Tub 𝕜 ι, τ.IsTube → Straight τ χ J → τ.degree ≤ 1 →
      Close (p.conf 𝕜 fun i => u * σ.N i ^ card ι) (sys o.w o.ν (fun _ => τ) (fun i => x.set 0 (t * σ.N i)) u) θ (2 * (κ * θ ^ 2) * (1 / u * o.C)) := by
  have := P.free
  filter_upwards [P.gen, eventually_ge_atTop x.field, eventually_all.2 fun b => (p.int_gen b).eventually] with 𝕜 gen le int τ h s d
  have v' (D i) : (sys o.w o.ν (fun _ => τ) (fun i : σ => x.set 0 (t * σ.N i)) u D i).Valid := valid_sys (fun _ => h) (HasIntegralCoeffs.mono (fun _ => x.mem _ _) le)
  have v : ∀ᶠ i in σ.𝒰, (p.conf 𝕜 (fun i => u * σ.N i ^ card ι) (depth θ i) i).Valid :=
    (eventually_all.2 int).mono fun i h => ⟨Fibre.bot_le_top isEmptyElim, fun b => columns_le_one.2 (h b)⟩
  have R (ν) := (tendsto_depth z).mul (tendsto_rows (α := α) σ o.w_pos ν)
  have T := ((R o.ν).sub (R (o.ν · - κ * θ))).add ((tendsto_sys o.ν o.w_pos (fun _ => h) (fun _ => rfl) (tendsto_depth z)).sub (R (o.ν · - κ * θ)))
  simp only [div_mul_div_comm, ← sub_div, ← add_div, mul_comm (depth θ _ : ℝ)] at T
  refine close_of_tendsto pos (v.mono fun i v => ⟨v, v' _ i⟩) T ?_ ((gen.and v).mono fun i ⟨⟨e, gen⟩, v⟩ => ?_)
  · have := o.mass_pos
    grw [← mass, d]; refine le_trans (by linarith) ((mul_le_mul_of_nonneg_left (o.mass_sub_le (mul_nonneg k z)) (mul_nonneg zero_le_two z)).trans_eq (by field_simp))
  have A := near_restrict (χ := χ) (Θ := x.set 0 (t * σ.N i)) o.w_pos v (s := fun a => o.ν a * σ.N i) e (t := fun a => (o.ν a - κ * θ) * σ.N i)
    (fun a => by gcongr; exact sub_le_self _ (mul_nonneg k z)) (by convert gen)
  have B := s.near_plain (u := u) (ν := o.ν) (D := depth θ i) (i := i) (t := fun a => (o.ν a - κ * θ) * σ.N i) h j o.w_pos k l (Θ := fun i : σ => x.set 0 (t * σ.N i))
    (HasIntegralCoeffs.mono (fun _ => x.mem _ _) le) fun a => by grw [depth, Nat.floor_le (by positivity)]; linarith
  exact A.trans B.symm

end SteinbergForms.Deform.Tube
