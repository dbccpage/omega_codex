import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Ultrapower
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureModule
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.RanksVolumes

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests Tests.Sec
open scoped ENNReal

theorem exists_stage_fraction {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d} (X : Variety K E d) (N Q) (s g : X.Lim) :
    ∃ τ ∈ X.𝒜 N, ∃ b ∈ X.𝒜 Q, s * τ = g * b ∧ .ofReal (X.vol N * (1 - ‖τ‖)) ≤ Rk ((X.Γ N).map (X.act s)) ((X.Γ Q).map (X.act g)) := by
  obtain ⟨b, q, m, e, r, z⟩ := Sec.exists_greatest (X := X) (fun _ : Unit => ![s, -g]) ![N, Q] 0
  refine ⟨_, m 0, _, m 1, by simpa [add_neg_eq_zero] using e (), ?_⟩
  have k := Sheaf.Ring.Rk_ker_le X q N
  rw [r, sub_sub_cancel] at k
  grw [mul_one_sub, ENNReal.ofReal_sub _ (mul_nonneg (by simp) (norm_nonneg _)), tsub_le_iff_right, ← k, ← X.Rk_Γ, Rk.triangle _ (X.Γ N ⊓ (X.act q).ker), Rk.map_left,
    ← Rk.self_inf _ (.comap ..)]
  gcongr Rk _ ?_ + _
  exact fun ξ ⟨m, η, n, e⟩ => ⟨m, z ![ξ, η] (Fin.forall_fin_two.2 ⟨m, n⟩) fun _ => by simpa [add_neg_eq_zero] using e.symm⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D D' R U : P → ℝ} {ε : ℝ}

def Γ (D : P → ℝ) : Submodule (Tower.Coeff Y.K) Y.tower.AmbientModule₃ := Y.tower.Γ id D

def op : Y.Ring →+* Module.End (Tower.Coeff Y.K) Y.tower.AmbientModule₃ := Module.toModuleEnd (S := Y.tower.Ring) _ _

def defect (s : Y.Ring) (R D : P → ℝ) : ℝ≥0∞ := Rk ((Γ Y R).map (op Y s)) (Γ Y D)

variable {Y} {s t : Y.Ring}

theorem Γ_mono (l : D ≤ D') : Γ Y D ≤ Γ Y D' := fun _ => Or.imp_right fun ⟨U, Q, h, k, m⟩ => ⟨U, Q, h, k.trans l, m⟩

theorem map_Γ_le (m : s ∈ Y.all.sec D) (R) : (Γ Y R).map (op Y s) ≤ Γ Y (D + R) :=
  Submodule.map_le_iff_le_comap.2 fun _ => Tower.smul_mem_Γ (T := Y.tower) le_rfl m

variable (Y) in
theorem Rk_Γ (c : IsConvex D) : Rk (Γ Y D) ⊥ = .ofReal (X.vol D) := by
  obtain ⟨Q, q⟩ := X.exists_near c
  rw [Γ, Tower.Γ_eq (T := Y.tower) q]; exact Tower.Rk_limΓ (T := Y.tower) q

variable (X) in
theorem vol_nonneg (c : IsConvex D) : 0 ≤ X.vol D := ge_of_tendsto' (X.exists_near c).choose_spec.tendsto fun _ => ENNReal.toReal_nonneg

variable (X) in
theorem vol_mono (c : IsConvex D) (c' : IsConvex D') (l : D ≤ D') : X.vol D ≤ X.vol D' := by
  rw [← ENNReal.ofReal_le_ofReal_iff (vol_nonneg X c'), ← Rk_Γ X.self c, ← Rk_Γ X.self c']; exact Rk.mono_left (Γ_mono l)

variable (X) in
theorem vol_smul (c : IsConvex D) (p : 0 ≤ ε) : X.vol (ε • D) = ε ^ d * X.vol D := by
  obtain ⟨Q, q⟩ := X.exists_near c
  obtain ⟨t, -, l, lim⟩ := ε.exists_seq_rat_strictAnti_tendsto
  have z n : 0 ≤ t n := mod_cast p.trans (l n).le
  replace lim := lim.mono_left Nat.hyperfilter_le_atTop
  exact tendsto_nhds_unique (q.smul z lim).tendsto (((lim.pow d).mul q.tendsto).congr fun n => (Sheaf.Ring.vol_smul (X.chart n).variety (q.2 n) (z n)).symm)

theorem gap_le (c : IsConvex D) (c' : IsConvex D') (l : X.vol (D' ⊔ D) ≤ ε + X.vol D) : Rk (Γ Y D') (Γ Y D) ≤ .ofReal ε := by
  refine (Rk.mono_left (Γ_mono (le_sup_left (b := D)))).trans (ENNReal.le_of_add_le_add_right (a := Rk (Γ Y D) ⊥) (by simp [Rk_Γ Y c]) ?_)
  grw [Rk.add_of_le (Γ_mono le_sup_right) bot_le, Rk_Γ Y (Divisors.sup_mem c' c), Rk_Γ Y c, l, ENNReal.ofReal_add_le]

variable (Y) in
theorem eventually_gap (c : IsConvex D) (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ D', IsConvex D' → (∀ p, D' p ≤ D p + δ * X.weak p) → Rk (Γ Y D') (Γ Y D) ≤ .ofReal ε := by
  obtain ⟨η, q, h⟩ := X.vol_near c ε p
  filter_upwards [Ioo_mem_nhdsGT q] with δ ⟨z, o⟩ D' c' l
  exact gap_le c c' (sub_le_iff_le_add.1 (le_of_abs_le (h _ (Divisors.sup_mem c' c) fun p => by
    have := l p; have w := X.weak_pos p; have := mul_pos z w; have := mul_lt_mul_of_pos_right o w; dsimp; grind)))

variable (Y) in
theorem eventually_gap' (c : IsConvex D) (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ D', IsConvex D' → (∀ p, |D' p - D p| ≤ δ * X.weak p) → Rk (Γ Y D) (Γ Y D') ≤ .ofReal ε := by
  obtain ⟨η, q, h⟩ := X.vol_near c _ (half_pos p)
  filter_upwards [Ioo_mem_nhdsGT q] with δ ⟨z, o⟩ D' c' l
  replace l p := (l p).trans (mul_le_mul_of_nonneg_right o.le (X.weak_pos p).le)
  exact gap_le c' c (by linarith [neg_le_of_abs_le (h _ c' l), le_of_abs_le (h _ (Divisors.sup_mem c c') fun p => by have := l p; dsimp; grind)])

theorem defect_le (m : s ∈ Y.all.sec D) (R D') : defect Y s R D' ≤ Rk (Γ Y (D + R)) (Γ Y D') := Rk.mono_left (map_Γ_le m R)

theorem defect_sub (s t R D) : defect Y (s - t) R D ≤ defect Y s R D + defect Y t R D := le_trans (Rk.mono_left (by
  rintro _ ⟨v, m, rfl⟩; rw [map_sub]; exact Submodule.sub_mem_sup ⟨v, m, rfl⟩ ⟨v, m, rfl⟩)) (Rk.sup_le_add ..)

theorem defect_mul (s t R D D') : defect Y (s * t) R D' ≤ defect Y t R D + defect Y s D D' := by
  grw [defect, map_mul, Module.End.mul_eq_comp, Submodule.map_comp, Rk.triangle _ ((Γ Y D).map (op Y s)), Rk.map_le]; rfl

theorem defect_inv (c : IsConvex R) (σ : Y.Ringˣ) : defect Y ↑σ⁻¹ R R = defect Y σ R R := by
  have i := ((Module.End.isUnit_iff _).1 (σ.isUnit.map (op Y))).1
  have := Rk.swap (X := Γ Y R) (Y := (Γ Y R).map (op Y σ)) bot_le bot_le
  rw [Rk.map_bot, LinearMap.ker_eq_bot.2 i, Rk_Γ Y c, ENNReal.add_left_inj (by simp)] at this
  rwa [defect, ← Rk.map_eq i, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, σ.mul_inv, map_one, Module.End.one_eq_id, Submodule.map_id]

theorem tendsto_defect {N Q} (n : X.Near R N) (q : X.Near D Q) (s g : Y.Ring) :
    Tendsto (fun n => Rk (((Y.variety n).Γ (N n)).map ((Y.variety n).act (s n))) (((Y.variety n).Γ (Q n)).map ((Y.variety n).act (g n)))) late
      (𝓝 (Rk ((Γ Y R).map (op Y s)) ((Γ Y D).map (op Y g)))) := by
  have e {R N} (n : X.Near R N) (s : Y.Ring) : (Γ Y R).map (op Y s) = ModuleUltraproduct.lim fun n => ((Y.tower.X n).Γ (N n)).map ((Y.tower.X n).act (s n)) := by
    rw [Γ, Tower.Γ_eq (T := Y.tower) n]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, fun n => ⟨_, m n, rfl⟩, rfl⟩
    · rintro _ ⟨y, m, rfl⟩; choose x m e using m; exact ⟨_, ⟨x, m, rfl⟩, congrArg (ModuleUltraproduct.mk _) (funext e)⟩
  obtain ⟨k, l⟩ := exists_nat_gt (X.vol R)
  rw [e n, e q]
  exact (ModuleUltraproduct.tendsto_Rk (k := k) (fun n => ((Y.tower.X n).fg_Γ _).map _) (((Y.tower.tendsto n).eventually_le_const l).mono fun n l =>
    (Rk.map_bot ..).trans_le ((Sheaf.Ring.Rk_le_vol _ le_rfl _).trans (ENNReal.ofReal_le_natCast.2 l)))).2

theorem Rk_map_le (c : IsConvex D) (r : IsConvex R) (m : s ∈ Y.all.sec D) : Rk ((Γ Y R).map (op Y s)) ⊥ ≤ .ofReal (X.vol (D + R) * ‖Y.fn s‖) := by
  obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near c) (X.exists_near r)
  have := le_of_tendsto_of_tendsto' (tendsto_defect n n s 0) ((((Tower.mem_sec (T := Y.tower) q).1 m n).add
    (ENNReal.tendsto_ofReal ((Y.tower.tendsto (q.add n)).mul (UltraPower.tendsto_rank late s))))) fun i => by
      refine (Rk.anti_right bot_le).trans ((Rk.triangle _ (_ ⊓ (Y.variety i).Γ (Q i + N i)) _).trans (add_le_add (Rk.self_inf ..).le ?_))
      exact (Rk.mono_left (le_inf inf_le_right (inf_le_left.trans LinearMap.map_le_range))).trans (Sheaf.Ring.Rk_range_le (Y.variety i) ..)
  rwa [map_zero, Submodule.map_zero, zero_add] at this

theorem exists_terms {N Q} (q : X.Near D Q) (n : X.Near R N) (big : 0 < X.vol R) (p : 0 ≤ ε) {g : Y.Ring}
    (l : Rk ((Γ Y R).map (op Y s)) ((Γ Y D).map (op Y g)) ≤ .ofReal (X.vol R * ε)) :
    ∃ τ b : Y.Ring, (∀ i, τ i ∈ (Y.variety i).𝒜 (N i)) ∧ (∀ i, b i ∈ (Y.variety i).𝒜 (Q i)) ∧ 1 - ε ≤ ‖Y.fn τ‖ ∧ s * τ = g * b := by
  choose τ mτ b mb e k using fun i => exists_stage_fraction (Y.variety i) (N i) (Q i) (s i) (g i)
  refine ⟨τ, b, mτ, mb, ?_, funext e⟩
  have := (le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal ((Y.tower.tendsto n).mul ((UltraPower.tendsto_rank (F := UltraPower Y.F late) late τ).const_sub 1))) (tendsto_defect n q s g) k).trans l
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  exact sub_le_comm.1 (le_of_mul_le_mul_left this big)

theorem exists_fraction (c : IsConvex D) (r : IsConvex R) (big : 0 < X.vol R) (p : 0 ≤ ε) {g : Y.Ring}
    (l : Rk ((Γ Y R).map (op Y s)) ((Γ Y D).map (op Y g)) ≤ .ofReal (X.vol R * ε)) : ∃ τ ∈ Y.all.sec R, ∃ b ∈ Y.all.sec D, 1 - ε ≤ ‖Y.fn τ‖ ∧ s * τ = g * b := by
  obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near c) (X.exists_near r)
  obtain ⟨τ, b, mτ, mb, h⟩ := exists_terms q n big p l
  exact ⟨τ, (Tower.mem_sec (T := Y.tower) n).2 (.of_mem mτ), b, (Tower.mem_sec (T := Y.tower) q).2 (.of_mem mb), h⟩

variable (Y) in
theorem const_mem (c) : Y.const c ∈ Y.all.sec 0 := (Tower.mem_sec Y.tower.zero).2 (.of_mem fun n => (Y.variety n).const_mem (c n))

theorem exists_unit (s : Y.Ring) : ∃ c, ‖UltraPower.mk late c‖ ≤ 1 - ‖Y.fn s‖ ∧ IsUnit (s + Y.const c) := by
  choose c l u using fun n => exists_isUnit_add (UltraPower Y.K late) (s n)
  exact ⟨c, le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).const_sub 1) l, Pi.isUnit_iff.2 u⟩

variable (Y) in
theorem exists_scalar (c : IsConvex D) : ∃ z ∈ Y.all.sec D, IsUnit z ∧ ∀ s, Commute z s := by
  obtain ⟨Q, q⟩ := X.exists_near c
  have this (n) : ∃ φ, ∀ G : Val _, G φ ≤ Q n G := let ⟨s, ⟨φ, m⟩, e⟩ := q.2 n; ⟨φ, fun G => e ▸ Finset.le_sup' G m⟩
  choose φ l using this
  exact ⟨fun n => (Y.variety n).unit (φ n), (Tower.mem_sec (T := Y.tower) q).2 (.of_mem fun n => (Y.variety n).unit_mem (l n)),
    Pi.isUnit_iff.2 fun _ => AddChar.val_isUnit .., fun s => funext fun n => (Y.variety n).commute_unit ..⟩

end FormsAsCovers.Summit.Free
