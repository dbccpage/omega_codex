import Gln.GaussianModel.Varieties.Rounding.CoreSections
import Gln.GaussianModel.Varieties.Rounding.KernelComplex

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter GaussianVarieties.Round.Graded MeasureTheory
open scoped ModuleCat.Algebra
variable {r w l : ℕ} {B : Graded r} {π : CatCenter B.Space} {v : Values} {L : B.Kernel w} {C : ℝ} {φ : Weight (B.Window w)}

def cuts : Filter ℝ := ae (volume.restrict (.Ioo (-0.4) (-0.3)))
instance : cuts.NeBot := ae_restrict_neBot.2 (by norm_num)

structure Tame (π : CatCenter B.Space) (A : ℝ) (φ : Weight (B.Window w)) : Prop where
  adds : Adds φ
  nonneg : 0 ≤ A
  le : ∀ ρ ∈ regulars w π, |φ ρ| ≤ A * B.size w ρ

structure Cores (L : B.Kernel w) (κ : Fin (r + 1) → ℝ) (C : ℝ) (π : CatCenter B.Space) (k : ℕ) (v : Values) where
  core : (B.Window w ⥤ v.C) → ℝ → Ranks (B.Window w)
  potential : (B.Window w ⥤ v.C) → ℝ → ℝ
  near (M : B.Window w ⥤ v.C) [M.Additive] : Kills (π ^ k) (ranks M) → ∀ᶠ θ in cuts, core M θ ∈ regulars w (π ^ k) ∧ B.size w (core M θ) ≤ C * len M ∧
    |potential M θ| ≤ C * B.defect w (ranks M) ∧ (∀ {A φ}, Tame π A φ → |φ (core M θ)| ≤ A * B.size w (core M θ)) ∧
      ∀ χ, ∀ K ≥ 0, ∀ ε ≥ 0, Near (π ^ k) K ε χ → |χ (core M θ) - χ (L.smooth κ (ranks M))| ≤ C * (K * B.defect w (ranks M) + ε * len M)
  add {S : ShortComplex (B.Window w ⥤ v.C)} : S.ShortExact → Graded.Short (π ^ k) S.f S.g → ∀ᶠ θ in cuts, ∀ {A φ}, Tame π A φ →
    |φ (core S.X₂ θ) - φ (core S.X₁ θ) - φ (core S.X₃ θ)| ≤ A * (C * B.defect w (ranks S.X₃) + potential S.X₂ θ - potential S.X₁ θ)

theorem exists_cokernel {P Q : Type} [SmallCategory P] [Preadditive P] [Linear ℚ P] [SmallCategory Q] [Preadditive Q] {F G : P ⥤ Q} [G.Additive] (u : F ⟶ G)
    (M : Q ⥤ v.C) [M.Additive] : coranks u (ranks M) ∈ realised P ∧ ∀ X, coranks u (ranks M) (.of (𝟙 X)) = len (M.obj (G.obj X)) - rank (M.map (u.app X)) := by
  have e (X) := (len_congr (PreservesCokernel.iso ((evaluation _ _).obj X) (Functor.whiskerRight u M))).trans (len_cokernel _)
  have := additive_of_epi (cokernel.π (Functor.whiskerRight u M))
  rw [coranks_eq u M (cokernel.π (Functor.whiskerRight u M)) (NatTrans.congr_app (cokernel.condition (Functor.whiskerRight u M))) fun X => add_eq_of_eq_sub' (e X)]
  exact ⟨mem_realised _, by simpa using e⟩

instance (n) : (B.twist w n).Additive where

variable [NeZero r] {s : Scale r}

namespace Graded.Kernel.Bounded
variable (h : L.Bounded (2 * r + 4) (reach s w) C)
include h

theorem small {M : B.Window w ⥤ v.C} [M.Additive] (k : IsRegular π (L.complex (2 * r + 4) M)) :
    Small s w k.obj (|C| * B.defect w (ranks M)) (|C| * ((terms r w + 1) * len M)) := by
  have := defect_nonneg M; have := terms_pos (r := r) (w := w); have := len_nonneg M
  refine ⟨by positivity, by grw [defect_le]; gcongr; simp, fun V n j l => ?_, fun n l j a b => ?_, fun n l => ?_⟩ <;> rw [k.hl]
  · exact elength_zero ((ObjectProperty.ι _).map_isZero (HomologicalComplex.ExactAt.of_isZero (k.zero.choose_spec j (.inl l) _)).isZero_homology)
  · exact (h.len_neg l a b).trans (by grw [← le_abs_self])
  · exact (h.len_zero l).trans (mul_le_mul (le_abs_self C) (le_mul_of_one_le_left ‹_› (by linarith)) ‹_› (abs_nonneg C))

theorem adds (a : Adds φ) (κ) : Adds (φ ∘L L.smooth κ) := fun v v' M N _ _ x y e l => by
  simp only [ContinuousLinearMap.comp_apply, smooth, _root_.sum_apply, map_sum, _root_.smul_apply, map_smul]
  refine sum_congr rfl fun n _ => congrArg _ ?_
  have reg {v : Values} (M : B.Window w ⥤ v.C) [M.Additive] (z : B.defect w (ranks M) = 0) : B.defect w (coranks ((B.twist w n).whiskerLeft (L.d 0)) (ranks M)) = 0 := by
    have k := h.isRegular L.scalar_zero (kills_zero M); have m := h.small k
    rw [← L.ranks_complex (l := 2 * r + 4), ← k.ranks]
    refine ((k.whole.defect_le (exact_Γ _ 0) m.nonneg fun a j k l => ?_).trans (by simp [z])).antisymm (defect_nonneg _)
    rw [len_Γ, cohomologyLength_shift₃]; erw [cohomologyLength_twist₂]; rw [← Nat.cast_add, zero_add]; rw [abs_le] at l
    obtain k | k := k.lt_or_gt; exacts [m.small _ (by unfold reach; omega) j (by omega) k, m.zero _ _ j k ▸ m.nonneg]
  have same (P) : rank (M.map ((L.d 0).app ((B.twist w n).obj P))) = rank (N.map ((L.d 0).app ((B.twist w n).obj P))) := by
    have z {D : Type _} [Category D] [Abelian D] (M : B.Window w ⥤ D) [M.Additive] (P) := ((ShortComplex.mk _ _ (L.d_d 0)).map ((evaluation _ _).obj P ⋙ M)).zero
    obtain ⟨D, K, _, k⟩ := mem_realised M
    replace k {P Q} (f : P ⟶ Q) : rank (K.map f) = rank (M.map f) := by simpa using congrFun k (.of f)
    have k' (P) : len (K.obj P) = len (M.obj P) := by simpa using k (𝟙 P)
    let S := (ShortComplex.mk _ _ (L.d_d 0)).map ((Functor.whiskeringLeft _ _ _).obj (B.twist w n) ⋙ (Functor.whiskeringRight _ _ _).obj K)
    have s := len_of_exact ((exact_of_len S (inferInstanceAs ((B.twist w n ⋙ L.X 1) ⋙ K).Additive) (by
      rw [len_def, rank_def, rank_def, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have := h.exact v M (n + a) (by unfold reach; omega) 0 (by omega)
      rw [x, mul_zero, add_zero (M := ℝ), ← k, ← k, ← k', Nat.cast_add] at this; exact this.trans_eq (add_comm ..))).map ((evaluation _ _).obj P))
    replace s := ((k' _).trans (e _)).symm.trans (s.trans congr($(k _) + $(k _)))
    have le (p) := l (.of ((L.d p).app ((B.twist w n).obj P)))
    simp only [ranks_of] at le
    exact (le 0).antisymm (le_of_add_le_add_left (((rank_add_rank_le (z N _)).trans s.le).trans (add_le_add (le 1) le_rfl)))
  obtain ⟨⟨p, q⟩, p', q'⟩ := And.intro (exists_cokernel ((B.twist w n).whiskerLeft (L.d 0)) M) (exists_cokernel ((B.twist w n).whiskerLeft (L.d 0)) N)
  refine a.eq p p' (reg M x) (reg N y) (fun P => by rw [q, q', e]; exact congrArg _ (same P)) fun m => ?_
  simp only [coranks, ContinuousLinearMap.pi_apply, _root_.sub_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, ranks_of]
  exact sub_le_sub (l _) (sum_le_sum fun _ _ => (same _).ge)

end Graded.Kernel.Bounded

theorem exists_cores (r w : ℕ) [NeZero r] : ∃ s : Scale r, ∀ C₀, ∃ C ≥ 1, ∀ {B : Graded r} {L : B.Kernel w}, L.Bounded (2 * r + 4) (reach s w) C₀ →
    ∀ {π}, L.Scalar π → ∀ k v, Nonempty (Cores L (kappa s) C π k v) := by
  obtain ⟨s, b, -, angles⟩ := exists_angles r (w + r + 2)
  obtain ⟨⟨C₁, _, near⟩, ⟨C₂, _, err⟩, C₃, _, size⟩ := And.intro (exists_near_core b w) (And.intro (exists_error b w) (exists_size s w))
  have t0 := (terms_pos (r := r) (w := w)).le
  refine ⟨s, fun C₀ => ?_⟩
  obtain ⟨C, l₀, l₁, l₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (C₁ * |C₀| * (terms r w + 1))).and (eventually_ge_atTop (15 * (C₃ * C₂ * |C₀|))))).exists
  refine ⟨C, l₀, fun {B L} h π sc k v => ?_⟩
  obtain ⟨σ⟩ : Nonempty (Angles (w + r + 2) v.R s) := let ⟨σ, st, t, c⟩ := angles v.R; ⟨σ, st, fun a => (t a a.2.le).mono (by linarith [s.le]), c⟩
  have ex (M : B.Window w ⥤ v.C) (θ) : ∃ ρ p, ∀ [M.Additive] (g : IsRegular (π ^ k) (L.complex (2 * r + 4) M)), p = 3 * C₃ * potential σ.toStability θ (g.obj B.unit) ∧
      (σ.meas (g.obj B.unit) {θ} = 0 → ∃ F, Commutes g.whole F (fun V => σ.hiπ θ (g.obj V)) ∧ ρ = F.ranks (w := w) s 0) := by
    by_cases g : ∃ _ : M.Additive, IsRegular (π ^ k) (L.complex (2 * r + 4) M); swap; · exact ⟨0, 0, fun a => (g ⟨_, a⟩).elim⟩
    obtain ⟨_, g⟩ := g
    by_cases a : σ.meas (g.obj B.unit) {θ} = 0; swap; · exact ⟨0, 3 * C₃ * potential σ.toStability θ (g.obj B.unit), fun _ => ⟨rfl, a.elim⟩⟩
    obtain ⟨F, c⟩ := σ.exists_core g.whole a
    exact ⟨F.ranks s 0, 3 * C₃ * potential σ.toStability θ (g.obj B.unit), fun _ => ⟨rfl, fun _ => ⟨F, c, rfl⟩⟩⟩
  choose core pot ex using ex
  have good (X) : ∀ᶠ θ in cuts, θ ∈ Set.Ioo (-0.4) (-0.3) ∧ σ.meas X {θ} = 0 := (ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae (σ.ae_no_atom X))
  refine ⟨core, pot, fun M _ z => ?_, fun {S} e m => ?_⟩
  · have g := h.isRegular (sc.pow k) z; have m := h.small g; have d := defect_nonneg M; have := len_nonneg M
    filter_upwards [good (g.obj B.unit)] with θ ⟨i, a⟩
    obtain ⟨F, c, e⟩ := (ex M θ g).2 a
    have ins := σ.inside (α := 0) (fun V => (m.below b σ.standard V).between_hi θ) (by linarith [i.1])
    obtain ⟨p, q⟩ := near σ m θ i _ F c
    rw [e, (ex M θ g).1]
    refine ⟨ins.regular F, by grw [p, ← l₁]; linarith only, ?_, fun t => ins.bound t.adds sc.mem t.le F, fun χ K K0 ε ε0 n => ?_⟩
    · grw [abs_mul, abs_of_nonneg (by positivity), potential_le, err σ.standard m θ i, ← l₂]; linarith only [show 0 ≤ C₃ * C₂ * |C₀| * B.defect w (ranks M) by positivity]
    · have := q χ K K0 ε ε0 n
      simp only [g.ranks, L.ranks_complex] at this
      simp only [Kernel.smooth, _root_.sum_apply, _root_.smul_apply]
      grw [this, ← l₁]; linarith only [show 0 ≤ C₁ * |C₀| * terms r w * K * B.defect w (ranks M) by positivity]
  · obtain ⟨x, y, z, -⟩ := m
    replace x := h.isRegular (sc.pow k) x; replace y := h.isRegular (sc.pow k) y; replace z := h.isRegular (sc.pow k) z
    filter_upwards [good (x.obj B.unit), good (y.obj B.unit), good (z.obj B.unit)] with θ i₁ i₂ i₃ A φ t
    obtain ⟨⟨E, c₁, e₁⟩, ⟨F, c₂, e₂⟩, G, c₃, e₃⟩ := And.intro ((ex _ θ x).2 i₁.2) (And.intro ((ex _ θ y).2 i₂.2) ((ex _ θ z).2 i₃.2))
    have := t.nonneg; have := defect_nonneg S.X₃
    rw [e₁, e₂, e₃, (ex _ θ x).1, (ex _ θ y).1]
    grw [σ.step (A := A * C₃) t.adds (by positivity) (fun i E => by grw [i.bound t.adds sc.mem t.le E, size σ, mul_assoc]) i₁.1
      (Kernel.isTri x y z fun P => e.map_of_exact ((evaluation _ _).obj P)) ((h.small x).below b σ.standard) ((h.small z).below b σ.standard)
      (σ.commutes_hi (x.commutes y _) c₁ c₂) (σ.commutes_hi (y.commutes z _) c₂ c₃), err σ.standard (h.small z) θ i₁.1, ← l₂]
    exact le_of_eq (by ring)

end GaussianVarieties.Round
