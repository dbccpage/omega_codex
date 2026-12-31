import Gln.GaussianModel.Varieties.Rounding.HeartRanks
import Gln.GaussianModel.Varieties.Rounding.NearlyAdditiveWeight

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Lines.Box Finset Pretriangulated FormsAsCovers.Hall.Angles GaussianVarieties.Round.Graded

theorem exists_fibres {P D : Type*} [Category P] [Preadditive P] [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (X : P ⥤ D) [X.Additive] {A V : P → D} (t : ∀ p, IsExt (A p) (X.obj p) (V p)) (perp : ∀ p q, Perp (A p) (V q) ∧ Perp ((A p)⟦(1 : ℤ)⟧) (V q)) :
    ∃ (Z Y : P ⥤ D) (f : Z ⋙ shiftFunctor D (-1 : ℤ) ⟶ Y) (g : Y ⟶ X) (h : X ⟶ Z), Z.Additive ∧ Y.Additive ∧ Y.obj = A ∧ Z.obj = V ∧
      (∀ p, IsTri (f.app p) (g.app p)) ∧ (∀ p, IsTri (g.app p) (h.app p)) ∧ ∀ {p q} (u : p ⟶ q), X.map u = 0 → (Z ⋙ shiftFunctor D (-1 : ℤ)).map u = 0 ∧ Y.map u = 0 := by
  choose u v h t using t
  let T (p) := Triangle.mk (u p) (v p) (h p)
  have ext {p q} {f g : T p ⟶ T q} (e : f.hom₂ = g.hom₂) : f = g := Triangle.hom_ext _ _
    ((isTri_of_mem (t q)).cancel_left ((Perp.shift_iff 1).1 (perp p q).2) (f.comm₁.symm.trans (e ▸ g.comm₁))) e
    ((isTri_of_mem (t p)).cancel_right (perp p q).2 (f.comm₂.trans (e ▸ g.comm₂.symm)))
  have ex {p q} (f : p ⟶ q) : ∃ g : T p ⟶ T q, g.hom₂ = X.map f :=
    let ⟨a, e⟩ := (isTri_of_mem (t q)).lift (u p ≫ X.map f) ((perp p q).1 _)
    ⟨completeDistinguishedTriangleMorphism _ _ (t p) (t q) a _ e.symm, rfl⟩
  choose m e using @ex
  let F : P ⥤ Triangle D := { obj := T, map := m, map_id _ := ext (by simp [e, T]), map_comp _ _ := ext (by simp [e]) }
  have add {p q} (f g : p ⟶ q) : m (f + g) = m f + m g := ext (by simp [e])
  refine ⟨F ⋙ Triangle.π₃, F ⋙ Triangle.π₁, (F ⋙ invRotate D).whiskerLeft Triangle.π₁Toπ₂, ⟨u, fun _ _ f => (e f ▸ (m f).comm₁).symm⟩,
    ⟨v, fun _ _ f => (e f ▸ (m f).comm₂).symm⟩, ⟨by simp [F, add]⟩, ⟨by simp [F, add]⟩, rfl, rfl,
    fun p => isTri_of_mem (inv_rot_of_distTriang _ (t p)), fun p => ⟨_, t p⟩, fun f z => by simp [F, show m f = 0 from ext ((e f).trans z)]⟩

variable {r w : ℕ} {R : Type} [Ring R] [BigLength R]

theorem exists_level (k : ℤ) (X : (lines r).Mod R) : ∃ A V, IsExt A X V ∧ (∀ a ∈ box r 0, ∀ n, ¬ level a ≤ k → A.obj.hl a n = 0) ∧
    ∀ a ∈ box r 0, ∀ n, level a ≤ k → V.obj.hl a n = 0 := by
  obtain ⟨A, V, t, x, y⟩ := exists_isExt (level_anti k) 0 X.obj
  have f : isFin _ A := Box.isFin_of_le (c := 0) X.2 fun a m n => by
    by_cases l : level a ≤ k; exacts [(le₁ t a n).trans (by simp [y a m _ l]), by simp [x a m n l]]
  exact ⟨⟨A, f⟩, ⟨V, t.fin₃ f X.2⟩, FinPart.isExt_iff.2 t, x, y⟩

structure Stage (s : Scale r) {B : Graded r} (π : CatCenter B.Space) (ρ : (Fin r → ℤ) → Ranks (B.Window w)) (e : ℝ) (k : ℤ) (X : B.Window w ⥤ (lines r).Mod R) : Prop where
  kills (P : B.Window w) (f : P ⟶ P) : f.1 = π.app P.V → X.map f = 0
  zero (P) : ∀ a ∈ box r 0, ∀ n, level a < k ∨ k < n → (X.obj P).obj.hl a n = 0
  ranks : ∀ a ∈ box r 0, k ≤ level a → ranks (X ⋙ Γ _ R a k) = ρ a
  small (b) : ∀ a ∈ box r 0, ∀ j : ℤ, -r - 1 ≤ j → j < 0 → ((X.obj ⟨B.unit, b⟩).obj.hl a (k + j)).toReal ≤ e
  heart (b) : ∀ j : ℤ, k - r - 1 ≤ j → j < 0 → (s.lines R).rk 0 ((X.obj ⟨B.unit, b⟩)⟦j⟧) ≤ e

variable [NeZero r] {s : Scale r} {B : Graded r} {π : CatCenter B.Space} {ρ : (Fin r → ℤ) → Ranks (B.Window w)} {e : ℝ} {k : ℤ} {X : B.Window w ⥤ (lines r).Mod R}

def spread (s : Scale r) : ℝ := ∑ a ∈ box r 0, |share s a|

omit [NeZero r] in
theorem sum_share_le (s : Scale r) (k : ℤ) {f : (Fin r → ℤ) → ℝ} (h : ∀ a ∈ box r 0, |f a| ≤ e) : ∑ a ∈ box r 0, (-1) ^ k * share s a * f a ≤ spread s * e :=
  (sum_le_sum fun a m => (le_abs_self _).trans (by grw [abs_mul, h a m]; simp)).trans (sum_mul ..).ge

theorem Stage.step (b : s.b₀ = 1) (h : Stage s π ρ e k X) [X.Additive] (e0 : 0 ≤ e) (k0 : 0 ≤ k) (kr : k ≤ r) : ∃ (Z : B.Window w ⥤ (lines r).Mod R) (Y : _)
    (f : Z ⋙ Ψ s 0 ⟶ Y) (g : Y ⟶ X ⋙ Ψ s 0),
    Z.Additive ∧ Stage s π ρ ((spread s + 1) * e) (k + 1) Z ∧ Graded.Short π f g ∧ gap f g ≤ (w + r + 2) * e ∧
      Round.ranks Y = ∑ a ∈ box r 0, ((-1) ^ k * share s a) • if level a = k then ρ a else 0 := by
  choose A V t x y using fun P => exists_level k (X.obj P)
  obtain ⟨V, Y, f, g, v, _, _, rfl, rfl, t, tv, kill⟩ := exists_fibres X t fun P Q => ⟨FinPart.perp_iff.2 (perp (level_anti k) (x P) (y Q)),
    FinPart.perp_iff.2 (perp (level_anti k) (fun a m n l => (cohomologyLength_shift₃ ..).trans (x P a m _ l)) (y Q))⟩
  have rY (a) (m : a ∈ box r 0) (l : level a ≤ k) := (exact_Γ a k).ranks_eq g fun P => ⟨_, _, tv P, by simp [len_Γ, cohomologyLength_shift₃, y P a m _ l]⟩
  have rV (a) (m : a ∈ box r 0) (l : ¬ level a ≤ k) := (exact_Γ a k).ranks_eq v fun P => ⟨_, _, (tv P).rot.choose_spec, by simp [len_Γ, cohomologyLength_shift₃, x P a m _ l]⟩
  let Z := V ⋙ shiftFunctor _ (-1 : ℤ)
  replace y (P a) (m : a ∈ box r 0) (n) (l : level a ≤ k) : (Z.obj P).obj.hl a n = 0 := (cohomologyLength_shift₃ ..).trans (y P a m _ l)
  have t' (P) : IsExt (Z.obj P).obj _ _ := FinPart.isExt_iff.1 (t P).isExt
  have hY (P a) (m : a ∈ box r 0) (n) : (Y.obj P).obj.hl a n ≤ (X.obj P).obj.hl a n := by
    by_cases l : level a ≤ k; exacts [(le₂ (t' P) a n).trans (by simp [y P a m _ l]), by simp [x P a m n l]]
  have hZ (P a) (m : a ∈ box r 0) (n) : (Z.obj P).obj.hl a n ≤ (X.obj P).obj.hl a (n - 1) := by
    by_cases l : level a ≤ k; exacts [by simp [y P a m n l], (le₁ (t' P) a n).trans (by simp [x P a m _ l])]
  have on (P) : OnLevel k (Y.obj P) := fun a m l n => l.lt_or_gt.elim (fun l => nonpos_iff_eq_zero.1 (h.zero P a m n (.inl l) ▸ hY P a m n)) fun l => x P a m n l.not_ge
  have top (P a) (m : a ∈ box r 0) (n) (l : k + 1 < n) : (Z.obj P).obj.hl a n = 0 := nonpos_iff_eq_zero.1 (h.zero P a m (n - 1) (by omega) ▸ hZ P a m n)
  have kills {X : B.Window w ⥤ (lines r).Mod R} (h : ∀ (P : B.Window w) (f : P ⟶ P), f.1 = π.app P.V → X.map f = 0) : Kills π (Round.ranks (X ⋙ Ψ s 0)) :=
    fun P f e => by simp [h P f e]
  have s0 : 0 ≤ spread s * e := mul_nonneg (sum_nonneg (by simp)) e0
  refine ⟨Z, _, Functor.whiskerRight f _, Functor.whiskerRight g _, inferInstance, ⟨fun P f e => (kill f (h.kills P f e)).1,
    fun P a m n l => l.elim (fun l => y P a m n (by omega)) (top P a m n), fun a m l => ?_, fun c a m j p q => ?_, fun c j p q => ?_⟩,
    ⟨kills fun P f e => (kill f (h.kills P f e)).1, kills fun P f e => (kill f (h.kills P f e)).2, kills h.kills,
      NatTrans.ext (funext fun P => ((Ψ s 0).map_comp ..).symm.trans (by simp [(t P).zero]))⟩, ?_, funext fun m => ?_⟩
  · rw [ranks_shift, add_neg_cancel_right, ← rV a m (by omega), h.ranks a m (by omega)]
  · exact (ENNReal.toReal_mono (Large.cohomologyLength_ne_top₂ (X.obj _).2 _ _) (hZ _ a m _)).trans (by rw [show k + 1 + j - 1 = k + j by ring]; linarith [h.small c a m j p q])
  · have on : OnLevel k ((Y.obj ⟨B.unit, c⟩)⟦j⟧) := fun a m l n => (cohomologyLength_shift₃ ..).trans (on _ a m l _)
    refine ((s.lines R).rk_le₂ ((t _).isExt.shift j).inv 0).trans ?_
    grw [← (s.lines R).rk_iso (shiftAdd _ j (-1)), h.heart c _ (by omega) (by omega), on.rk s b, add_one_mul, add_comm]
    exact add_le_add (sum_share_le s k fun a m => by simpa [cohomologyLength_shift₃] using (ENNReal.toReal_mono (Large.cohomologyLength_ne_top₂ (X.obj _).2 _ _) (hY _ a m _)).trans (h.small c a m j (by omega) q)) le_rfl
  · refine (gap_def ..).trans_le ((sum_le_card_nsmul _ _ e fun c _ => ((exact_Ψ s 0).gap_le (t _)).trans ?_).trans (by simp))
    have := Real.two_le_pi
    rw [len_cohomology, len_cohomology, (s.lines R).rk_of_below ((below_of_levels (X := Z.obj ⟨B.unit, c⟩) s b 0 fun a m n l =>
      if l' : level a ≤ k then y _ a m n l' else top _ a m n (by omega)).shift (θ := 1 - Real.pi) 1), add_zero]
    exact h.heart c _ (by omega) (by omega)
  · have sum {ι : Type} [Fintype ι] (P : ι → B.Window w) : OnLevel k (⨁ fun i => Y.obj (P i)) := fun a m l n =>
      (Large.cohomologyLength_congr₂ ((isFin _).ι.mapBiproduct _) a n).trans ((Large.cohomologyLength_biproduct ..).trans (sum_eq_zero fun i _ => on _ a m l n))
    rw [Finset.sum_apply]
    refine ((m.map Y).rank_map (Ψ s 0)).symm.trans ((OnLevel.rank s b (sum _) (sum _) _).trans (sum_congr rfl fun a ma => congrArg ((-1) ^ k * share s a * ·) ?_))
    split_ifs with l
    · exact ((m.map Y).rank_map _).trans (congrFun ((rY a ma l.le).trans (h.ranks a ma l.ge)) m)
    · exact ((rank_le_src _).trans (by rw [len_Γ, sum _ a ma l]; rfl)).antisymm (rank_nonneg _)

theorem exists_beilinson (b : s.b₀ = 1) (w n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {B : Graded r} {π ρ} {k : ℤ} (X : B.Window w ⥤ (lines r).Mod R)
    [X.Additive], 0 ≤ k → k + n = r + 1 → ∀ e ≥ 0, ∀ z ≥ e, Stage s π ρ e k X → (∀ a ∈ box r 0, |B.defect w (ρ a)| ≤ e) → (∀ a ∈ box r 0, |B.size w (ρ a)| ≤ z) →
      B.defect w (ranks (X ⋙ Ψ s 0)) ≤ C * e ∧ len (X ⋙ Ψ s 0) ≤ C * z ∧ ∀ χ, ∀ K ≥ 0, ∀ ε ≥ 0, Near π K ε χ →
        |χ (ranks (X ⋙ Ψ s 0)) - χ (∑ a ∈ box r 0, ((-1) ^ k * share s a) • if k ≤ level a then ρ a else 0)| ≤ C * (K * e + ε * z) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun {R} _ _ _ B π ρ k X _ _ hk e _ z _ h _ _ => ?_⟩
    have lt (a : Fin r → ℤ) : level a < k := by grind [level_le a]
    have : ranks (X ⋙ Ψ s 0) = 0 := funext fun m => ((ranks_le _ m).trans (sum_nonpos fun i _ =>
      (len_of_isZero ((Ψ s 0).map_isZero (isZero_of_box fun a m n => h.zero _ a m n (.inl (lt a))))).le)).antisymm (ranks_nonneg ..)
    rw [← size_ranks, this]; simp [(lt _).not_ge]
  | succ n ih =>
    obtain ⟨C, C0, ih⟩ := ih
    have s0 : 0 ≤ spread s := sum_nonneg (by simp)
    have t0 := (terms_pos (r := r) (w := w)).le
    obtain ⟨c, c0, hc⟩ : ∃ c ≥ (0 : ℝ), c = C * (spread s + 1) + spread s + (terms r w + 1) * (w + r + 2) := ⟨_, by positivity, rfl⟩
    refine ⟨3 * c, by positivity, fun {R} _ _ _ B π ρ k X _ k0 hk e e0 z ez h d sz => ?_⟩
    have z0 := e0.trans ez
    obtain ⟨Z, Y, f, g, _, st, sh, gp, eq⟩ := h.step b e0 k0 (by omega)
    obtain ⟨dZ, sZ, main⟩ := ih Z (by omega) (by omega) _ (by positivity) ((spread s + 1) * z) (by gcongr) st
      (fun a m => (d a m).trans (le_mul_of_one_le_left e0 (by simpa))) fun a m => (sz a m).trans (le_mul_of_one_le_left z0 (by simpa))
    have bound (φ : Weight (B.Window w)) {e} (e0 : 0 ≤ e) (h : ∀ a ∈ box r 0, |φ (ρ a)| ≤ e) : φ (ranks Y) ≤ spread s * e := by
      simpa only [eq, map_sum, map_smul] using! sum_share_le s k (f := fun a => φ (if level a = k then ρ a else 0)) fun a m => by split_ifs <;> simp [h a m, e0]
    have dY := bound _ e0 d; have sY := size_ranks Y ▸ bound _ z0 sz; have := sh.add₂
    have W : (0 : ℝ) ≤ w + r + 2 := by positivity
    have p := mul_nonneg W e0; have q := mul_nonneg t0 p; have q' := mul_nonneg t0 (mul_nonneg W z0)
    have dX : B.defect w (ranks (X ⋙ Ψ s 0)) ≤ c * e := by rw [hc]; linarith only [(abs_le.1 (defect_three sh.zero).1).1, mul_le_mul_of_nonneg_left gp t0, dZ, dY, p]
    have sX : len (X ⋙ Ψ s 0) ≤ c * z := by
      rw [hc]; unfold gap at gp; linarith only [gp, rank_add_rank_le sh.zero, sY, sZ, len_nonneg (Z ⋙ Ψ s 0), mul_le_mul_of_nonneg_left ez W, q']
    refine ⟨by linarith only [dX, mul_nonneg c0 e0], by linarith only [sX, mul_nonneg c0 z0], fun χ K K0 ε ε0 near => ?_⟩
    have x := near.le sh; have y := main χ K K0 ε ε0 near
    grw [show cost f g ≤ 2 * c * e by subst hc; unfold cost; linarith only [dX, dY, dZ, gp, q],
      show len (Z ⋙ Ψ s 0) + len Y + len (X ⋙ Ψ s 0) ≤ 2 * c * z by subst hc; linarith only [sX, sY, sZ, q', mul_nonneg W z0]] at x
    have l : C * (spread s + 1) * (K * e + ε * z) ≤ c * (K * e + ε * z) := by gcongr; rw [hc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
    rw [show (∑ a ∈ box r 0, ((-1) ^ k * share s a) • if k ≤ level a then ρ a else 0) = ranks Y - ∑ a ∈ box r 0, ((-1) ^ (k + 1) * share s a) • if k + 1 ≤ level a then ρ a else 0 by
      rw [eq, ← sum_sub_distrib, zpow_add_one₀ (by simp)]; exact sum_congr rfl fun a _ => by split_ifs <;> first | omega | simp, map_sub]
    rw [abs_le] at x y ⊢; constructor <;> linarith only [x, y, l]

end GaussianVarieties.Round
