import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic

noncomputable section

open MetricLattice ValuedModule

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι : Type} [Fintype ι] {M N P : System Λ} (φ : M.Map N)

def Map.trans (ψ : N.Map P) : M.Map P where
  app S := ψ.app (φ.app S)
  app_infComap _ _ _ := by rw [φ.app_infComap, ψ.app_infComap]
  val_sub _ _ := by simp
  app_act _ _ := by rw [φ.app_act, ψ.app_act]
  finDeg h := ψ.finDeg (φ.finDeg h)
  le_deg h := (φ.le_deg h).trans (ψ.le_deg (φ.finDeg h))
  deg_sub δ _ h := (ψ.deg_sub δ (φ.finDeg h)).trans (φ.deg_sub δ h)

theorem Map.vol_spread (δ : ι → Λ) {T : ι → M.Sub Unit} {S} (hT : ∀ i, M.FinDeg (T i)) (hS : M.FinDeg S) :
    N.deg δ (N.spread (fun i => φ.app (T i)) (φ.app S)) - N.deg 0 (N.spread (fun i => φ.app (T i)) (φ.app S)) =
      M.deg δ (M.spread T S) - M.deg 0 (M.spread T S) := by
  rw [← φ.deg_sub δ (show M.FinDeg (M.spread T S) from hS.mapSup _ (.pi hT)), spread, spread, Hom.app_mapSup, Reduction.app_box]

include φ in
theorem Map.twistsMeet (h : M.TwistsMeet) : N.TwistsMeet := fun δ => by
  simpa only [Reduction.app_bot, Reduction.app_top] using (φ.vol_spread δ (fun _ => .bot) .top).trans_le (h δ)

include φ in
theorem Map.hasConstants (h : M.HasConstants) : N.HasConstants := fun n pos => by
  obtain ⟨c, h⟩ := h n pos
  exact ⟨.comp ⟨⟨⟨φ.app, φ.app_sup⟩, φ.app_inf⟩, φ.app_top, φ.app_bot⟩ c,
    fun V => ⟨(val_hom_app _ φ.toHom).trans (h V).1, φ.finDeg (h V).2.1, (h V).2.2.trans (φ.le_deg (h V).2.1)⟩⟩

def Map.reading {G : Ground Λ} [G.Perms] (R : N.FiniteDegreeReading G) : M.FiniteDegreeReading G where
  sub S := R.sub (φ.app S)
  val_sub h := by rw [R.val_sub (φ.finDeg h), val_hom_app]
  sub_sup h h' := by rw [Hom.app_sup, R.sub_sup (φ.finDeg h) (φ.finDeg h')]
  sub_inf h h' := by rw [Hom.app_inf, R.sub_inf (φ.finDeg h) (φ.finDeg h')]
  sub_rename f _ h := by rw [φ.app_act, R.sub_rename f (φ.finDeg h)]
  sub_perm g _ h := by rw [φ.app_act, R.sub_perm g (φ.finDeg h)]
  degGE h := ⟨(R.degGE (φ.finDeg h)).1, (φ.le_deg h).trans (R.degGE (φ.finDeg h)).2⟩
  vol_eq i₀ _ hT bot le hS := by
    rw [R.vol_eq i₀ (fun i => φ.finDeg (hT i)) (by simp [bot]) le (φ.finDeg hS), φ.vol_spread _ hT hS,
      ← φ.vol_spread _ hT .bot, Reduction.app_bot]

end FontaineMazurTheory.System
