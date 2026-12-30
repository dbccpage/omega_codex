import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.SubspacesReadInLimit
import Gln.Reciprocity.FontaineMazur.GrowingRank.LatticeLength

noncomputable section

open Filter Topology ValuedModule RankModule MetricLattice FontaineMazurTheory.Model FontaineMazurTheory.System.Constants
open Fintype (card)

namespace FontaineMazurTheory.Format.Wide

variable {T : Tower} (V : Wide T) {F : Type} [Field F] [NumberField F] {σ : F →+* AlgebraicClosure ℚ} {X : AdelicModel F}
  (R : TowerReading T σ X) {α β : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] (p : ∀ h, Placement (α h))
  (q : ∀ h, Placement (β h))

theorem tendsto_scale : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) (hyperfilter ℕ) atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).mono_left Nat.hyperfilter_le_atTop

def placed (U : ∀ h, Submodule F (α h → F)) : V.W.Sub Unit :=
  letI := fun h => (p h).group
  V.read R (fun k : ℕ => (p (2 ^ k)).slot) fun k => ordinary X.M (U (2 ^ k))

variable {U : ∀ h, Submodule F (α h → F)}

theorem has_placed {c} (h : HeightLE U c) : V.Has (V.placed R p U) (-c) :=
  letI := fun h => (p h).group
  V.has_read R _ fun b lt => (tendsto_scale.eventually (h (-b) (lt_neg.1 lt))).mono fun k h => (h X).mono (by simp)

theorem finDeg_placed (h : Moderate U) : V.system.FinDeg (V.placed R p U) := (V.has_placed R p h.choose_spec).le_deg.1

theorem rename_placed (f) : letI := fun h => (p h).group
    (V.act (.rename f)).app (V.placed R p U) = V.read R (fun k : ℕ => (p (2 ^ k)).slot.map f) fun k => ordinary X.M (U (2 ^ k)) := by
  let := fun h => (p h).group
  exact (V.rename_read ..).trans (congrArg _ (funext fun _ => app_ordinary ..))

theorem placed_left : V.placed R (fun h => (p h).prod (q h)) (fun h => copies (.prodComm ..) (U h)) =
    (V.act (.rename IndexRelabelling.even)).app (V.placed R p U) := by
  let := fun h => (p h).group
  let := fun h => (q h).group
  have := V.read_inl R (fun k : ℕ => ordinary X.M (U (2 ^ k))) fun k => ((p (2 ^ k)).slot.exists_prod (q (2 ^ k)).slot).choose
  simp only [← ordinary_copies, fun h => ((p h).slot.exists_prod (q h).slot).choose_spec.1] at this
  exact this.trans (V.rename_placed R p _).symm

theorem placed_right : V.placed R (fun h => (q h).prod (p h)) (fun h => copies (.refl _) (U h)) =
    (V.act (.rename IndexRelabelling.odd)).app (V.placed R p U) := by
  let := fun h => (p h).group
  let := fun h => (q h).group
  have := V.read_inr R (fun k : ℕ => ordinary X.M (U (2 ^ k))) fun k => ((q (2 ^ k)).slot.exists_prod (p (2 ^ k)).slot).choose
  simp only [← ordinary_copies, fun h => ((q h).slot.exists_prod (p h).slot).choose_spec.2] at this
  exact this.trans (V.rename_placed R p _).symm

variable {V} {G : Ground T.Λ} [G.Perms] (Q : V.system.FiniteDegreeReading G)

def realises : Realises T G (.id _) :=
  letI R := V.map.reading Q
  { sub := R.sub
    sup := R.sub_sup
    inf := R.sub_inf
    val_eq := R.val_sub
    degGE := fun h => by simpa using R.degGE h
    rename := R.sub_rename
    perm := R.sub_perm
    vol_eq := fun {_ δ U S} anti _ bot hU hS => by
      have := R.vol_eq (T := U) (δ := δ) (S := S) 0 hU bot (fun i => anti i.zero_le) hS
      simp only [Tower.vol_zero, add_zero, add_sub_cancel_left] at this
      simp only [DepthHom.id_apply]
      exact this }

theorem isLimit : IsLimit G.toBundle ((T.places.map (.id _)).field σ) (Filter.map (fun k : ℕ => (2 : ℝ) ^ k) (hyperfilter ℕ))
    fun U => Q.sub (V.placed R p U) := by
  let := fun h => (p h).group
  have fin {U} := V.finDeg_placed R p (U := U)
  refine ⟨fun h => (p h).nonempty, fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun {U} h => ?_, fun 𝔭 J _ _ U d h nonneg => ?_⟩
  · obtain ⟨fin, le⟩ := (V.has_placed R p h).le_deg
    exact ⟨(Q.degGE fin).1, le.trans (Q.degGE fin).2⟩
  · rw [← Q.sub_sup (fin h) (fin h')]
    simp only [placed, Pi.sup_apply, ordinary_sup]
    exact congrArg _ (V.read_sup ..)
  · rw [← Q.sub_inf (fin h) (fin h')]
    simp only [placed, Pi.inf_apply, ordinary_inf]
    exact congrArg _ (V.read_inf ..)
  · rw [Q.val_sub (fin h), tendsto_map'_iff]
    exact (V.tendsto_val_read R _ _).congr fun k => by simp [val_eq_dim]
  · rw [tendsto_map'_iff]
    refine (tendsto_val_lattice R (fun k : ℕ => (p (2 ^ k)).slot) Q 𝔭 (fun j k => ordinary X.M (U j (2 ^ k))) d
      (fun j => fin (h j)) nonneg).neg.congr fun k => ?_
    rw [val_inf_lattice_ordinary, Function.comp_apply]
    ring

def formats : Formats G ((T.places.map (.id _)).field σ) where
  filter := (hyperfilter ℕ).map fun k : ℕ => (2 : ℝ) ^ k
  le_atTop := tendsto_scale
  sub p U := Q.sub (V.placed R p U)
  isLimit p := isLimit R p Q
  sub_left p q _ h := by rw [placed_left, G.left_eq]; exact Q.sub_rename _ (V.finDeg_placed R p h)
  sub_right p q _ h := by rw [placed_right, G.right_eq]; exact Q.sub_rename _ (V.finDeg_placed R q h)

theorem nonempty_beside : Nonempty ((formats R Q).Beside ((realises Q).families R) p) := by
  let := fun h => (p h).group
  let read (S : ∀ k : ℕ, X.M.Sub (α (2 ^ k))) := V.read R (fun k : ℕ => (p (2 ^ k)).slot.map IndexRelabelling.even)
    fun k => (Model.rename X.toGaussianModel IndexRelabelling.odd).app (S k)
  refine ⟨fun S S' => V.system.FinDeg (read S) ∧ Q.sub (read S) = S', fun {U} h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : read (fun k => ordinary X.M (U (2 ^ k))) = (V.act (.rename IndexRelabelling.even)).app (V.placed R p U) := by
      simp only [read, app_ordinary]; exact (V.rename_placed R p _).symm
    rw [this, G.left_eq]
    exact ⟨V.system.finDeg_act _ (V.finDeg_placed R p h), Q.sub_rename _ (V.finDeg_placed R p h)⟩
  · intro S S' h
    replace h := (realises Q).families_rename R IndexRelabelling.odd h
    simp only [read, Reduction.app_pow, read_pow, G.right_eq]
    exact ⟨V.map.finDeg h.1, h.2⟩
  · rintro S _ U _ ⟨hS, rfl⟩ ⟨hU, rfl⟩
    simp only [read, Hom.app_sup, read_sup]
    exact ⟨System.FinDeg.sup (M := V.system) hS hU, Q.sub_sup hS hU⟩
  · rintro S _ U _ ⟨hS, rfl⟩ ⟨hU, rfl⟩
    simp only [read, Hom.app_inf, read_inf]
    exact ⟨System.FinDeg.inf (M := V.system) hS hU, Q.sub_inf hS hU⟩
  · rintro S _ ⟨hS, rfl⟩
    rw [Q.val_sub hS]
    exact (V.tendsto_val_read R _ _).congr fun k => by simp only [val_eq_dim, Reduction.dim_app]
  · rintro 𝔭 S _ U _ d ⟨hS, rfl⟩ ⟨hU, rfl⟩ nonneg
    refine (tendsto_lengthMod R _ Q 𝔭 hS hU nonneg).congr fun k => ?_
    have odd : Model.rename X.toGaussianModel IndexRelabelling.odd = X.action (.copy 1) := rename_indexCopy _ 1
    simp only [odd, (X.lattices 𝔭).lattice_app (X.lattices 𝔭).isEquivariant, relVal, ← Hom.app_inf, Reduction.val_sub]

end FontaineMazurTheory.Format.Wide
