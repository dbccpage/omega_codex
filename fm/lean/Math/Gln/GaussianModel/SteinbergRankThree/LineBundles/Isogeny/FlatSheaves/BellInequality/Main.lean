import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.Inequality
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.Superadditivity
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.BellInequality.FirstLevelWindows
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Sheaf
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι] [DecidableEq ι]
  [HasDim S] [FinMod S M] {τ : Bool → ℍ} {F : Sheaf S M ι τ} {T : Bell τ} {e : Bool ↪ ι} {κ : ℝ} {A B : Submodule S M}

theorem Preserves.value_mono (a : F.Preserves A) (b : F.Preserves B) (l : A ≤ B) : T.value a.part e ≤ T.value b.part e :=
  IsHom.value_le (g := Submodule.inclusion l) (fun _ _ _ _ _ _ m => m) T e (Submodule.inclusion_injective l)

variable (F T e κ A) in
structure Passes : Prop where
  preserves : F.Preserves A
  le : κ * realDim A ≤ T.value preserves.part e

theorem exists_maximal_passes (F : Sheaf S M ι τ) (T : Bell τ) (e : Bool ↪ ι) (p : 0 ≤ κ) : ∃ A, Maximal (F.Passes T e κ) A := by
  refine zorn_le₀ {A | F.Passes T e κ A} fun C m c => ⟨_, ⟨.sSup fun A a => (m a).1, ?_⟩, fun _ => le_sSup⟩
  conv_lhs => rw [sSup_eq_iSup', realDim_iSup_of_directed c.directedOn.directed_val, Real.mul_iSup_of_nonneg p]
  exact Real.iSup_le (fun A => (m A.2).2.trans (Preserves.value_mono _ _ (le_sSup A.2))) (sub_nonneg.2 (realDim_mono le_sup_right))

theorem Passes.hull (a : F.Passes T e κ A) : F.Passes T e κ (hull A) :=
  ⟨a.1.hull, by simpa using a.2.trans (a.1.value_mono a.1.hull (le_hull A))⟩

theorem Passes.extend (a : F.Passes T e κ A) {B : Submodule S (M ⧸ A)} (b : a.1.quotient.Passes T e κ B) : F.Passes T e κ (B.comap A.mkQ) := by
  have i := b.1.comap a.1.isHom_mkQ
  have l := A.le_comap_mkQ B
  refine ⟨i, le_trans ?_ (IsHom.value_add_le (F := a.1.part) (H := b.1.part) (g := Submodule.inclusion l) (q := A.mkQ.submoduleComap B)
    (fun _ _ _ _ _ _ m => m) T e (fun _ _ _ _ _ _ m => ⟨_, m, rfl⟩) (Submodule.inclusion_injective l)
    (LinearMap.submoduleComap_surjective_of_surjective _ _ A.mkQ_surjective) fun w => ?_)⟩
  · grw [← a.2, ← b.2, ← realDim_map_add_realDim_inf_ker A.mkQ (B.comap _), Submodule.map_comap_eq_of_surjective A.mkQ_surjective, A.ker_mkQ, inf_of_le_right l]
    linarith
  · rw [← LinearMap.coe_range, Submodule.range_inclusion]; simp [Subtype.ext_iff]

theorem exists_window (F : Sheaf S M ι τ) (v : F.Violates) (k : F.HasHeight) :
    ∃ h > 0, ∀ u > h, ∃ (N : Type) (_ : AddCommGroup N) (_ : Module S N) (_ : Module ℂ N) (_ : IsScalarTower ℂ S N) (W : Sheaf S N ι τ),
      W.IsWindow h u := by
  obtain ⟨e, T, v⟩ := v
  have := e.injective.nontrivial
  obtain ⟨u, p, v⟩ : ∃ u > 0, T.value F e < (T.bound - T.side ^ 4 * u) * size S M :=
    (continuousAt_const.eventually_lt (by fun_prop) (by simpa using v)).exists_gt
  obtain ⟨A, m⟩ := F.exists_maximal_passes T e (pos_of_mul_pos_left (v.trans_le' (sub_nonneg.2 (realDim_mono le_sup_right))) (realDim_nonneg _)).le
  have i := m.1.1
  have : Strict S (M ⧸ A) := by rw [m.eq_of_le m.1.hull (le_hull A)]; infer_instance
  have a : i.quotient.values u = ⊥ := Submodule.comap_injective_of_surjective A.mkQ_surjective <| by
    simpa using m.eq_of_ge (m.1.extend ⟨i.quotient.preserves_values u, by simpa using T.le_value _ e p values_part⟩) (A.le_comap_mkQ _)
  obtain ⟨w, b⟩ := k.exists_values (A := A) <| (realDim_mono le_top).lt_of_ne fun z =>
    v.not_ge (by simpa [z] using m.1.2.trans (i.isHom_subtype.value_le T e A.injective_subtype))
  obtain ⟨h, l, k⟩ := exists_isWindow (v := w) a fun z => b (by simpa [z] using i.isHom_mkQ.values_le w)
  exact ⟨h, p.trans_le l, fun u l => ⟨_, _, _, _, inferInstance, _, k u l⟩⟩
