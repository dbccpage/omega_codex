import Gln.Reciprocity.FontaineMazur.Model.Realisation
import Gln.Reciprocity.FontaineMazur.LinearSystem.Main

noncomputable section

open ValuedModule RankModule MetricLattice

namespace FontaineMazurTheory.Model.Tower

variable (T : Tower) {ι κ : Type} [Fintype ι] [Fintype κ]

def act : Move → T.W.Hom T.W
  | .rename f => T.rename f
  | .perm g => T.perm g

theorem act_laws : Move.Laws fun m (S : T.W.Sub ι) => (T.act m).app S where
  rename_refl S := congrArg (·.app S) T.rename_refl
  rename_rename f g S := congrArg (·.app S) (T.rename_trans f g).symm
  perm_one S := congrArg (·.app S) (map_one T.perm)
  perm_perm g k S := congrArg (·.app S) (map_mul T.perm g k).symm
  rename_perm f g S := congrArg (·.app S) (T.rename_mul_perm f g)
  perm_odd g S := congrArg (·.app S) (T.perm_mul_rename Move.even_ne_odd g)

@[reducible] def system : System T.Λ where
  toRankModule := T.W
  FinDeg S := S ∈ T.finite _
  deg δ S := T.deg S + T.vol δ S
  act := T.act
  laws _ _ := T.act_laws
  finDeg_closed := T.closed
  finDeg_top := ⟨0, degGE_top⟩
  finDeg_act m _ h := by cases m <;> simpa [act]
  deg_act m _ _ _ := by cases m <;> simp [act]
  deg_bot _ := by simp
  deg_add_const δ c S _ := by rw [vol_add_const, add_assoc, val_eq_dim]
  deg_add_le le _ _ hA hB := (slope hA hB _ le).2.2
  deg_unit_nonpos _ := by simpa using deg_nonpos _

theorem isSmall : T.system.IsSmall := fun ι _ => small_subtype (T.W.Sub ι) _

theorem isNeutral : T.system.IsNeutral := by simp [System.IsNeutral]

theorem left_inf_right (S : T.W.Sub ι) (U : T.W.Sub κ) :
    T.system.left κ S ⊓ T.system.right ι U = T.mul S U := rfl

theorem left_eq_mul (S : T.W.Sub ι) : T.system.left κ S = T.mul S ⊤ := by
  rw [← left_inf_right, left_eq_inf]
  exact Sub.le_def.2 fun x _ => by simp [System.right, System.odd]

theorem dimsMultiply : T.system.DimsMultiply := fun _ _ U _ _ S _ => T.dim_mul S U

theorem volsMultiply : T.system.VolumesMultiplicative := by
  intro ι κ _ _ δ γ S' S U _ _ le _
  have zero : prodTwist (0 : ι → T.Λ) (0 : κ → T.Λ) = 0 := funext fun _ => add_zero _
  have whole : T.vol (prodTwist δ γ) _ = _ := T.vol_mul δ γ le U
  have part : T.vol (prodTwist δ γ) _ = _ := T.vol_mul δ γ (le_refl S') ⊤
  rw [sup_idem] at part
  have eq : T.system.between S' S U = T.mul S' ⊤ ⊔ T.mul S U := congrArg (· ⊔ _) (T.left_eq_mul S')
  simp only [System.degOn, eq, left_eq_mul, zero, vol_zero, whole, part, val_eq_dim]
  ring

theorem twistsMeet : T.system.TwistsMeet := fun δ => by
  have eq : T.system.spread (fun _ : Bool => ⊥) ⊤ = (⊤ : T.W.Sub Unit).map (.of fun _ _ => 1) :=
    congrArg _ Sub.pi_bot
  simp only [eq, vol_zero]
  simp [vol_diagonal, dim_top]

theorem exists_realises :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : G.Perms) (φ : DepthHom T.Λ Λ), Nonempty (Realises T G φ) := by
  obtain ⟨G, perms, ⟨R⟩⟩ :=
    System.exists_ground T.isSmall T.isNeutral T.dimsMultiply T.volsMultiply T.twistsMeet
  exact ⟨_, G, perms, .id _, ⟨{
    sub := R.sub
    sup := R.sub_sup
    inf := R.sub_inf
    val_eq := R.val_sub
    degGE := fun h => by simpa using R.degGE h
    rename := R.sub_rename
    perm := R.sub_perm
    vol_eq := fun {_ δ U S} anti _ bot hU hS => by
      have := R.vol_eq (T := U) (δ := δ) (S := S) 0 hU bot (fun i => anti i.zero_le) hS
      simp only [vol_zero, add_zero, add_sub_cancel_left] at this
      simp only [DepthHom.id_apply]
      exact this }⟩⟩

end FontaineMazurTheory.Model.Tower
