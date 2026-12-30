import Gln.Reciprocity.FontaineMazur.Registers.EntropyCone
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

noncomputable section

open Filter Discrete MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

structure Ground.PermHom (G : Ground Λ) (G' : Ground Λ') [G.Perms] [G'.Perms] where
  toFun : G.Sub → G'.Sub
  map_inf : ∀ S T, toFun (S ⊓ T) = toFun S ⊓ toFun T
  val_map : ∀ S, val (toFun S) = val S
  degGE : ∀ {S a}, S.DegGE a → (toFun S).DegGE a
  rename : ∀ f S, (G'.rename f).sub (toFun S) = toFun ((G.rename f).sub S)
  perm : ∀ g S, (G'.perm g).sub (toFun S) = toFun ((G.perm g).sub S)

namespace Ground.PermHom

variable {G : Ground Λ} {G' : Ground Λ'} [G'.Perms]

def refl (G : Ground Λ) [G.Perms] : G.PermHom G :=
  ⟨id, fun _ _ => rfl, fun _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl⟩

def hom [G.Perms] (h : G.PermHom G') : MetricLatticeHom G.Sub G'.Sub :=
  ⟨⟨h.toFun, .of_map_inf h.map_inf⟩, h.val_map, eq_of_le_of_val_le le_top (by simp [h.val_map])⟩

open Registers in
@[reducible] def registers [Registers G] (h : G.PermHom G') : Registers G' where
  point z := (point z).map h.hom
  degGE_step z a := h.degGE (degGE_step z a)
  perm_step g z a := (h.perm g _).trans (congrArg h.toFun (perm_step g z a))
  rename_step f ξ a := (h.rename f _).trans (congrArg h.toFun (rename_step f ξ a))
  point_smul c z := by rw [point_smul, RealFiltration.map_smul]
  point_add ξ η := by rw [point_add, RealFiltration.map_coneAdd h.hom _ _ h.map_inf]
  mean_point z := by rw [RealFiltration.mean_map, mean_point]
  norm_point_sq := by rw [RealFiltration.norm_map, norm_point_sq]
  tail_le z r := by rw [RealFiltration.norm_map, RealFiltration.layerCakeIntegrand_val_map]; exact tail_le z r

end Ground.PermHom

namespace Scales.GroundLimit

open Ground.Perms

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {H : ∀ i, Ground (Λs i)}
  {G : Ground Λ} {G' : Ground Λ'} (L : c.GroundLimit D H G') [∀ i, (H i).Perms]

class KeepsPerms [G'.Perms] : Prop where
  perm : ∀ g, c.EmbeddingLimit L.toBundleLimit L.toBundleLimit (fun i => (H i).perm g) (G'.perm g)

@[reducible] def perms : G'.Perms :=
  haveI r (g) := L.embeddingLimit L.toBundleLimit fun i => (H i).perm g
  { perm g := L.embedding L.toBundleLimit fun i => (H i).perm g
    perm_one := (r 1).eq .refl (.of_forall fun _ => perm_one)
    perm_mul g k := (r _).eq ((r k).trans (r g)) (.of_forall fun _ => perm_mul g k)
    perm_trans_rename f g := ((r g).trans (L.rename f)).eq ((L.rename f).trans (r _))
      (.of_forall fun _ => perm_trans_rename f g)
    perm_right g S' := by
      obtain ⟨S, h⟩ := L.exists_family S'
      exact ((r _).sub (L.tensor.right h)).eq (L.tensor.right h) (.of_forall fun _ => perm_right g _)
    perm_lat g Y' Z' := by
      obtain ⟨Y, h⟩ := L.lat_exists_family Y'
      obtain ⟨Z, k⟩ := L.lat_exists_family Z'
      exact ((r _).lat (L.tensor.lat h k)).eq (L.tensor.lat ((r g).lat h) k)
        (.of_forall fun _ => perm_lat g _ _) }

theorem keepsPerms : letI := L.perms; L.KeepsPerms :=
  letI := L.perms
  ⟨fun _ => L.embeddingLimit L.toBundleLimit _⟩

theorem exists_permHom [G.Perms] [G'.Perms] [keeps : L.KeepsPerms] (one_le : ∀ᶠ i in c.filter, 1 ≤ c.factor i)
    (h : ∀ i, G.PermHom (H i)) : ∃ k : G.PermHom G', ∀ S, L.SubLim (fun i => (h i).toFun S) (k.toFun S) := by
  have deg {S : G.Sub} {a} (hS : S.DegGE a) : ∀ᶠ i in c.filter, ((h i).toFun S).DegGE (a * c.factor i) :=
    one_le.mono fun i le => (h i).degGE
      ⟨hS.1, by nlinarith [hS.2, Bundle.IsNeutral.deg_nonpos hS.1]⟩
  have has (S : G.Sub) : L.HasLim fun i => (h i).toFun S := .of_approx fun ε pos => by
    obtain ⟨T, hT, near⟩ := G.dense_finDeg.exists_dist_lt S pos
    refine ⟨_, .of_degGE (deg ⟨hT, le_rfl⟩), .of_forall fun i => le_trans ?_ near.le⟩
    simp only [dist_eq_val_add_sub, ← (h i).map_inf, (h i).val_map, le_rfl]
  choose k hk using has
  exact ⟨⟨k, fun S T => (hk _).eq ((hk S).inf (hk T)) (.of_forall fun i => (h i).map_inf S T),
    fun S => (hk S).val_eq (.of_forall fun i => (h i).val_map S), fun hS => (hk _).degGE (deg hS),
    fun f S => ((L.rename f).sub (hk S)).eq (hk _) (.of_forall fun i => (h i).rename f S),
    fun g S => ((keeps.perm g).sub (hk S)).eq (hk _) (.of_forall fun i => (h i).perm g S)⟩, hk⟩

end Scales.GroundLimit

variable {G : Ground Λ} {G' : Ground Λ'} {φ : DepthHom Λ Λ'}

theorem Ground.IsIteratedLimit.exists_permHom [G.Perms] (later : G.IsIteratedLimit G' φ) : ∃ _ : G'.Perms, Nonempty (G.PermHom G') := by
  induction later with
  | refl => exact ⟨_, ⟨.refl G⟩⟩
  | limit L one_le _ _ ih =>
    choose perms h using ih
    let _ := L.perms
    have := L.keepsPerms
    exact ⟨_, (L.exists_permHom (.of_forall one_le) fun i => (h i).some).nonempty⟩

theorem Ground.IsIteratedLimit.nonempty_registers [Registers G] (later : G.IsIteratedLimit G' φ) : Nonempty (Registers G') :=
  let ⟨_, ⟨h⟩⟩ := later.exists_permHom
  ⟨h.registers⟩

end FontaineMazurTheory
