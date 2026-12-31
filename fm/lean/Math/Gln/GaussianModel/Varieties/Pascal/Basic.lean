import Gln.GaussianModel.Varieties.Pascal.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section

namespace GaussianVarieties
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent GaussianCohomology Setting

namespace Setting
variable [Setting] {ι : Type} [Finite ι] {X : L.Sub ι} {z w : Z}

theorem modulus_apply (z : Z) : modulus z = Real.exp z.1.toAdd := rfl

theorem modulus_pos (z : Z) : 0 < modulus z := Real.exp_pos _

theorem act_apply (z : Z) : act z X = flow z.1.toAdd (galExt z.2⁻¹ X) := rfl

theorem act_one (h : Kbar X) : act 1 X = X := by simpa [act_apply, galExt.one_apply h] using (flow_spec h).1

theorem act_mul (z w : Z) (h : Kbar X) : act (z * w) X = act z (act w X) := by
  have m := galExt.mem w.2⁻¹ h
  simp [act_apply, galExt.mul_apply _ _ h, ← ((flow_spec m).2.2 _).2.2.2, ← ((flow_spec (galExt.mem _ m)).2.2 _).2.2.1, add_comm]

theorem fixes_one (v) : Fixes 1 v := fun _ _ _ h => by rw [act_one h]

theorem Fixes.mul {v} (h : Fixes z v) (k : Fixes w v) : Fixes (z * w) v := fun _ _ _ m => by rw [act_mul _ _ m, h (act_mem w m), k m]

theorem Fixes.pow {v} (h : Fixes z v) : ∀ j : ℕ, Fixes (z ^ j) v | 0 => pow_zero z ▸ fixes_one v | j + 1 => pow_succ z j ▸ (h.pow j).mul h

end Setting

namespace Ground
open RankTwoForms.Planes (Frame Adm Entries)
variable [Ground] {x y : Ops} {S : Set Site}

instance : RamanujanBound.IsHard (lin (Op (constants L).lin)) := have := hard; .map (toOp (Op (constants L).lin)).toSitedFieldEmbedding.toEmb

instance : RamanujanBound.IsHard (lin (Op Kbar.lin)) := have := hard
  .map ((toOp (Op Kbar.lin)).toSitedFieldEmbedding.comp (Kbar.toLin.comp ((SitedFieldEmbedding.id L).toPartialFieldEmb _) constants_le).toSitedFieldEmbedding).toEmb

@[simp] theorem toMap_zero : toMap 0 = 0 := rfl
@[simp] theorem toMap_one : toMap 1 = 1 := rfl
@[simp] theorem toMap_add : toMap (x + y) = toMap x + toMap y := rfl
@[simp] theorem toMap_mul : toMap (x * y) = toMap y * toMap x := rfl

@[simp] theorem toMap_sum {J : Type} (s : Finset J) (x : J → Ops) : toMap (∑ j ∈ s, x j) = ∑ j ∈ s, toMap (x j) := map_sum (AddMonoidHom.mk' toMap fun _ _ => rfl) x s

theorem graph_toMap : (toMap x).graph = (Mirror.of.symm x).graph := Lin.Sub.rel_ext fun _ _ => by
  rw [Lin.Map.rel_graph]; exact funext_iff.trans (by simp [Unique.forall_iff]; rfl)

@[simp] theorem graph_toOps (x : F) : (toMap (toOps x)).graph = graphIn x := graph_toMap.trans (graph_ofFEmb ..)

@[simp] theorem graphIn_const (x : R) : graphIn (const x) = graphIn x := graphIn_onOps ..

@[simp] theorem graphIn_actOp (z) (x : F) : graphIn (actOp z x) = act z (graphIn x) := graphIn_onOps ..

theorem graph_smul (g : Equiv.Perm Site) : (toMap (g • x)).graph = perm g (toMap x).graph := by rw [graph_toMap, graph_toMap]; exact Op.graph_smul g

theorem graphIn_smul (g : Equiv.Perm Site) (x : F) : graphIn (g • x) = perm g (graphIn x) := (congrArg _ (Op.graph_smul g)).trans (Kbar.incl.map_perm ..)

theorem lies_iff {x : F} : Lies S x ↔ On S (graphIn x) := Mirror.lies_unop.symm.trans (Op.lies_iff.trans Kbar.incl.on_iff.symm)

theorem toMap_algebraMap {Q} (𝔉 : Frame matrices Q) (c : Qbar) : toMap (algebraMap _ _ c) = 𝔉.act fun _ => c • 1 :=
  Lin.Map.graph_injective (((graph_toOps _).trans (graphIn_const _)).trans (scalars_eq 𝔉 c).symm)

@[simp] theorem toMap_rows {Q} (𝔉 : Frame matrices Q) (a) : toMap (rows 𝔉 a) = 𝔉.act fun i => (a i).transpose := toMap.apply_symm_apply _

theorem number_eq {Q} (𝔉 : Frame matrices Q) {x : τ → Qbar} (h : Adm x) : number x = rows 𝔉 fun i => x i • 1 :=
  (Classical.epsilon_spec (p := fun y => ∀ (Q) (𝔉 : Frame matrices Q), rows 𝔉 (fun i => x i • 1) = y)
    ⟨rows 𝔉 fun i => x i • 1, fun _ 𝔊 => by simpa [rows] using 𝔊.scalar_eq 𝔉 h⟩ Q 𝔉).symm

end Ground
end GaussianVarieties
