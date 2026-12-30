import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.SurfaceMaps

namespace FormsAsCovers.Summit.Total.Surface.Hom
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model
open FormsAsCovers.Cover.ClassField (sqMap)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Grand.Setting L n) (𝓗 : Grand.Setting L (base n)) {S₀ S : Surface L n} (f : S₀.Hom S)

noncomputable def onFactor : ∀ j, (Over.factors 𝓖 𝓗 S₀.factor j).E →+ (Over.factors 𝓖 𝓗 S.factor j).E
  | some true => .id _ | some false => .id _ | none => .prodMap (.id _) (Finsupp.mapDomain.addMonoidHom f.index)

noncomputable def exp : Exponents 𝓖 𝓗 S₀ →+ Exponents 𝓖 𝓗 S := .mk' (fun v j => f.onFactor 𝓖 𝓗 j (v j)) fun _ _ => funext fun _ => map_add ..

variable {𝓖 𝓗}

theorem exp_single (j ψ) : f.exp 𝓖 𝓗 (Pi.single j ψ) = Pi.single j (f.onFactor 𝓖 𝓗 j ψ) := funext (Pi.apply_single (f.onFactor 𝓖 𝓗 ·) (fun _ => map_zero _) j ψ)

theorem exp_exponent : (f.exp 𝓖 𝓗).comp (exponent 𝓖 𝓗 S₀) = (exponent 𝓖 𝓗 S).comp f.wide := AddMonoidHom.ext fun φ => funext fun
  | some true => rfl | some false => rfl | none => map_neg (f.onFactor 𝓖 𝓗 none) (0, φ.2)

theorem exists_all (T₀ : Core 𝓖 𝓗 S₀) (T : Core 𝓖 𝓗 S) (same : T₀.ground = T.ground) : ∃ c : ℝ, (T.count.all.comap (f.exp 𝓖 𝓗)).num = c • T₀.count.all.num := by
  obtain ⟨_, _, G, C₀⟩ := T₀
  obtain ⟨_, _, _, C⟩ := T
  cases same
  refine Compositum.exists_num_map (σ := .id _) C₀.𝓢 C.𝓢 ⟨id, fun _ _ => rfl, fun
    | some true => ⟨some true, _, _, maps_id _, fun _ => rfl, f.exp_single _⟩
    | some false => ⟨some false, _, _, maps_id _, fun _ => rfl, f.exp_single _⟩
    | none => ⟨none, _, _, f.maps, fun A => Host.ext _ ?_, f.exp_single _⟩⟩ C₀.dim C.dim (Nat.mul_pos two_pos (fieldRank_pos n))
  exact ((has 𝓖 𝓗 S₀.moderate S₀.imitates G.x G.y S₀.isUnits S₀.cauchy).incl_emb none A).trans ((toField_sqMap f.le G.B A).symm.trans
    ((has 𝓖 𝓗 S.moderate S.imitates G.x G.y S.isUnits S.cauchy).incl_emb none (sqMap f.le A)).symm)

theorem exists_num (T₀ : Core 𝓖 𝓗 S₀) (T : Core 𝓖 𝓗 S) (same : T₀.ground = T.ground) : ∃ c > (0 : ℝ), (T.count.numbers.comap f.wide).num = c • T₀.count.numbers.num := by
  obtain ⟨c, e⟩ := f.exists_all T₀ T same
  replace e : (T.count.numbers.comap f.wide).num = c • T₀.count.numbers.num := by
    rw [JointVariety.comap_comap, ← exp_exponent, ← JointVariety.comap_comap]; exact LinearMap.ext fun _ => LinearMap.congr_fun e _
  obtain ⟨⟨a, p, x⟩, b, q, y⟩ := And.intro T₀.count.restrict T.count.restrict
  obtain ⟨z, ne⟩ : ∃ z, 𝓖.numbers.num z ≠ 0 := ⟨_, (div_ne_zero_iff.1 (ne_zero_of_eq_one 𝓖.vol_cube)).1⟩
  rw [← show f.wide.comp (Host.Has.Count.old n) = Host.Has.Count.old n from AddMonoidHom.ext fun _ => by simp [wide], ← JointVariety.comap_comap T.count.numbers] at y
  have k : b * 𝓖.numbers.num z = c * (a * 𝓖.numbers.num z) :=
    (LinearMap.congr_fun y z).symm.trans ((LinearMap.congr_fun e _).trans (congrArg (c * ·) (LinearMap.congr_fun x z)))
  exact ⟨c, pos_of_mul_pos_left (q.trans_eq (mul_right_cancel₀ ne (k.trans (mul_assoc ..).symm))) p.le, e⟩

end FormsAsCovers.Summit.Total.Surface.Hom
