import Gln.GaussianModel.RationalPoints.Elliptic.Point

noncomputable section
namespace GaussianFoundations.Points
open Variety Submodule
variable {k : Type} [Field k] [Ground k] {ι X V : Type} [Finite ι] [Variety k X] [AddCommGroup V] [Module k V] {E : X → Submodule k (ι → k)}

theorem Subbundle.exists_formula (h : Subbundle E) : ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (j : β → Idx X) (g : Matrix (β × Fin 4) α k)
    (f : Matrix ι α k), ∀ (V : Type) [AddCommGroup V] [Module k V] (P : VPoint X V), P E =
      (P (fun _ => ⊤) ⊓ (familySum₂ fun b => P fun p => line (proj p (j b))).comap (actₗ V g)).map (actₗ V f) := by
  classical
  have := Fintype.ofFinite (Idx X)
  obtain ⟨N, n, f, s⟩ := h.exists_coordWord.exists
  let W := Idx X × Fin N → Fin 4
  let g := (Mat.pull fun a : ((Idx X × Fin N) × Fin n × W) × Fin 4 => (a.1.2.1, Function.update a.1.2.2 a.1.1 a.2)).toK k
  let F : Matrix ι (Fin n × W) k := .of fun i a => f a.1 i a.2
  refine ⟨_, _, inferInstance, inferInstance, (·.1.1), g, F, fun V _ _ P => ?_⟩
  have C := Subbundle.subbundle_familySum fun _ : Fin n => .span ⟨_, IsForm.coordWord (X := X) (n := N)⟩ coordWord_ne_zero
  have lines (b : (Idx X × Fin N) × Fin n × W) := (Morphism.proj b.1.1).pull .line
  rw [P.image_eq F C h fun p => ?_]
  · congr 1; ext x
    rw [P.mem_comap g (.subbundle_familySum lines) C fun p v => ?_, P.apply_dpi lines]
    · simp only [mem_inf, mem_comap, actₗ_apply, P.mem_top]
    unfold coordWord
    simp only [mem_piSubmodule, finprod_eq_prod_of_fintype, mem_span_prod fun l : Idx X × Fin N => coord_ne_zero (proj p l.1), g, act_toK, Mat.pull_app]
    exact ⟨fun h a => h a.2.1 a.1 a.2.2, fun h b l w => h (l, b, w)⟩
  have e (t : Fin n → k) : act F (fun a => t a.1 * coordWord p a.2) = ∑ b, t b • act (f b) (coordWord p) := by
    ext; simp [act_apply, F, W, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]
  ext v
  simp only [s, mem_span_range_iff_exists_fun, mem_map, mem_piSubmodule, mem_span_singleton, ← e, actₗ_apply]
  refine ⟨fun ⟨x, m, q⟩ => ?_, fun ⟨t, q⟩ => ⟨_, fun b => ⟨t b, rfl⟩, q⟩⟩
  choose t m using m
  exact ⟨t, by convert q with a; exact congrFun (m a.1) a.2⟩

theorem VPoint.ext_line {P Q : VPoint X V} (b : P.base = Q.base) (h : ∀ j, (P fun p => line (proj p j)) = Q fun p => line (proj p j)) : P = Q := by
  refine ext fun ι _ E hE => ?_
  obtain ⟨α, β, _, _, j, g, f, e⟩ := hE.exists_formula
  have top : P (fun _ => (⊤ : Submodule k (α → k))) = Q fun _ => ⊤ := by ext; simp [b]
  simp only [e, h, top]

end GaussianFoundations.Points
