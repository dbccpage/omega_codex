import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SubquotientsAndProducts
import Gln.GaussianModel.RationalPoints.Construction.Poincare.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf.IsProduct
open Lin.Sub
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] {ι κ U U₁ U₂ : Type} [Finite ι] [Finite κ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule S U₁] [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule S U₂]
  {K K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂]
  {F : FlatSheaf k U K} {F₁ : FlatSheaf k U₁ K₁} {F₂ : FlatSheaf k U₂ K₂} {f₁ : ShiftEquivariantMap U U₁} {f₂ : ShiftEquivariantMap U U₂} {l : Emb K₁ K} {r : Emb K₂ K}

variable (F₁ l) in
def factor : Class K where
  Mem X := ∃ Y, (∀ x, F₁.Fin x Y) ∧ l Y = X
  top := ⟨⊤, fun _ => Class.top _, l.map_top⟩
  inf := by rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨X ⊓ Y, fun _ => Class.inf _ (x _) (y _), by simp⟩
  map := by rintro ι κ _ _ f _ ⟨X, x, rfl⟩; exact ⟨X.map f, fun _ => Class.map _ (x _), by simp⟩
  comap := by rintro ι κ _ _ f _ ⟨X, x, rfl⟩; exact ⟨X.comap f, fun _ => Class.comap _ (x _), by simp⟩

variable (h : F.IsProduct F₁ F₂ f₁ f₂ l r)
include h

theorem independent_factors : F.Independent (factor F₁ l) (factor F₂ r) := by
  have := h.scalars_left; have := h.scalars_right
  refine ⟨⟨fun a => ⟨_, (F₁.fin_scalar · a), by simp⟩⟩, ⟨fun a => ⟨_, (F₂.fin_scalar · a), by simp⟩⟩, ?_⟩
  rintro ι κ _ _ _ _ _ _ x ⟨X', a', rfl⟩ ⟨X, a, rfl⟩ p ⟨Y', b', rfl⟩ ⟨Y, b, rfl⟩ q
  rw [Emb.le_iff] at p q
  rw [h.slopes (a' _) (a _) p (b' _) (b _) q, h.slopes_left ⟨a' _, a _, p⟩, h.symm.slopes_left ⟨b' _, b _, q⟩]

theorem comap_right {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] {s : ShiftEquivariantMap U' U₂} {f : ShiftEquivariantMap U U'} (e : ∀ x, f₂ x = s (f x)) :
    F.IsProduct F₁ (F₂.comap s) f₁ f l r :=
  { h with
    fin_right := fun {_ _ Y x} y => h.fin_right (e x ▸ y)
    slopes := fun {_ _ _ _ _ _ _ _ x} a b c d g i => (h.slopes a b c (e x ▸ d) (e x ▸ g) i).trans (by rw [e]; rfl) }

theorem rk_events (X : K₁.Sub Unit) (Y : K₂.Sub Unit) : rk (l X ⊓ r Y) = rk X * rk Y := by
  rw [← h.rk_tens, ← rk_reindex (Equiv.prodPUnit Unit)]; congr 1; ext; simp [Unique.forall_iff]

theorem excess_one_factor (X Y : K₁.Sub ι) (T : K₂.Sub κ) : exc ((l X).tens (r T)) ((l Y).tens (r T)) = exc X Y * rk T := by
  have : (l X).tens (r T) ⊓ (l Y).tens (r T) = (l (X ⊓ Y)).tens (r T) := by simp only [tens, Hom.map_inf, left_inf]; order
  rw [excess_eq_rank_sub_rank_inf₂, this, h.rk_tens, h.rk_tens, excess_eq_rank_sub_rank_inf₂, sub_mul]

theorem image_factor_le (θ : K₁.Map ι ι) (X : K₁.Sub ι) (T : K₂.Sub κ) :
    ((l.onMap θ).left κ).image ((l X).tens (r T)) ≤ (l (θ.image X)).tens (r T) := by
  let p : Mat ((ι ⊕ ι) × κ) (ι × κ) := .pull (Prod.map .inl id)
  have g {y} (m : y ∈ (l θ.graph).tens (r T)) (i j) : l.onMap θ (fun i => y (.inl i, j)) i = y (.inr i, j) :=
    congrFun (Lin.Map.mem_graph.1 (l.map_graph (f := θ) ▸ (mem_tens.1 m).1 j)) i
  have e : ((l θ.graph).tens (r T)).map p = (r T).right ι := by
    refine eq_of_le_of_rk_le (map_le_iff.2 fun y m => by simpa [p] using fun i => (mem_tens.1 m).2 (.inl i)) ?_
    rw [rk_map_eq, h.rk_tens]; · simp
    intro y m z
    have z i j : y (.inl i, j) = 0 := by simpa [p] using congrFun z (i, j)
    ext ⟨i | i, j⟩
    · exact z i j
    · simp [← g m, z, ← Pi.zero_def]
  refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_tens.2 ⟨fun j => ?_, fun i => ?_⟩)
  · rw [l.map_image, Lin.Map.left_apply]; exact Lin.Map.mem_image.2 ⟨_, (mem_tens.1 m).1 j, rfl⟩
  · obtain ⟨y, n, rfl⟩ := mem_map.1 (e.ge m.2)
    simpa [p, g n] using (mem_tens.1 n).2 (.inr i)

theorem neutral_graph {θ : K₁.Map ι ι} (n : ∀ x, F₁.Neutral x θ.graph) (x) : F.Neutral x ((l.onMap θ).left κ).graph :=
  Class.HasMap.left (P := F.Neutral x) (by simpa [Class.HasMap] using h.neutral_left (x := x) (n _))

theorem spec_tens {K' K₁' : Lin} [Ranked K'] [Ranked K₁'] {l' : Emb K₁' K'} {r' : Emb K₂ K'} {gr : Spec K K'} {gr₁ : Spec K₁ K₁'} {X : K₁.Sub ι} {T : K₂.Sub κ}
    (e : rk ((l' (gr₁ X)).tens (r' T)) = rk (gr₁ X) * rk T) (a : gr (l X) = l' (gr₁ X)) (b : gr (r T) = r' T) :
    gr ((l X).tens (r T)) = (l' (gr₁ X)).tens (r' T) :=
  eq_of_le_of_rk_le ((gr.inf_le ..).trans (by rw [gr.map_left, gr.map_right, a, b]; rfl)) (by rw [e, gr.rk_eq, h.rk_tens, gr₁.rk_eq])

end GaussianFoundations.Points.Construction.FlatSheaf.IsProduct
