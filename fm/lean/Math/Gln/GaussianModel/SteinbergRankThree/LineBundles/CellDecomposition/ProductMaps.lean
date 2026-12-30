import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.HalfSpacesTori

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum] [TatePeriod] {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

instance : LeafAction (Pt A B) (ProductGroup A B) := IsLamination.leafAction (H := Tr A B)

variable (A B) in
abbrev ProductLine : Type := Line (Pt A B) (ProductGroup A B) (Tr A B)

namespace Map

@[simps] def eval (c : A ⊕ B) : Map (Pt A B) (ProductGroup A B) (Tr A B) (LeafOf c) (GroupOf c) (BaseOf c) :=
  ⟨Pi.evalMonoidHom _ c, (· c), (· c), isFn_apply c, continuous_apply c, measurable_pi_apply c, fun _ _ => rfl, fun _ _ => rfl⟩

variable (B) in
@[simps] def x (a : A) : Map (Pt A B) (ProductGroup A B) (Tr A B) Hs Γ G :=
  ⟨⟨⟨(ProductGroup.x · a), rfl⟩, fun _ _ => rfl⟩, (·.x a), (·.x a), Pt.isFn_x a, Tr.continuous_x a, Tr.measurable_x a, fun _ _ => rfl, fun _ _ => rfl⟩

variable (A) in
@[simps] def y (b : B) : Map (Pt A B) (ProductGroup A B) (Tr A B) Clˣ Period Odometer :=
  ⟨⟨⟨(ProductGroup.y · b), rfl⟩, fun _ _ => rfl⟩, (·.y b), (·.y b), Pt.isFn_y b, Tr.continuous_y b, Tr.measurable_y b, fun _ _ => rfl, fun _ _ => rfl⟩

variable (A) in
@[simps] def mul (b c : B) : Map (Pt A B) (ProductGroup A B) (Tr A B) Clˣ Period Odometer where
  hom := (y A b).hom * (y A c).hom
  leaf z := z.y b * z.y c
  base g := g.y b + g.y c
  isFn := by
    have h b := Torus.isFn_iff.1 (Pt.isFn_y (A := A) (B := B) (𝕜 := ⊥) b)
    exact Torus.isFn_iff.2 ⟨(h b).1.mul (h c).1, by simpa using (h c).2.mul (h b).2⟩
  continuous := by fun_prop
  measurable := by fun_prop
  leaf_smul := by simp [Torus.smul_def, zpow_add, mul_mul_mul_comm]
  base_smul := by simp [Odometer.smul_def, add_add_add_comm]

@[simps -fullyApplied] def pull (a : A' → A) (b : B' → B) : Map (Pt A B) (ProductGroup A B) (Tr A B) (Pt A' B') (ProductGroup A' B') (Tr A' B') where
  hom := ⟨⟨fun γ => .mk (fun i => ProductGroup.x γ (a i)) fun i => ProductGroup.y γ (b i), ProductGroup.ext (fun _ => rfl) fun _ => rfl⟩, fun _ _ => ProductGroup.ext (fun _ => rfl) fun _ => rfl⟩
  leaf z := .mk (fun i => z.x (a i)) fun i => z.y (b i)
  base g := .mk (fun i => g.x (a i)) fun i => g.y (b i)
  isFn := Pt.isFn_mk (fun _ => Pt.isFn_x _) fun _ => Pt.isFn_y _
  continuous := continuous_pi fun | .inl _ => Tr.continuous_x _ | .inr _ => Tr.continuous_y _
  measurable := measurable_pi_iff.2 fun | .inl _ => Tr.measurable_x _ | .inr _ => Tr.measurable_y _
  leaf_smul _ _ := Pt.ext (fun _ => rfl) fun _ => rfl
  base_smul _ _ := Tr.ext (fun _ => rfl) fun _ => rfl

theorem sum_eval : ∑ c, (eval c).line ((polarOf c).line _) = (polar A B).line (Tr A B) := by
  ext <;> simp [Polarisation.pi, outer, Real.logb_prod, -Fintype.sum_sum_type, -Fintype.prod_sum_type]

theorem polar_line : (polar A B).line (Tr A B) = ∑ a, (x B a).line (Lam.polarisation.line G) + ∑ b, (y A b).line (Torus.polarisation.line Odometer) := by
  rw [← sum_eval, Fintype.sum_sum_type]; rfl

theorem tame_eval (c : A ⊕ B) : ((eval c).line ((polarOf c).line _)).Tame (polar A B) := by
  classical
  have n (c : A ⊕ B) := (eval c).nef (nef_line (polarOf c))
  refine ⟨⟨_, 1, .sum (s := Finset.univ.erase c) fun c _ => n c, fun γ z => ?_⟩, _, 0, n c, by simp⟩
  rw [← Line.factor_add, Finset.add_sum_erase _ (fun c => (eval c).line ((polarOf c).line _)) (Finset.mem_univ c), sum_eval, pow_one]; rfl

variable (B) in
theorem tame_x (a : A) : ((x B a).line (Lam.polarisation.line G)).Tame (polar A B) := tame_eval (.inl a)

variable (A) in
theorem tame_y (b : B) : ((y A b).line (Torus.polarisation.line Odometer)).Tame (polar A B) := tame_eval (.inr b)

theorem tame_pull (a : A' → A) (b : B' → B) : ((pull a b).line ((polar A' B').line _)).Tame (polar A B) := by
  simp only [polar_line, map_add, map_sum]
  exact (Line.tame _ _).add_mem (sum_mem fun i _ => tame_x B (a i)) (sum_mem fun i _ => tame_y A (b i))

end Map

end SteinbergRankThree.Bundles
