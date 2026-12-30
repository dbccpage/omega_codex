import Gln.GaussianModel.Varieties.WeilCohomology.Kunneth

noncomputable section
namespace GaussianVarieties.Weil.Super
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Function H

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E V W X Y : C} (T : Super E)

structure Presymmetry where
  act {X : C} : T.A X →ₗ[ℂ] T.A X
  scale : C → ℂ
  scale_ne (X : C) : scale X ≠ 0
  scale_tensor (X Y : C) : scale (X ⊗ Y) = scale X * scale Y
  chi_act {X : C} (x : T.A X) : T.chi (act x) = scale X * T.chi x
  act_box {X Y : C} (x y) : act (T.pull (fst X Y) x * T.pull (snd ..) y) = T.pull (fst ..) (act x) * T.pull (snd ..) (act y)
  act_m (i j : Bool) : act (T.m i j (fst E E) (snd ..)) = T.m i j (fst ..) (snd ..)
  act_exchange {V W X Y : C} (x) : act (T.pull (lift (fst V W ⊗ₘ fst X Y) (snd .. ⊗ₘ snd ..)) x) = T.pull (lift (fst .. ⊗ₘ fst ..) (snd .. ⊗ₘ snd ..)) (act x)

def graph (f : X ⟶ Y) : T.A (X ⊗ Y) := T.pull (lift (fst .. ≫ f) (snd ..)) (T.Δ Y)

variable {T}

theorem app_graph (f : X ⟶ Y) (y) : app (of (T.graph f)) y = H.pull f y := by simpa [app_apply, graph] using H.int_Δ (H.pull (snd ..) y) f
theorem int_graph (f : X ⟶ Y) (y) : T.int (T.graph f * T.pull (snd ..) y) = T.pull f y := by simp [graph, T.int_Δ]

theorem graph_tensor (f : V ⟶ X) (g : W ⟶ Y) :
    T.graph (f ⊗ₘ g) = T.pull (lift (fst .. ⊗ₘ fst ..) (snd .. ⊗ₘ snd ..)) (T.pull (fst ..) (T.graph f) * T.pull (snd ..) (T.graph g)) := by
  simp [graph, T.Δ_tensor]

instance : FiniteDimensional ℂ (T.A X) := .of_injective of.toLinearMap of_injective

theorem int_eq_zero {n : T.A (X ⊗ Y)} {u v}
    (h : ∀ W (x : W ⟶ X) (y p q), T.pull (lift x y) n * T.m false false p q = T.pull (lift x p) u * T.pull (lift y q) v) (b) :
    T.int (n * T.pull (snd ..) b) = 0 := by
  obtain ⟨c, e⟩ : ∃ c, ∀ W (x : W ⟶ X) p q, T.m false false p q * T.pull x (T.int (n * T.pull (snd ..) b)) = T.pull (lift x p) u * T.pull q c := by
    refine ⟨T.int (T.pull (lift (snd ..) (fst ..)) v * T.pull (snd ..) b), fun W x p q => ?_⟩
    simp [T.pull_int, ← T.int_mul, ← mul_assoc, ← h]; ring_nf
  generalize T.int _ = a at e
  have := congr(T.pull (lift (fst ..) (snd ..)) u * T.pull (snd X E) $(T.int_m true true c))
  suffices h : T.m false true (snd ..) (snd ..) * T.pull (fst ..) a = 0 by rw [← neg_eq_zero, ← T.int_m_self, h, map_zero]
  rw [T.pull_int, ← T.int_mul, map_zero, mul_zero] at this
  rw [← neg_neg (_ * _), ← T.int_m_self (_ * _), ← map_neg, ← this]
  simp only [map_mul, pull_m, T.pull_pull, lift_fst, lift_snd, comp_lift]
  rw [mul_left_comm (T.pull _ u), ← e, ← mul_assoc, ← mul_assoc, T.m_mul, T.m_swap false false, T.m_swap true true]; ring_nf

namespace Presymmetry
variable (z : T.Presymmetry) {f : X ⟶ Y}

def Keeps (f : X ⟶ Y) : Prop := ∀ y, z.act (T.pull f y) = T.pull f (z.act y)
def Scales (f : X ⟶ Y) : Prop := z.act (T.graph f) = z.scale Y • T.graph f

variable {z}

theorem Keeps.comp {g : Y ⟶ W} (a : z.Keeps f) (b : z.Keeps g) : z.Keeps (f ≫ g) := fun y => by rw [← T.pull_pull, a, b, T.pull_pull]

theorem Scales.tensor {g : V ⟶ W} (a : z.Scales f) (b : z.Scales g) : z.Scales (f ⊗ₘ g) := by
  rw [Scales, graph_tensor, z.act_exchange, z.act_box, a, b, map_smul, map_smul, smul_mul_smul_comm, map_smul, z.scale_tensor]

theorem exists_adjoint (y : T.A Y) : ∃ c, (∀ b, T.chi (z.act b * y) = T.chi (b * c)) ∧
    ∀ φ : T.A (X ⊗ Y), T.int (z.act φ * T.pull (snd ..) y) = z.act (T.int (φ * T.pull (snd ..) c)) := by
  obtain ⟨c, h⟩ := form_bijective.2 (T.chi ∘ₗ .mulRight ℂ y ∘ₗ z.act ∘ₗ even)
  replace h (b) : T.chi (z.act b * y) = T.chi (b * c.even) := by simpa [← (of_comm c b).eq, H.chi] using congr($h.symm (of b))
  refine ⟨_, h, fun φ => ?_⟩
  rw [← even_of φ]
  induction of φ using box_induction with
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | box a b =>
    have e := congr(z.act $(m_pair (H.pull (fst ..) a) (H.pull (snd ..) b) (fst _ (E ⊗ E)) false false (snd .. ≫ fst ..) (snd .. ≫ snd ..)))
    rw [mul_comm, ← pull_m, z.act_box] at e
    replace e := e.trans (.trans (by simp) (z.act_exchange (T.pull (fst ..) (odd (fst X E) false (snd ..) a) * T.pull (snd ..) (odd (fst Y E) false (snd ..) b))))
    rw [z.act_box, z.act_m] at e
    simp only [even_mul, even_pull, map_add, z.act_box, add_mul]
    rw [int_eq_zero (n := z.act _) fun W x y p q => by simpa using congr(T.pull (lift (lift x y) (lift p q)) $e),
      int_eq_zero (n := pair _ _) (u := odd (fst X E) false (snd ..) a) (v := odd (fst Y E) false (snd ..) b) (by simp [mul_comm _ (T.m ..), m_pair])]
    simp only [mul_assoc, ← map_mul, T.int_mul, T.int_snd, h]; simp

theorem Scales.dot (h : z.Scales (𝟙 X)) : Surjective (z.act (X := X)) ∧ ∀ x y : T.A X, T.chi (z.act x * z.act y) = z.scale X * T.chi (x * y) := by
  choose c a b using z.exists_adjoint (X := X) (Y := X)
  replace b (y) : z.act (c y) = z.scale X • y := by simpa [h.trans rfl, int_graph] using (b y (T.graph (𝟙 X))).symm
  have s : Surjective (z.act (X := X)) := fun y => ⟨(z.scale X)⁻¹ • c y, by simp [b, z.scale_ne]⟩
  exact ⟨s, fun x y => by simp [a, LinearMap.injective_iff_surjective.2 s ((b (z.act y)).trans (map_smul ..).symm)]⟩

theorem Scales.keeps (h : z.Scales f) (a : z.Scales (𝟙 X)) (b : z.Scales (𝟙 Y)) : z.Keeps f := fun y => of_injective <| ext_chi fun x => by
  have e (x y) : T.chi (T.graph f * (T.pull (fst ..) x * T.pull (snd ..) y)) = T.chi (x * T.pull f y) := by rw [← T.chi_int, mul_left_comm, T.int_mul, int_graph]
  simp only [← (of_comm x _).eq, H.chi, LinearMap.comp_apply, even_of_mul, mul_comm _ x.even]
  obtain ⟨x, k⟩ := a.dot.1 x.even
  have := (Scales.dot (z := z) (X := X ⊗ Y) (by simpa using a.tensor b)).2 (T.graph f) (T.pull (fst ..) x * T.pull (snd ..) y)
  rw [h, z.act_box, smul_mul_assoc, map_smul, e, e, z.scale_tensor, mul_comm (z.scale X), mul_assoc, ← a.dot.2] at this
  exact k ▸ (mul_left_cancel₀ (z.scale_ne Y) this).symm

end Presymmetry

variable (T) in
structure Symmetry extends T.Presymmetry where
  act_one {X : C} : act (1 : T.A X) = 1
  act_mul {X : C} (x y : T.A X) : act (x * y) = act x * act y
  act_conj {X : C} (x : T.A X) : act (T.conj x) = T.conj (act x)
  keeps_left (X Y : C) : toPresymmetry.Keeps (fst X Y ▷ E)
  keeps_right (X Y : C) : toPresymmetry.Keeps (snd X Y ▷ E)

namespace Symmetry
variable (z : T.Symmetry) (a b : T.H X)

theorem keeps_fst (X Y : C) : z.Keeps (fst X Y) := fun x => by simpa [z.act_one] using z.act_box (Y := Y) x 1
theorem keeps_snd (X Y : C) : z.Keeps (snd X Y) := fun x => by simpa [z.act_one] using z.act_box (X := X) 1 x

theorem act_m' (i j) : z.act (T.m i j (fst _ E ≫ snd X E) (snd ..)) = T.m i j (fst .. ≫ snd ..) (snd ..) := by
  simpa [z.act_m] using z.keeps_right X E (T.m i j (fst ..) (snd ..))

def lin : Module.End ℂ (T.H X) where
  toFun a := .mk (z.act a.even) (fun _ x i p => T.pull (lift x p) (z.act (odd (fst X E) i (snd ..) a))) (by simp) fun W x i j k p q r => by
    have : T.pull (fst _ E) (T.m i j (fst _ E ≫ snd X E) (snd ..)) * T.pull (fst .. ▷ E ≫ fst .. ▷ E) (odd (fst X E) k (snd ..) a) =
        T.m j k (fst .. ≫ snd ..) (snd ..) * T.pull (fst .. ≫ fst ..) (odd (fst X E) i (snd ..) a) := by simpa using m_odd ..
    have := congr(z.act $this)
    rw [z.act_mul, z.act_mul, z.keeps_fst, z.act_m', z.act_m', (z.keeps_left _ _).comp (z.keeps_left _ _), (z.keeps_fst _ _).comp (z.keeps_fst _ _)] at this
    simpa using congr(T.pull (lift (lift (lift x p) q) r) $this)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def onH : T.H X →ₐ[ℂ] T.H X := .ofLinearMap z.lin (by ext <;> simp [lin, z.act_one]) fun a b => by
  have : pair (z.lin a) (z.lin b) = z.act (pair a b) := pair_eq _ _ fun W x i j p q => by
    have : T.pull (fst ..) (odd (fst X E) i (snd ..) a) * T.pull (fst .. ▷ E) (odd (fst X E) j (snd ..) b) =
        T.m i j (fst _ E ≫ snd X E) (snd ..) * T.pull (fst .. ≫ fst ..) (pair a b) := by simp [m_pair]
    have := congr(z.act $this)
    rw [z.act_mul, z.act_mul, z.keeps_fst, z.act_m', z.keeps_left, (z.keeps_fst _ _).comp (z.keeps_fst _ _)] at this
    simpa [lin] using congr(T.pull (lift (lift x p) q) $this)
  ext
  · rw [even_mul, this]; simp [lin, even_mul, z.act_mul]
  · simp [lin, z.act_mul, z.keeps_fst X E _]

@[simp] theorem even_onH : (z.onH a).even = z.act a.even := rfl
theorem odd_onH (x : W ⟶ X) (i p) : odd x i p (z.onH a) = T.pull (lift x p) (z.act (odd (fst X E) i (snd ..) a)) := rfl
@[simp] theorem onH_of (x : T.A X) : z.onH (of x) = of (z.act x) := by ext <;> simp [odd_onH]
theorem onH_par : z.onH a.par = (z.onH a).par := by ext <;> simp [odd_onH]
theorem onH_conj : z.onH a.conj = (z.onH a).conj := by ext W x (_ | _) <;> simp [odd_onH, sg, z.act_conj]
theorem chi_onH : (z.onH a).chi = z.scale X * a.chi := z.chi_act _

theorem onH_pull {f : W ⟶ X} (h : z.Keeps f) (k : z.Keeps (f ▷ E)) : z.onH (H.pull f a) = H.pull f (z.onH a) :=
  H.ext (h _) fun _ x i p => by simpa [odd_onH] using congr(T.pull (lift x p) $(k (odd (fst ..) i (snd ..) a)))

theorem onH_id (h : ∀ X (x : T.A X), z.act x = x) : z.onH a = a := by ext <;> simp [odd_onH, h]

theorem onH_onH {y w : T.Symmetry} (h : ∀ X (x : T.A X), z.act (y.act x) = w.act x) : z.onH (y.onH a) = w.onH a := by ext <;> simp [odd_onH, h]

end Symmetry
end GaussianVarieties.Weil.Super
