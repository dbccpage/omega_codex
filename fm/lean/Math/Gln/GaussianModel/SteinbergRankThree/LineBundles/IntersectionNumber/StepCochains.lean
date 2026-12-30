import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.RotatedMesh
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Colourings

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Half.Vertex Lam Set MeasureTheory Function

theorem isStep_floor {H : Type} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] {f : H → ℝ} (c : Continuous f) :
    IsStep fun g => ⌊f g⌋ := fun C k => by
  classical
  obtain ⟨a, x⟩ := (k.image c).bddBelow
  obtain ⟨b, y⟩ := (k.image c).bddAbove
  refine ⟨(Finset.Icc ⌊a⌋ ⌊b⌋).image fun n => {g | ⌊f g⌋ = n}, ?_⟩
  simp only [Finset.forall_mem_image, Finset.mem_Icc]
  exact ⟨fun n _ => c.measurable.floor (.singleton n), fun g m _ _ h => ((h ⟨Int.floor_mono (x ⟨g, m, rfl⟩), Int.floor_mono (y ⟨g, m, rfl⟩)⟩).1 rfl).symm⟩

variable [Datum]

structure Step (f : RealForm) (θ : ℝ) where
  F : G → Vertex → Vertex → Vertex → ℝ
  isKernel : IsKernel Γ F
  swap (g u v w) : F g v u w = -F g u v w
  rotate (g u v w) : F g v w u = F g u v w
  near (g u v w) : |f.area g u v w - F g u v w| ≤ θ
  T : Tiling Γ G Vertex
  value : Fin T.n → Fin T.n → Fin T.n → ℝ
  eq (g u v w) : building.Adj u v → building.Adj u w → value (T.col g u) (T.col g v) (T.col g w) = F g u v w

variable {f f' : RealForm} {θ : ℝ}

theorem nonempty_step (f : RealForm) (p : 0 < θ) : Nonempty (Step f θ) := by
  let F (g u v w) := θ * (⌊f.area g u v w / θ⌋ - ⌊-f.area g u v w / θ⌋) / 2
  have k : IsKernel Γ F := ⟨by simp [F], fun v => (isStep_floor ((f.continuous_area ..).div_const θ)).map₂
    (isStep_floor ((f.continuous_area ..).neg.div_const θ)) fun a b : ℤ => θ * (a - b) / 2⟩
  obtain ⟨T, e, -, h⟩ := k.exists_colouring building
  refine ⟨F, k, fun g u v w => ?_, fun g u v w => ?_, fun g u v w => ?_, T, e, h⟩
  · simp only [F, RealForm.area, cochain_swap (f.harmonic _) u v w, neg_neg]; ring
  · simp only [F, RealForm.area, cochain_rotate (f.harmonic _) u v w]
  have a x := And.intro (Int.sub_floor_div_mul_nonneg x p) (Int.sub_floor_div_mul_lt x p)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (a (f.area g u v w)) (a (-f.area g u v w))
  simp only [F, abs_le]; constructor <;> linarith

theorem abs_area_le (b : ∀ h s, |f.φ h s| ≤ 1) (g u v w) : |f.area g u v w| ≤ 1 := by rw [RealForm.area, cochain]; split_ifs <;> simp [b]

namespace Step

variable (S : Step f θ) (S' : Step f' θ) (ρ : ZMod 3)

abbrev Pair := Fin S.T.n × Fin S'.T.n × Fin 3

def colour (g g' : G) (v v' : Vertex) : S.Pair S' := (S.T.col g v, S'.T.col g' v', typeOf v)

def mul (a b c : S.Pair S') : ℝ := if [a.2.2, b.2.2, c.2.2].Nodup then S.value a.1 b.1 c.1 * S'.value a.2.1 b.2.1 c.2.1 else 0

theorem mul_colour {z z' u v w u' v' w'} (a : 0 < hat u z ∧ 0 < hat v z ∧ 0 < hat w z) (b : 0 < hat u' z' ∧ 0 < hat v' z' ∧ 0 < hat w' z') (g g') :
    S.mul S' (S.colour S' g g' u u') (S.colour S' g g' v v') (S.colour S' g g' w w') = S.F g u v w * S'.F g' u' v' w' := by
  simp only [mul, colour, S.eq g u v w ⟨z, a.1, a.2.1⟩ ⟨z, a.1, a.2.2⟩, S'.eq g' u' v' w' ⟨z', b.1, b.2.1⟩ ⟨z', b.1, b.2.2⟩]
  refine ite_eq_left_iff.2 fun n => (mul_eq_zero_of_left ?_ _).symm
  have i := ((isSimplex_iff_hat (S := {v | 0 < hat v z})).2 ⟨z, fun _ => id⟩).injOn_type
  have o (u v) : S.F g u u v = 0 := by linarith [S.swap g u u v]
  obtain e | e | e : typeOf u = typeOf v ∨ typeOf u = typeOf w ∨ typeOf v = typeOf w := by contrapose! n; simp [n]
  · rw [i a.1 a.2.1 e, o]
  · rw [i a.1 a.2.2 e, S.rotate, o]
  · rw [i a.2.1 a.2.2 e, ← S.rotate, o]

def joint (a : S.Pair S') (g g' : G) (z z' : Hs) : ℝ := colourHat (fun v => (S.T.col g v, typeOf v)) (a.1, a.2.2) z ⊓
  colourHat (V := _ × Fin 3) (fun v => (S'.T.col g' v, (v.type - ρ : ZMod 3))) a.2 z'

theorem joint_eq {γ : GL (Fin 3) ℚ_[ℓ]} (t : γ.1.det.valuation = ρ) (a g g' z) :
    S.joint S' ρ a g g' z (γ • z) = colourHat (fun v => S.colour S' g g' v (γ • v)) a z := by
  have e (v : Vertex) : (γ • v).type - ρ = v.type := by simp [type_smul, t]
  rw [joint, colourHat_smul, colourHat_inf a.2.2 (fun _ => congrArg Prod.snd) fun v h => (e v).symm.trans (congrArg Prod.snd h)]
  simp only [colourHat, colour, e]; congr! 2; exact if_congr (by simp only [Prod.ext_iff, typeOf]; tauto) rfl rfl

variable {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] (x x' : Map P Δ H Hs Γ G)

def jointVerticalFunction (a : S.Pair S') : verticalFunctions P Δ H := ⟨fun g z => S.joint S' ρ a (x.base g) (x'.base g) (x.leaf z) (x'.leaf z), by
  have v (T : Tiling Γ G Vertex) (t : ZMod 3 → Fin 3) (j) : IsVertical Γ fun g => colourHat (fun v => (T.col g v, t v.type)) j := by
    have c : IsColour Γ fun g v => (T.col g v, t v.type) := (isColour_col T).prod ⟨by simp, fun _ => .const _⟩
    convert isVertical_val (c.hat building j) using 2; ext; simp only [IsColour.hat, colourHat, interp_building]; congr!
  exact (x.isVertical (v S.T id _)).inf (x'.isVertical (v S'.T (fun t => (t - ρ : ZMod 3)) _))⟩

end Step

variable {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H]
  {x x' : Map P Δ H Hs Γ G} {ρ : ZMod 3}

variable (f x x' ρ) in
def OnGraphs (A : Set (H × P)) (u : Gt) (η : ℝ) : Prop := ∀ q ∈ A, ∃ δ : Dˣ, (unitMat δ).1.det.valuation = ρ ∧ unitMat δ • x.leaf q.2 = x'.leaf q.2 ∧
  ∀ y, |cochainMul f.φ f.φ (Lam.shift (x.base q.1) (x'.base q.1) δ) y - cochainMul f.φ f.φ u y| ≤ η

theorem corners_near {p A B u η} (h : IsTopForm p A B) (tame : (x.line (polarisation.line G)).Tame p) (a : IsSteinberg f.φ) (b : ∀ h s, |f.φ h s| ≤ 1)
    (n : 0 ≤ η) (k : OnGraphs f x x' ρ A u η) (t : θ ∈ Icc 0 1) (S : Step f θ) :
    letI m := B 1 (x.line (polarisation.line G)) (x.line (polarisation.line G))
    |cornerDegree * ∑ u, ∑ v, ∑ w, S.mul S u v w * B (S.jointVerticalFunction S ρ x x' u) (vert Δ (S.jointVerticalFunction S ρ x x' v)) (vert Δ (S.jointVerticalFunction S ρ x x' w)) -
      6 * (m * ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob)| ≤ 6 * (cornerBound * m * (3 * θ + η)) := by
  have := h.sum_colours tame ((a.continuous_mul a).uncurry_left u) (a.periodic a u) (a.corner_congr a u) (V := S.Pair S) (·.2.2) (S.jointVerticalFunction S ρ x x' ·)
    (fun J => S.mul S (J 0) (J 1) (J 2)) (fun _ => ⟨isVertical_val _, fun _ _ => le_inf (colourHat_nonneg ..) (colourHat_nonneg ..)⟩)
    (fun J n => List.nodup_ofFn.1 (ite_ne_right_iff.1 n).1) (ε := 3 * θ + η) (by linarith [t.1]) ?_
  · have e {n} (F : (Fin (n + 1) → S.Pair S) → ℝ) : ∑ J, F J = ∑ u, ∑ J, F (Matrix.vecCons u J) := by
      rw [← (Fin.consEquiv fun _ => S.Pair S).sum_comp, Fintype.sum_prod_type]; rfl
    simp only [e, Fintype.sum_subsingleton _ (![] : Fin 0 → S.Pair S)] at this; exact this
  intro q m
  obtain ⟨δ, r, e, l⟩ := k q m
  refine ⟨fun v => S.colour S (x.base q.1) (x'.base q.1) v (unitMat δ • v), fun _ => rfl, fun j => by rw [← S.joint_eq S ρ r, e]; rfl, fun s π => ?_⟩
  obtain ⟨z, o⟩ := isSimplex_iff_hat.1 ⟨s.toGL, subset_rfl⟩
  rw [forall_mem_range] at o
  refine (abs_sub_le ..).trans (add_le_add ?_ (l _))
  rw [← a.cochain_mul a _ _ δ s π]
  simp only [comp_apply]
  rw [S.mul_colour S (z := z) (z' := unitMat δ • z) (by simp only [o, and_self]) (by simp only [hat_smul, o, and_self])]
  have {u v u' v' : ℝ} (a : |u| ≤ 1) (b : |u'| ≤ 1) (c : |u - v| ≤ θ) (d : |u' - v'| ≤ θ) : |v * v' - u * u'| ≤ 3 * θ := by
    have := t.1
    rw [show v * v' - u * u' = (u - v) * (u' - v') - u * (u' - v') - u' * (u - v) by ring]
    grw [abs_sub, abs_sub, abs_mul, abs_mul, abs_mul, a, b, c, d]; nlinarith [t.2]
  exact this (abs_area_le b ..) (abs_area_le b ..) (S.near ..) (S.near ..)

end SteinbergRankThree.Bundles.Number
