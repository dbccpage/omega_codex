import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.StepCochainClass
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Locality

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam MeasureTheory Function Finset Curves

variable [Datum] [TatePeriod] {I : Type} [Fintype I] {f : RealForm} {r : I → ZMod 3}
variable {R : Type*} [Ring R] [Length R] {T : NefGradedModule (weights I) R} {B : (weights I).Vert →+ MultilinearMap ℤ (fun _ : Fin 6 => (weights I).Λ) ℝ} {i j : I}
  {a b : (weights I).nef} {ρ : ZMod 3}

variable (B i j) in
def linkedForm (u v w : verticalFunctions (Pt I (I × Fin 2)) (ProductGroup I (I × Fin 2)) (Tr I (I × Fin 2))) : ℝ :=
  B u ![(weights I).wt v, (weights I).wt w, .pencil i, (linked i j 0 0, 0), (linked i j 1 1, 0), .pencil j] -
    B u ![(weights I).wt v, (weights I).wt w, .pencil i, (linked i j 0 1, 0), (linked i j 1 0, 0), .pencil j]

variable (f i j) in
def signedSize (Q : NefGradedModule (weights I) R) : ℝ := ∑ s : ℤˣ, ∑ s' : ℤˣ, s * s' * ((f.factor s' j).next ((f.factor s i).next (.start _ R))).size Q

theorem signedSize_near (h : T.IsTop B) (t : T.Flat) (e : b - a = (weights I).wt (weights I).unit) (o : r j + ρ = r i)
    (A : ∀ δ : verticalFunctions .., 0 ≤ δ → (∀ x ∈ graphs r i j, δ.1 x.1 x.2 = 0) → B δ = 0) (f) :
    ∃ C, ∀ᶠ θ in nhdsWithin 0 (.Ioi 0), ∀ S : Step f θ, let q := S.jointVerticalFunction S ρ (.x (I × Fin 2) i) (.x _ j)
      |signedSize f i j (T.quot a b) - 18 * ∑ u, ∑ v, ∑ w, S.mul S u v w * linkedForm B i j (q u) (q v) (q w)| ≤ C * θ := by
  obtain ⟨N, p, n⟩ := IsColour.exists_le (stairs Unit (Fin 2))
    (c := fun (_ : Tr Unit (Fin 2)) u => ∑ v ∈ (stairs _ _).star u, ∑ w ∈ (stairs _ _).star u, |ProductVertex.area 0 1 u v w|)
    ⟨by simp [Mesh.sum_star_smul, ProductVertex.area], fun _ => .const _⟩
  choose K k using fun s s' => h.number t (f.factor s i) (f.factor s' j) e
  refine ⟨∑ s, ∑ s', K s s' * N, Filter.mem_of_superset (Ioo_mem_nhdsGT (one_div_pos.2 p)) fun θ m S => ?_⟩
  intro q
  have := Nonempty.intro (S.data Classical.ofNonempty Classical.ofNonempty)
  obtain ⟨U, c, u, -⟩ := ((S.isColour_data.side i).prod (S.isColour_data.side j)).exists_tiling (turned _ r) fun _ => .of_forall fun _ => trivial
  have u₁ (g v) : side S.data i g v = (c (U.col g v)).1 := congrArg Prod.fst (u g v)
  have u₂ (g v) : side S.data j g v = (c (U.col g v)).2 := congrArg Prod.snd (u g v)
  let F := h.form (.pencil i) (.pencil j)
  rw [show 18 * ∑ u, ∑ v, ∑ w, S.mul S u v w * linkedForm B i j (q u) (q v) (q w) = _ from (S.exchange (F := F) (h.isLocal _ _ A) o u₁ u₂).symm]
  simp only [← sum_signs f.design (F.map _) ((power I).pull i) ((power I).pull j)]
  rw [sum_comm, signedSize, ← sum_sub_distrib, sum_mul]; refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => ?_)
  rw [sum_comm, ← sum_sub_distrib, sum_mul]; refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s' _ => ?_)
  have o (s : ℤˣ) : |(s : ℝ)| = 1 := by obtain rfl | rfl := Int.units_eq_one_or s <;> simp
  have e {x : ℝ} {y z : Fin U.n → ℝ} (l : |x - ∑ u, y u| ≤ K s s' * (θ * N)) (e : ∀ u, y u = z u) : |s * s' * x - ∑ u, s * s' * z u| ≤ K s s' * N * θ := by
    simp only [← e, ← mul_sum, ← mul_sub, abs_mul, o]; linarith
  have l := k s s' (θ * N) ⟨(mul_pos m.1 p).le, (le_div_iff₀ p).1 m.2.le⟩ _ (cell (turned _ r) U) _ _ (fun u => ⟨U.hat_nonneg _ u,
    S.factor_near (e := (c · |>.1)) (n Classical.ofNonempty) m.1.le u₁ s u, S.factor_near (e := (c · |>.2)) (n Classical.ofNonempty) m.1.le u₂ s' u⟩)
    (by ext; simp [cell])
  have a (a b c d e f : (weights I).Λ) : Fin.append ![a, b, c] ![d, e, f] = ![a, b, c, d, e, f] := funext fun k => by fin_cases k <;> rfl
  exact e l fun u => sum_congr rfl fun t _ => sum_congr rfl fun t' _ => congrArg _ ((congrArg _ (a ..)).trans (h.form_map ..).symm)

variable {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H]

theorem signedSize_le (h : T.IsTop B) (t : T.Flat) (e : b - a = (weights I).wt (weights I).unit) (n : j ≠ i)
    (A : ∀ δ : verticalFunctions .., 0 ≤ δ → (∀ (γ : GL (Fin 3) ℚ_[ℓ]) (g z), γ.1.det.valuation = ρ → γ • Pt.x z i = Pt.x z j → δ.1 g z = 0) → B δ = 0)
    {x : I → Map P Δ H Hs Γ G} {p A₂ B₂ c u η} (g : IsTopForm p A₂ B₂) (tame : ((x i).line (polarisation.line G)).Tame p) (o : 0 ≤ η)
    (k : OnGraphs f (x i) (x j) ρ A₂ u η) (π : Map (Pt I (I × Fin 2)) (ProductGroup I (I × Fin 2)) (Tr I (I × Fin 2)) P Δ H)
    (base : ∀ i g, (x i).base (π.base g) = g.x i) (leaf : ∀ i z, (x i).leaf (π.leaf z) = z.x i) (mul : ∀ u v w : verticalFunctions P Δ H,
      linkedForm B i j ⟨_, π.isVertical u.2⟩ ⟨_, π.isVertical v.2⟩ ⟨_, π.isVertical w.2⟩ = c * B₂ u (vert Δ v) (vert Δ w))
    (s : IsSteinberg f.φ) (l : ∀ h s, |f.φ h s| ≤ 1) : let m := B₂ 1 ((x i).line (polarisation.line G)) ((x i).line (polarisation.line G))
    |cornerDegree * signedSize f i j (T.quot a b) - 108 * c * m * ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob| ≤ 108 * |c| * cornerBound * m * η := by
  classical
  intro m
  obtain ⟨C, v⟩ := signedSize_near (r := Pi.single i ρ) (ρ := ρ) (i := i) (j := j) h t e (by simp [n])
    (fun δ p z => A δ p fun γ g x t e => z (g, x) ⟨γ, by simp [n, t], e⟩) f
  refine ge_of_tendsto (x := nhdsWithin 0 (.Ioi 0)) (f := fun θ => |cornerDegree| * (C * θ) + |18 * c| * (6 * (cornerBound * m * (3 * θ + η))))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp; ring)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [v, Ioo_mem_nhdsGT one_pos] with θ v z
  obtain ⟨S⟩ := nonempty_step f z.1
  have q (a) : S.jointVerticalFunction S ρ (.x (I × Fin 2) i) (.x _ j) a = ⟨_, π.isVertical (S.jointVerticalFunction S ρ (x i) (x j) a).2⟩ := by ext; simp [Step.jointVerticalFunction, base, leaf]
  specialize v S
  simp only [q, mul, mul_left_comm _ c, ← mul_sum] at v
  grw [← v, ← corners_near g tame s l o k ⟨z.1.le, z.2.le⟩ S, ← abs_mul, ← abs_mul, ← abs_add_le]
  exact (congrArg _ (by simp only [m]; ring)).le

end SteinbergRankThree.Bundles.Number
