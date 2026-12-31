import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.StepCochains
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam MeasureTheory Function Finset Curves

variable [Datum]

section

variable {P Γ H V : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H] [MulAction Γ V]
  (M : Mesh P Γ V) (T : Tiling Γ H V) (K : H → V → V → V → ℝ)

def gather (g : H) (u : V) (a b : Fin T.n) : ℝ := ∑ v ∈ M.star u with T.col g v = a, ∑ w ∈ M.star u with T.col g w = b, K g u v w

theorem sum_gather (g u) (β : Fin T.n → Fin T.n → ℝ) :
    ∑ a, ∑ b, gather M T K g u a b * β a b = ∑ v ∈ M.star u, ∑ w ∈ M.star u, K g u v w * β (T.col g v) (T.col g w) := by
  simp only [gather, sum_mul]; simp only [sum_filter]; simp [sum_comm (s := (univ : Finset (Fin T.n))) (t := M.star u)]

variable {M T K}

theorem gather_col (c : T.IsColouring M) {z u v w} (a : 0 < M.hat u z) (b : 0 < M.hat v z) (d : 0 < M.hat w z) (g) :
    gather M T K g u (T.col g v) (T.col g w) = K g u v w := by
  have {v} (b : 0 < M.hat v z) : (M.star u).filter (T.col g · = T.col g v) = {v} :=
    have m := M.mem_star.2 ⟨z, a, b⟩
    eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨m, rfl⟩, fun _ h => c g u (mem_filter.1 h).1 m (mem_filter.1 h).2⟩
  simp [gather, this b, this d]

variable (M T) in
theorem IsKernel.gather (h : IsKernel Γ K) : IsColour Γ (gather M T K) := by
  refine ⟨fun γ g u => ?_, fun u => ?_⟩
  · have e (v w) : K (γ • g) (γ • u) (γ • v) (γ • w) = K g u v w := h.smul γ g (u, v, w)
    ext; simp only [Number.gather, sum_filter, M.sum_star_smul, T.col_smul, e]
  convert (IsStep.pi fun v : M.star u => T.step v).map₂ (IsStep.pi fun v : M.star u × M.star u => h.step (u, v.1, v.2))
    fun c k a b => ∑ v, if c v = a then ∑ w, if c w = b then k (v, w) else 0 else 0
  simp only [Number.gather, sum_filter, ← (M.star u).sum_coe_sort]

theorem IsColour.exists_le [IsLamination P Γ H] (M : Mesh P Γ V) {c : H → V → ℝ} (h : IsColour Γ c) : ∃ N > 0, ∀ g v, c g v ≤ N := by
  obtain ⟨T, e, k, -⟩ := h.exists_tiling M fun _ => .of_forall fun _ => trivial
  obtain ⟨N, l⟩ := Finite.exists_le e
  exact ⟨N ⊔ 1, by simp, by simp [k, l]⟩

theorem sum_line {p} (D : Design M p K) (B : Line.tame H p →+ Line.tame H p →+ ℝ) (k : Fin D.T.n → Fin D.T.n → ℝ) :
    ∑ t : _ × _, (∑ a, ∑ b, k a b * (D.sign a t.1 * D.sign b t.2)) * B (D.line t.1) (D.line t.2) = ∑ a, ∑ b, k a b * B (D.hat a) (D.hat b) := by
  simp only [sum_mul]
  refine sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b _ => ?_))
  rw [← B.flip_apply, ← D.sum_sign]
  simp only [B.flip_apply, ← D.sum_sign (B _), Fintype.sum_prod_type, mul_sum, mul_assoc]

def coefOf {p} (D : Design M p K) (s : ℤˣ) (k : Fin D.T.n → Fin D.T.n → ℝ) (t : Option (Fin D.T.n) × Option (Fin D.T.n)) : ℝ :=
  s * ∑ a, ∑ b, k a b * (D.sign a t.1 * D.sign b t.2) + D.big

theorem sum_signs {p} (D : Design M p K) {Λ : Type*} [AddCommGroup Λ] (B : Λ →+ Λ →+ Λ →+ Λ →+ ℝ) (x y : Line.tame H p →+ Λ) (k k') :
    ∑ s : ℤˣ, ∑ s' : ℤˣ, s * s' * ∑ t, ∑ t', coefOf D s k t * coefOf D s' k' t' * B (x (D.line t.1)) (x (D.line t.2)) (y (D.line t'.1)) (y (D.line t'.2)) =
      ∑ v, ∑ w, ∑ s, ∑ t, 4 * k v w * k' s t * B (x (D.hat v)) (x (D.hat w)) (y (D.hat s)) (y (D.hat t)) := by
  let raw (k : Fin D.T.n → Fin D.T.n → ℝ) (t : _ × _) := ∑ a, ∑ b, k a b * (D.sign a t.1 * D.sign b t.2)
  trans 4 * ∑ t, raw k t * ∑ t', raw k' t' * B (x (D.line t.1)) (x (D.line t.2)) (y (D.line t'.1)) (y (D.line t'.2))
  · have e (s k t) : coefOf D s k t = s * raw k t + D.big := rfl
    simp only [UnitsInt.univ, sum_pair (show (1 : ℤˣ) ≠ -1 by decide), e, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by push_cast; ring
  have l (v w) : ∑ t, raw k' t * B v w (y (D.line t.1)) (y (D.line t.2)) = ∑ s, ∑ t, k' s t * B v w (y (D.hat s)) (y (D.hat t)) :=
    sum_line D (((B v w).comp y).compl₂ y) _
  simp only [l]
  refine (congrArg _ (sum_line D (.mk' (fun v => .mk' (fun w => ∑ s, ∑ t, k' s t * B (x v) (x w) (y (D.hat s)) (y (D.hat t)))
    fun _ _ => by simp [mul_add, sum_add_distrib]) fun _ _ => by ext; simp [mul_add, sum_add_distrib]) k)).trans ?_
  simp only [AddMonoidHom.mk'_apply, mul_sum, mul_assoc]

end

variable [TatePeriod] {I α : Type} [Fintype I] {f : RealForm} {θ N : ℝ} {r : I → ZMod 3}

instance {B} : Nonempty (Tr I B) := ⟨.mk 1 0⟩
instance {B} : Nonempty (ProductVertex I B) := ⟨.mk (fun _ => .origin) 0⟩

abbrev side (c : Tr Unit (Fin 2) → ProductVertex Unit (Fin 2) → α) (i : I) (g : Tr I (I × Fin 2)) (v : ProductVertex I (I × Fin 2)) : α :=
  c (((power I).map i).base g) (ProductVertex.pull (fun _ => i) (i, ·) v)

theorem IsColour.side {c : Tr Unit (Fin 2) → ProductVertex Unit (Fin 2) → α} (h : IsColour (ProductGroup Unit (Fin 2)) c) (i : I) : IsColour (ProductGroup I (I × Fin 2)) (side c i) :=
  ⟨fun γ g v => .trans (congrArg₂ c (Map.base_smul ..) (by apply ProductVertex.ext <;> intro <;> rfl)) (h.smul (((power I).map i).hom γ) ..),
    fun _ => (h.step _).comp (Map.continuous _) (Map.measurable _)⟩

namespace Step

variable (S : Step f θ)

def kernel (g : Tr Unit (Fin 2)) (u v w : ProductVertex Unit (Fin 2)) : ℝ := S.F (g.x ()) (u.x ()) (v.x ()) (w.x ()) * ProductVertex.area 0 1 u v w

omit [TatePeriod] in
theorem isKernel_x (B) [Fintype B] (i : I) : IsKernel (ProductGroup I B) fun (g : Tr I B) (u v w : ProductVertex I B) => S.F (g.x i) (u.x i) (v.x i) (w.x i) :=
  ⟨fun γ g v => S.isKernel.smul (γ.x i) (g.x i) (v.1.x i, v.2.1.x i, v.2.2.x i),
    fun v => (S.isKernel.step (v.1.x i, v.2.1.x i, v.2.2.x i)).comp (Tr.continuous_x i) (Tr.measurable_x i)⟩

def data (g : Tr Unit (Fin 2)) (u : ProductVertex Unit (Fin 2)) := (f.design.T'.col g u, gather (stairs _ _) f.design.T S.kernel g u)

theorem isColour_data : IsColour (ProductGroup Unit (Fin 2)) S.data :=
  have k : IsKernel (ProductGroup Unit (Fin 2)) fun _ : Tr Unit (Fin 2) => ProductVertex.area (A := Unit) (0 : Fin 2) 1 := ⟨by simp [ProductVertex.area], fun _ => .const _⟩
  (isColour_col _).prod (IsKernel.gather _ _ (((S.isKernel_x _ ()).prod k).map fun x => x.1 * x.2))

theorem factor_near (n : ∀ u, ∑ v ∈ (stairs Unit (Fin 2)).star u, ∑ w ∈ (stairs _ _).star u, |ProductVertex.area 0 1 u v w| ≤ N) (p : 0 ≤ θ) {i : I}
    {T : Tiling _ _ _} {e : Fin T.n → _} (h : ∀ g v, side S.data i g v = e (T.col g v)) (s : ℤˣ) (u) :
    (f.factor s i).Near (θ * N) (cell (turned _ r) T u) (coefOf f.design s (e u).2) := by
  let U := {x : _ × _ | S.data x.1 x.2 = e u}
  have m : MeasurableSet[cells (ProductGroup Unit (Fin 2)) _ _] U := by
    lamination_instances (Pt Unit (Fin 2)) (ProductGroup Unit (Fin 2)) (Tr Unit (Fin 2))
    exact ⟨fun v => (S.isColour_data.step v).measurableSet {e u}, by simp [U, S.isColour_data.smul]⟩
  refine ⟨U, (e u).1, 1, m, fun _ h => congrArg Prod.fst h, ?_, fun x (k : _ = _) t => ?_⟩
  · rw [one_nsmul]; intro g z
    change (turned _ r).interp _ z ≤ ((stairs _ _).cell U).1 _ _
    rw [Mesh.cell_val _ m]
    refine le_of_le_of_eq (Mesh.interp_le _ fun v _ => ?_) (((covers_factor r i (i, ·)).interp _ z).trans (by rw [Nat.cast_one, one_mul]; rfl))
    split_ifs with c
    exacts [(Set.indicator_of_mem (s := U) ((h g v).trans (congrArg e c)) 1).ge, Set.indicator_nonneg (by simp) _]
  change |∑ v ∈ _, ∑ w ∈ _, s * f.kernel x.1 x.2 v w * (f.design.sign (f.design.T.col x.1 v) t.1 * f.design.sign (f.design.T.col x.1 w) t.2) + f.design.big - _| ≤ _
  have l (a t) : |f.design.sign a t| ≤ 1 := by cases t <;> simp [Design.sign, apply_ite abs, ite_le_one]
  have o : |(s : ℝ)| = 1 := by obtain rfl | rfl := Int.units_eq_one_or s <;> simp
  simp only [coefOf, ← k, data, sum_gather, add_sub_add_right_eq_sub]
  grw [← n x.2]; simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w _ => ?_))
  rw [mul_assoc, ← mul_sub, ← sub_mul, RealForm.kernel, kernel, ← sub_mul]
  simp only [abs_mul, o]; grw [l, l, S.near]; simp

theorem isColour_colour (i j : I) :
    IsColour (ProductGroup I (I × Fin 2)) fun (g : Tr I (I × Fin 2)) (v : ProductVertex I (I × Fin 2)) => S.colour S (g.x i) (g.x j) (v.x i) (v.x j) :=
  have c (i : I) : IsColour (ProductGroup I (I × Fin 2)) fun (g : Tr I (I × Fin 2)) (v : ProductVertex I (I × Fin 2)) => S.T.col (g.x i) (v.x i) :=
    ⟨by simp, fun _ => (S.T.step _).comp (Tr.continuous_x i) (Tr.measurable_x i)⟩
  (c i).prod ((c j).prod ⟨fun _ _ _ => type_smul_vertex .., fun _ => .const _⟩)

theorem exchange {F : Form (weights I).wt} {ι} {i j : I} {ρ} (L : F.IsLocal (p := polar I (I × Fin 2)) ι (graphs r i j)) (o : r j + ρ = r i)
    {U : Tiling _ _ _} {c : Fin U.n → _ × _} (u₁ : ∀ g v, side S.data i g v = (c (U.col g v)).1) (u₂ : ∀ g v, side S.data j g v = (c (U.col g v)).2) :
    letI x (i v) := (power I).pull i (f.design.hat v)
    letI q := S.jointVerticalFunction S ρ (.x (I × Fin 2) i) (.x _ j)
    letI y (u v w a b) := F.map (q u) ((weights I).wt (q v)) ((weights I).wt (q w)) (ι (linked i j 0 a)) (ι (linked i j 1 b))
    ∑ u, ∑ v, ∑ w, ∑ s, ∑ t, 4 * (c u).1.2 v w * (c u).2.2 s t * F.map (cell (turned _ r) U u) (x i v) (x i w) (x j s) (x j t) =
      18 * ∑ u, ∑ v, ∑ w, S.mul S u v w * (y u v w 0 1 - y u v w 1 0) := by
  let D := f.design
  let q := S.jointVerticalFunction S ρ (.x (I × Fin 2) i) (.x _ j)
  have ar := isAreaOn r i j S.swap S.rotate
  have E := L.exchange (isCoordinates r i j) (S.isKernel_x _ i) (S.isKernel_x _ j) ar.1 ar.2 (isColour_col U) ((isColour_col D.T).side i)
    ((isColour_col D.T).side j) (S.isColour_colour i j) (k := fun u v w => 4 * (c u).1.2 v w) (k' := fun u => (c u).2.2) (l := S.mul S)
    (fun g z u v w a b d => by
      have k := covers_factor r i (i, ·)
      simp only [← u₁]; refine (congrArg _ (gather_col D.colouring (k.pos a) (k.pos b) (k.pos d) _)).trans ?_
      simp [Step.kernel, ProductVertex.area, areaOf, det, coords]; ring)
    (fun g z u v w a b d => by
      have k := covers_factor r j (j, ·)
      simp only [← u₂]; refine (gather_col D.colouring (k.pos a) (k.pos b) (k.pos d) _).trans ?_
      simp [Step.kernel, ProductVertex.area, areaOf, det, coords])
    fun g z u v w a b d => have k i := covers_building (I × Fin 2) r i
      S.mul_colour S ⟨(k i).pos a, (k i).pos b, (k i).pos d⟩ ⟨(k j).pos a, (k j).pos b, (k j).pos d⟩ ..
  have e₀ (u) : (isColour_col U).hat (turned _ r) u = cell (turned _ r) U u := by ext; simp only [IsColour.hat, cell, Tiling.hat]; congr!
  have e₁ (i v) : (weights I).wt (((isColour_col D.T).side i).hat (turned _ r) v) = (power I).pull i (D.hat v) := by
    refine .trans (congrArg _ ?_) ((power I).wt_lift i (cell _ D.T v)); ext g z
    refine .trans ?_ (((covers_factor r i (i, ·)).interp _ z).trans (by rw [Nat.cast_one, one_mul]; rfl))
    simp only [IsColour.hat]; congr!
  have q₀ (u) : F.map ((S.isColour_colour i j).hat (turned _ r) u) = F.map (3 • q u) := L.congr fun x ⟨γ, t, e⟩ => by
    change _ = 3 • S.joint S ρ u (x.1.x i) (x.1.x j) (x.2.x i) (x.2.x j)
    rw [← e, S.joint_eq S ρ (add_left_cancel (t.trans o.symm)), nsmul_eq_mul, colourHat, ← interp_building, ← (covers_building _ r i).interp]
    exact Mesh.interp_congr _ fun v p => by rw [smul_vertex_eq r t e p]; congr
  simp only [e₀, e₁] at E
  refine mul_left_cancel₀ three_ne_zero (E.trans ?_)
  simp only [mul_sum]; refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have {l a b a' b' : ℝ} (x : a = 27 * a') (y : b = 27 * b') : 2 * (l * (a - b)) = 3 * (18 * (l * (a' - b'))) := by rw [x, y]; ring
  exact this (F.map_three (q₀ u) (q₀ v) (q₀ w) ..) (F.map_three (q₀ u) (q₀ v) (q₀ w) ..)

end Step

end SteinbergRankThree.Bundles.Number
