import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Colourings

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V] {α κ κ₁ κ₂ κ₃ : Type} {Λ : Type*} [AddCommGroup Λ] {p : Polarisation P Γ} (M : Mesh P Γ V)

open Classical in
def IsColour.hat {c : H → V → κ} (h : IsColour Γ c) (j : κ) : verticalFunctions P Γ H :=
  ⟨fun g => M.interp fun v => if c g v = j then 1 else 0, by
    have k := h.map fun i => if i = j then (1 : ℤ) else 0
    change IsVertical Γ _; simpa using M.isVertical k.smul k.step⟩

theorem IsColour.sum_eq [Fintype κ] {c : H → V → κ} (h : IsColour Γ c) {T : Tiling Γ H V} {e : Fin T.n → κ} (k : ∀ g v, c g v = e (T.col g v))
    (L : κ → verticalFunctions P Γ H → ℝ) {b : Fin T.n → ℝ} (l : ∀ i, L (e i) (cell M T i) = b i)
    (a : ∀ j x y, L j (x + y) = L j x + L j y := by simp [mul_add, Finset.sum_add_distrib]) : ∑ j, L j (h.hat M j) = ∑ i, b i := by
  classical
  simp only [← l]
  have s (j) : h.hat M j = ∑ i, (if e i = j then 1 else 0 : ℤ) • cell M T i := by ext g z; rw [sum_cell]; simp [hat, k]
  let F (j) := AddMonoidHom.mk' (L j) (a j)
  change ∑ j, F j _ = ∑ i, F (e i) _
  simp only [s, map_sum, map_zsmul]; rw [Finset.sum_comm]; simp

variable (Γ) in
abbrev IsKernel (k : H → V → V → V → α) : Prop := IsColour Γ fun g (v : V × V × V) => k g v.1 v.2.1 v.2.2

omit [Datum] in
theorem IsColour.isKernel {c : H → V → α} (h : IsColour Γ c) : IsKernel Γ fun g u (_ _ : V) => c g u := ⟨fun _ _ _ => h.smul .., fun _ => h.step _⟩

variable [IsLamination P Γ H]

theorem IsKernel.exists_colouring [Nonempty α] {k : H → V → V → V → α} (h : IsKernel Γ k) : ∃ (T : Tiling Γ H V) (e : Fin T.n → Fin T.n → Fin T.n → α),
    T.IsColouring M ∧ ∀ g u v w, M.Adj u v → M.Adj u w → e (T.col g u) (T.col g v) (T.col g w) = k g u v w := by
  obtain ⟨S, s, -⟩ := M.exists_colouring (H := H) fun _ => .of_forall fun _ => trivial
  let c (g u) := (S.col g u, {x | ∃ v w, M.Adj u v ∧ M.Adj u w ∧ (S.col g v, S.col g w, k g u v w) = x})
  have : IsColour Γ c := by
    refine (isColour_col S).prod ⟨fun γ g u => Set.ext fun x => ?_, fun u => ?_⟩
    · have this (v w) : k (γ • g) (γ • u) (γ • v) (γ • w) = k g u v w := h.smul γ g (u, v, w)
      exact (MulAction.surjective γ).exists₂.trans (by simp only [M.adj_smul, S.col_smul, this]; rfl)
    · convert (IsStep.pi fun a : M.star u × M.star u => (S.step a.1).map₂ ((S.step a.2).map₂ (h.step (u, a.1, a.2)) Prod.mk) Prod.mk).map range
      ext; simp [and_left_comm]
  obtain ⟨T, e, t, -⟩ := (this.map some).exists_tiling M fun _ => .of_forall fun _ => trivial
  have d {g u g' u'} (a : T.col g u = T.col g' u') : c g u = c g' u' := Option.some_injective _ (by rw [t, t, a])
  suffices ∀ i j l, ∃ a, ∀ g u v w, M.Adj u v → M.Adj u w → T.col g u = i → T.col g v = j → T.col g w = l → a = k g u v w by
    choose e k using this
    exact ⟨T, e, fun g u _ a _ b e => s g u a b (congrArg Prod.fst (d e)), fun g u v w a b => k _ _ _ g u v w a b rfl rfl rfl⟩
  intro i j l
  by_contra! n
  obtain ⟨g, u, v, w, a, b, rfl, rfl, rfl, -⟩ := n Classical.ofNonempty
  obtain ⟨g', u', v', w', a', b', x, y, z, n⟩ := n (k g u v w)
  obtain ⟨v₁, w₁, a₁, b₁, m⟩ : (S.col g' v', S.col g' w', k g' u' v' w') ∈ (c g u).2 := d x ▸ ⟨v', w', a', b', rfl⟩
  simp only [Prod.mk.injEq] at m
  rw [s g u (M.mem_star.2 a₁) (M.mem_star.2 a) (m.1.trans (congrArg Prod.fst (d y))),
    s g u (M.mem_star.2 b₁) (M.mem_star.2 b) (m.2.1.trans (congrArg Prod.fst (d z)))] at m
  exact n m.2.2

def areaOf (y : Fin 2 → V → ℤ) : V → V → V → ℝ := det fun a u v => y a v - y a u

structure IsCoordinates (y : Fin 3 → Fin 2 → V → ℤ) (L : Fin 2 → Fin 2 → Line.tame H p) : Prop where
  smul (γ : Γ) (n a u v) : y n a (γ • v) - y n a (γ • u) = y n a v - y n a u
  unit {n} (a) : n ≠ 0 → y n a ∈ M.units
  chamber {u v w} (a) : areaOf (y 0) u v w ≠ 0 →
    ∃ m ∈ M.units, ∀ z, 0 < M.hat u z → 0 < M.hat v z → 0 < M.hat w z → ∀ x, 0 < M.hat x z → y 0 a x = m x
  log (a b g) : (L a b).1.log g = M.interp fun v => y 1 a v * y 2 b v

omit [IsLamination P Γ H] in
theorem units_comb {m n} (a : m ∈ M.units) (b : n ∈ M.units) (i j k : ℤ) : (fun v => i * m v + j * n v + k) ∈ M.units := by
  change _ ∈ unitLogs P
  convert add_mem (add_mem (zsmul_mem (K := unitLogs P) a i) (zsmul_mem (K := unitLogs P) b j)) (M.const_mem_units k)
  simp only [← map_zsmul, ← map_add]; congr 1; ext; simp

def IsAreaOn (A : Set (H × P)) (y : Fin 2 → V → ℤ) (f : H → V → V → V → ℝ) : Prop :=
  ∀ x ∈ A, ∃ c, ∀ u v w, 0 < M.hat u x.2 → 0 < M.hat v x.2 → 0 < M.hat w x.2 → f x.1 u v w = c * areaOf y u v w

def Agree (k l : H → V → V → V → ℝ) : Prop := ∀ g z u v w, 0 < M.hat u z → 0 < M.hat v z → 0 < M.hat w z → k g u v w = l g u v w

variable {M} {wt : verticalFunctions P Γ H →+ Λ} {B : Form wt} {ι : Line.tame H p →+ Λ} {A : Set (H × P)} {y L} {f f' : H → V → V → V → ℝ}
  [Fintype κ] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] {c : H → V → κ} {c₁ : H → V → κ₁} {c₂ : H → V → κ₂} {c₃ : H → V → κ₃}

theorem Form.IsLocal.exchange [Nonempty H] [Nonempty V] (h : B.IsLocal ι A) (Y : IsCoordinates M y L) (F : IsKernel Γ f) (F' : IsKernel Γ f')
    (a : IsAreaOn M A (y 0) f) (a' : IsAreaOn M A (y 0) f') (C : IsColour Γ c) (C₁ : IsColour Γ c₁) (C₂ : IsColour Γ c₂) (C₃ : IsColour Γ c₃)
    {k : κ → κ₁ → κ₁ → ℝ} {k' : κ → κ₂ → κ₂ → ℝ} {l : κ₃ → κ₃ → κ₃ → ℝ}
    (K : Agree M (fun g u v w => k (c g u) (c₁ g v) (c₁ g w)) fun g u v w => f g u v w * areaOf (y 1) u v w)
    (K' : Agree M (fun g u v w => k' (c g u) (c₂ g v) (c₂ g w)) fun g u v w => f' g u v w * areaOf (y 2) u v w)
    (N : Agree M (fun g u v w => l (c₃ g u) (c₃ g v) (c₃ g w)) fun g u v w => f g u v w * f' g u v w) :
    3 * ∑ u, ∑ v, ∑ w, ∑ s, ∑ t, k u v w * k' u s t * B.map (C.hat M u) (wt (C₁.hat M v)) (wt (C₁.hat M w)) (wt (C₂.hat M s)) (wt (C₂.hat M t)) =
      2 * ∑ u, ∑ v, ∑ w, l u v w * (B.map (C₃.hat M u) (wt (C₃.hat M v)) (wt (C₃.hat M w)) (ι (L 0 0)) (ι (L 1 1)) -
        B.map (C₃.hat M u) (wt (C₃.hat M v)) (wt (C₃.hat M w)) (ι (L 0 1)) (ι (L 1 0))) := by
  have D : IsKernel Γ fun (_ : H) (u v _ : V) n a => y n a v - y n a u := ⟨by simp [Y.smul], fun v => .const fun n a => y n a v.2.1 - y n a v.1⟩
  obtain ⟨T, e, o, E⟩ := IsKernel.exists_colouring M (k := fun g u v w => (f g u v w, f' g u v w, fun (n : Fin 3) (a : Fin 2) => (y n a v - y n a u : ℤ)))
    (F.prod (F'.prod D))
  have : Nonempty (Fin T.n × κ × κ₁ × κ₂ × κ₃) := let g : H := Classical.ofNonempty; let v : V := Classical.ofNonempty
    ⟨T.col g v, c g v, c₁ g v, c₂ g v, c₃ g v⟩
  obtain ⟨S, r, R, -⟩ := (((isColour_col T).prod (C.prod (C₁.prod (C₂.prod C₃))))).exists_tiling M fun _ => .of_forall fun _ => True.intro
  simp only [Prod.ext_iff, forall_and] at R
  let q := cell M S
  let G (i j k) := e (r i).1 (r j).1 (r k).1
  let d (n a i j) := (G i j i).2.2 n a
  have eG {g z u v w} (a : 0 < M.hat u z) (b : 0 < M.hat v z) (c : 0 < M.hat w z) :
      G (S.col g u) (S.col g v) (S.col g w) = (f g u v w, f' g u v w, fun n a => y n a v - y n a u) := by
    simp only [G, ← R.1]; exact E _ _ _ _ ⟨z, a, b⟩ ⟨z, a, c⟩
  have ed {g z u v} (a : 0 < M.hat u z) (b : 0 < M.hat v z) (n i) : d n i (S.col g u) (S.col g v) = y n i v - y n i u := by simp only [d, eG a b a]
  have ea {g z u v w} (a : 0 < M.hat u z) (b : 0 < M.hat v z) (c : 0 < M.hat w z) (n) :
      det (d n) (S.col g u) (S.col g v) (S.col g w) = areaOf (y n) u v w := by simp only [areaOf, det, ed a b, ed a c]
  have J : B.IsJoint q d fun a b => ι (L a b) := by
    refine ⟨fun w n a i j k => ?_, fun _ _ _ => h.kills M fun _ _ _ => ⟨_, M.const_mem_units 1, by simp⟩, fun {i j k} z n a => ?_, fun i a b s t x => ?_⟩
    · obtain ⟨x, -, v, rfl, m⟩ := h.exists_simplex M w
      simp only [ed (m _) (m _)]; ring
    · refine h.kills M fun g u i => ?_
      subst i
      by_cases! m : ∀ z, 0 < M.hat u z → 0 < S.hat M j g z → S.hat M k g z ≤ 0
      · exact ⟨_, M.const_mem_units 1, fun z a b c => absurd (m z a b) c.not_ge⟩
      obtain ⟨x, U, V', W'⟩ := m
      obtain ⟨v, rfl, V⟩ := (S.hat_pos M).1 V'
      obtain ⟨w, rfl, W⟩ := (S.hat_pos M).1 W'
      obtain ⟨m, b, k⟩ : ∃ m ∈ M.units, ∀ z, 0 < M.hat u z → 0 < M.hat v z → 0 < M.hat w z → ∀ x, 0 < M.hat x z → y n a x = m x := by
        obtain rfl | b := eq_or_ne n 0
        exacts [Y.chamber a (ea U V W 0 ▸ z), ⟨_, Y.unit a b, by simp⟩]
      have pos {v z} (V : 0 < M.hat v x) (a : 0 < M.hat u z) (b : 0 < S.hat M (S.col g v) g z) : 0 < M.hat v z := by
        obtain ⟨w, e, b⟩ := (S.hat_pos M).1 b
        rwa [← o g u (M.mem_star.2 ⟨z, a, b⟩) (M.mem_star.2 ⟨x, U, V⟩) (by simp only [R.1, e])]
      exact ⟨_, units_comb M b b 1 0 (-y n a u), fun z a b c x m => by rw [ed a m, k z a (pos V a b) (pos W a c) x m]; ring⟩
    let δ := ∑ v, (d 1 a i v * d 2 b i v) • q v
    have o : vert Γ δ.1 ∈ Line.tame H p := tame_vert ..
    suffices B.map (q i) (ι (L a b - ⟨_, o⟩)) = 0 by rw [map_sub, map_sub, sub_eq_zero, ← h.wt] at this; rw [this]
    refine h.unit₁ M fun g u e => ⟨_, units_comb M (Y.unit (n := 1) a (by decide)) (Y.unit (n := 2) b (by decide))
      (y 2 b u) (y 1 a u) (-(y 1 a u * y 2 b u)), fun z m => ?_⟩
    simp only [AddSubgroup.coe_sub, Line.log_sub, log_vert δ.2, Y.log]
    rw [sum_cell, ← Pi.sub_apply (M.interp _), ← map_sub]
    exact M.interp_congr fun v k => by simp [← e, ed m k]; ring
  have X := J.exchange (f := fun i j k => (G i j k).1) (f' := fun i j k => (G i j k).2.1)
    (fun _ w => by
      obtain ⟨x, b, v, rfl, m⟩ := h.exists_simplex M w
      exact (a x b).imp fun _ e i j k => by simpa only [eG (m i) (m j) (m k), ea (m i) (m j) (m k)] using e _ _ _ (m i) (m j) (m k))
    (fun _ w => by
      obtain ⟨x, b, v, rfl, m⟩ := h.exists_simplex M w
      exact (a' x b).imp fun _ e i j k => by simpa only [eG (m i) (m j) (m k), ea (m i) (m j) (m k)] using e _ _ _ (m i) (m j) (m k))
  refine .trans (congrArg _ ?_) (X.trans (congrArg _ (.symm ?_)))
  · refine C.sum_eq M (e := fun i => (r i).2.1) R.2.1 (fun u x => ∑ v, ∑ w, ∑ s, ∑ t, k u v w * k' u s t *
      B.map x (wt (C₁.hat M v)) (wt (C₁.hat M w)) (wt (C₂.hat M s)) (wt (C₂.hat M t))) fun u => ?_
    refine C₁.sum_eq M (e := fun i => (r i).2.2.1) R.2.2.1 (fun v x => ∑ w, ∑ s, ∑ t, k (r u).2.1 v w * k' (r u).2.1 s t *
      B.map (q u) (wt x) (wt (C₁.hat M w)) (wt (C₂.hat M s)) (wt (C₂.hat M t))) fun v => ?_
    refine C₁.sum_eq M (e := fun i => (r i).2.2.1) R.2.2.1 (fun w x => ∑ s, ∑ t, k (r u).2.1 (r v).2.2.1 w * k' (r u).2.1 s t *
      B.map (q u) (wt (q v)) (wt x) (wt (C₂.hat M s)) (wt (C₂.hat M t))) fun w => ?_
    refine C₂.sum_eq M (e := fun i => (r i).2.2.2.1) R.2.2.2.1 (fun s x => ∑ t, k (r u).2.1 (r v).2.2.1 (r w).2.2.1 * k' (r u).2.1 s t *
      B.map (q u) (wt (q v)) (wt (q w)) (wt x) (wt (C₂.hat M t))) fun s => ?_
    refine C₂.sum_eq M (e := fun i => (r i).2.2.2.1) R.2.2.2.1 (fun t x => k (r u).2.1 (r v).2.2.1 (r w).2.2.1 * k' (r u).2.1 (r s).2.2.2.1 t *
      B.map (q u) (wt (q v)) (wt (q w)) (wt (q s)) (wt x)) fun t => ?_
    refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun n => ?_)
    obtain ⟨x, -, j, e, m⟩ := h.exists_simplex M (J := ![u, v, w, s, t]) n
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : u = _ ∧ v = _ ∧ w = _ ∧ s = _ ∧ t = _ := ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3, congrFun e 4⟩
    simp only [← R.2.1, ← R.2.2.1, ← R.2.2.2.1, eG (m _) (m _) (m _), ea (m _) (m _) (m _)]
    exact congrArg₂ _ (K _ _ _ _ _ (m 0) (m 1) (m 2)) (K' _ _ _ _ _ (m 0) (m 3) (m 4))
  let β (u v w) := B.map u (wt v) (wt w) (ι (L 0 0)) (ι (L 1 1)) - B.map u (wt v) (wt w) (ι (L 0 1)) (ι (L 1 0))
  have b (x y u v) : β (x + y) u v = β x u v + β y u v ∧ β u (x + y) v = β u x v + β u y v ∧ β u v (x + y) = β u v x + β u v y := by
    simp [β, add_sub_add_comm]
  refine C₃.sum_eq M (e := fun i => (r i).2.2.2.2) R.2.2.2.2 (fun u x => ∑ v, ∑ w, l u v w * β x (C₃.hat M v) (C₃.hat M w)) (fun u =>
    C₃.sum_eq M (e := fun i => (r i).2.2.2.2) R.2.2.2.2 (fun v x => ∑ w, l (r u).2.2.2.2 v w * β (q u) x (C₃.hat M w)) (fun v =>
    C₃.sum_eq M (e := fun i => (r i).2.2.2.2) R.2.2.2.2 (fun w x => l (r u).2.2.2.2 (r v).2.2.2.2 w * β (q u) (q v) x) (fun w => ?_) ?_) ?_) ?_
  rotate_left
  iterate 3 simp [b, mul_add, Finset.sum_add_distrib]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun n => ?_)
  obtain ⟨s, t, n⟩ : ∃ s t, B.weight q ![u, v, w, s, t] ≠ 0 := by
    contrapose! n
    have z (s t) : B.map (q u) (wt (q v)) (wt (q w)) (wt (q s)) (wt (q t)) = 0 := n s t
    change β (q u) (q v) (q w) = 0
    simp [β, J.expand, z]
  obtain ⟨x, -, j, e, m⟩ := h.exists_simplex M n
  obtain ⟨rfl, rfl, rfl⟩ : u = _ ∧ v = _ ∧ w = _ := ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩
  simp only [← R.2.2.2.2, eG (m _) (m _) (m _)]; exact N _ _ _ _ _ (m 0) (m 1) (m 2)

end SteinbergRankThree.Bundles.Number
