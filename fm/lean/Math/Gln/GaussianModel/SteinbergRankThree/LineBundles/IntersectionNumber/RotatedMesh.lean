import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.JointMesh
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Half.Vertex Lam Set MeasureTheory

variable [Datum] {I A B : Type} (r : I → ZMod 3)

def typeCoord (a : Fin 2) (t : ZMod 3) : ℤ := if t = ![1, 2] a then 1 else 0

theorem exists_mul_area {F : Vertex → Vertex → Vertex → ℝ} (a : ∀ u v w, F v u w = -F u v w) (b : ∀ u v w, F v w u = F u v w) (z : Hs) :
    ∃ c, ∀ u v w, 0 < hat u z → 0 < hat v z → 0 < hat w z → F u v w = c * areaOf typeCoord u.type v.type w.type := by
  obtain ⟨s, m⟩ := (isSimplex_iff_hat (S := {v | 0 < hat v z})).2 ⟨z, fun _ => id⟩ |>.exists_sl
  let G (i j k : Fin 3) := F (corner s.toGL i) (corner s.toGL j) (corner s.toGL k)
  have t (k : Fin 3) : (corner s.toGL k).type = ![0, 1, 2] k := by fin_cases k <;> simp [type_corner]
  refine ⟨G 0 1 2, fun u v w x y z => ?_⟩
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, k, rfl⟩ := And.intro (m x) (And.intro (m y) (m z))
  have o (i j) : G i i j = 0 := by linarith [a (corner s.toGL i) (corner s.toGL i) (corner s.toGL j)]
  have e : G 1 2 0 = G 0 1 2 ∧ G 2 0 1 = G 0 1 2 ∧ G 1 0 2 = -G 0 1 2 ∧ G 0 2 1 = -G 0 1 2 ∧ G 2 1 0 = -G 0 1 2 :=
    ⟨b .., (b ..).symm, a .., (b ..).trans (a ..), (b ..).symm.trans (a ..)⟩
  have o' (i j) : G i j i = 0 ∧ G j i i = 0 := ⟨(b ..).trans (o i j), (b ..).symm.trans (o i j)⟩
  change G i j k = _
  simp only [t]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [o, o', e, areaOf, det, typeCoord]

variable [TatePeriod] [Fintype I] [Fintype B]

variable (B) in
@[irreducible] def turned : Mesh (Pt I B) (ProductGroup I B) (ProductVertex I B) := .total fun k => (Picking.pi fun c => pickingOf (k + Sum.elim r 0 c) c).mesh

@[simp] theorem depth_turned : (turned B r).depth = 3 := by simp [turned]

theorem interp_turned (f) (z : Pt I B) : (turned B r).interp f z =
    ∑ k, ∫ t in Ico 0 1, f (.mk (fun a => (Vertex.picking (k + r a)).pick (z.x a) t) fun b => Torus.picking.pick (z.y b) t) := by
  simp only [turned, Mesh.interp_total, Picking.interp_mesh]; congr! 4; exact ProductVertex.ext (fun _ => rfl) fun _ => rfl

theorem covers_factor (i : I) (b : Fin 2 → B) :
    (turned B r).Covers (stairs Unit (Fin 2)) 1 (Map.pull (fun _ => i) b).leaf (ProductVertex.pull (fun _ => i) b) :=
  ⟨Map.isFn _, one_pos, fun _ _ => by
    rw [interp_turned, interp_stairs, Nat.cast_one, one_mul]; exact Fintype.sum_equiv (.addRight (r i)) _ _ fun _ => rfl⟩

variable (B) in
theorem covers_building (i : I) : (turned B r).Covers building 3 (·.x i) (·.x i) :=
  ⟨Pt.isFn_x i, three_pos, by simp [interp_turned, ← Picking.interp_mesh, Vertex.picking]⟩

theorem interp_tori (f : (B → ℤ) → ℝ) : (turned B r).interp (f ·.y) = (stairs I B).interp (f ·.y) := by ext; simp [interp_turned, interp_stairs]

def graphs (i j : I) : Set (Tr I B × Pt I B) := {x | ∃ γ : GL (Fin 3) ℚ_[ℓ], r j + γ.1.det.valuation = r i ∧ γ • x.2.x i = x.2.x j}

theorem smul_vertex_eq {i j : I} {γ : GL (Fin 3) ℚ_[ℓ]} {z : Pt I B} {v} (t : r j + γ.1.det.valuation = r i) (e : γ • z.x i = z.x j)
    (p : 0 < (turned B r).hat v z) : γ • v.x i = v.x j := by
  rw [turned, Mesh.total_hat, Mesh.sum_hat_pos] at p
  obtain ⟨k, p⟩ := p
  obtain ⟨s, m, rfl⟩ := (Picking.pos_iff _).1 p
  change γ • (Vertex.picking (k + r i)).pick (z.x i) s = (Vertex.picking (k + r j)).pick (z.x j) s
  rw [← e, Vertex.pick_smul _ _ _ m, add_assoc, t]

def coords (i j : I) : Fin 3 → Fin 2 → ProductVertex I (I × Fin 2) → ℤ :=
  ![fun a v => typeCoord a (v.x i).type, fun a v => 2 * v.y (i, a), fun a v => v.y (j, a)]

def linked (i j : I) (a b : Fin 2) : Line.tame (Tr I (I × Fin 2)) (polar I (I × Fin 2)) := ⟨poincare I (i, a) (j, b), tame_poincare ..⟩

theorem isCoordinates (i j : I) : IsCoordinates (turned _ r) (coords i j) (linked i j) := by
  have u (b : I × Fin 2) : (·.y b) ∈ (turned _ r).units := (interp_tori r fun y => y b).substr (p := (· ∈ unitLogs _)) (y_mem_units b)
  refine ⟨fun γ n a u v => ?_, fun {n} a h => ?_, fun {u v w} a h => ?_, fun a b g => ?_⟩
  · fin_cases n <;> simp [coords, mul_add]
  · fin_cases n
    exacts [absurd rfl h, by simpa [coords] using units_comb _ (u (i, a)) (u (i, a)) 2 0 0, u _]
  · by_cases s : IsSimplex {u.x i, v.x i, w.x i}; swap
    · exact ⟨_, Mesh.const_mem_units _ 0, fun z a b c => absurd (isSimplex_iff_hat.2 ⟨z.x i, by
        simpa using And.intro ((covers_building _ r i).pos a) (And.intro ((covers_building _ r i).pos b) ((covers_building _ r i).pos c))⟩) s⟩
    obtain ⟨d, m, e⟩ := s.exists_divisor (typeCoord a ·.type)
    refine ⟨_, (covers_building _ r i).units (mem_units_building m), fun z a b c x k => (e ?_).symm⟩
    have t : (x.x i).type = (u.x i).type ∨ (x.x i).type = (v.x i).type ∨ (x.x i).type = (w.x i).type := by
      change areaOf typeCoord (u.x i).type (v.x i).type (w.x i).type ≠ 0 at h
      generalize (x.x i).type = x, (u.x i).type = u, (v.x i).type = v, (w.x i).type = w at h
      simp only [areaOf, det] at h; norm_cast at h; revert x u v w; decide
    have o {y} (p : 0 < (turned _ r).hat y z) := ((isSimplex_iff_hat (S := {v | 0 < hat v (z.x i)})).2 ⟨_, fun _ => id⟩).injOn_type
      ((covers_building _ r i).pos k) ((covers_building _ r i).pos p)
    exact t.imp (o a) (.imp (o b) (o c))
  · exact (interp_tori r fun y => 2 * (y (i, a) * y (j, b))).symm.trans (by simp [coords, mul_assoc])

theorem isAreaOn (i j : I) {F : G → Vertex → Vertex → Vertex → ℝ} (a : ∀ g u v w, F g v u w = -F g u v w) (b : ∀ g u v w, F g v w u = F g u v w) :
    (IsAreaOn (turned _ r) (graphs r i j) (coords i j 0) fun g u v w => F (g.x i) (u.x i) (v.x i) (w.x i)) ∧
      IsAreaOn (turned _ r) (graphs r i j) (coords i j 0) fun g u v w => F (g.x j) (u.x j) (v.x j) (w.x j) := by
  have c := covers_building (I × Fin 2) r i
  refine ⟨fun x _ => (exists_mul_area (a _) (b _) _).imp fun _ e _ _ _ u v w => e _ _ _ (c.pos u) (c.pos v) (c.pos w), fun x ⟨γ, t, m⟩ => ?_⟩
  refine (exists_mul_area (F := fun u v w => F (x.1.x j) (γ • u) (γ • v) (γ • w)) (fun _ _ _ => a ..) (fun _ _ _ => b ..) (x.2.x i)).imp fun _ e _ _ _ u v w => ?_
  simpa only [smul_vertex_eq r t m u, smul_vertex_eq r t m v, smul_vertex_eq r t m w] using! e _ _ _ (c.pos u) (c.pos v) (c.pos w)

end SteinbergRankThree.Bundles.Number
