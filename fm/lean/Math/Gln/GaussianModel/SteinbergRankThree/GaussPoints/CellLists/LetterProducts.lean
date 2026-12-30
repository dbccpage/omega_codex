import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.FaithfulFibres
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Separation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Bezout
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Pushforward

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Fibre Hodge Hodge.Variety
open Cell (image)
open scoped ENNReal NNReal

variable {F F' : Lin} [Tensor F] [Tensor F'] {X Y : Sys F} {a b c : Letters F}

theorem order_map {k : SubField F} {k' : SubField F'} (e : SitedFieldEmbedding F F') (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, k X → k' (e X)) {B : Fibre k'}
    [KeepsPackings (B.c.comp (e.toPoint.toPPoint k) h)] (Γ : Cell F) (y : B.Rat) (w : B.Arc) :
    (Γ.map e).order y w = Γ.order (y.restrict e h) (w.restrict e h) := by
  induction Γ with
  | piece => rfl
  | _ => simp [Cell.order, *]

theorem over_image {k L : SubField F} {k' : SubField F'} (e : SitedFieldEmbedding F F') (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, k X → k' (e X)) (x : X.Over k L) :
    (image e X).Over k' ⊤ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x
  rw [Cell.image_sys]; exact Sys.over_sys.2 ⟨h n, trivial, by simpa⟩

variable [Complete F] {V : Hodge.Variety F}

theorem cls_single (X : Sys F) (t : ℝ≥0) : Letters.cls V (.single X t) = (t : ℝ) • V.cls X := Finsupp.linearCombination_single ..

variable (V) in
structure Spells (X : Sys F) (b : Letters F) : Prop where
  finite : V.Finite X
  letters : b.Finite V
  cls : b.cls V = V.cls X
  split {F' : Lin} [Tensor F'] {k' : SubField F'} (e : SitedFieldEmbedding F F') {B : Fibre k'} {a : Letters F'} {t : ℝ≥0} {g : B.Arc → ℝ≥0∞} :
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, V.const X → k' (e X)) → B.Order (a + .single (image e X) t) g → B.Order (a + t • b.mapDomain (image e)) g

theorem Spells.single (x : V.Finite X) : Spells V X (.single X 1) := ⟨x, .single x 1, by simp [cls_single], fun e _ _ _ _ _ h => by simpa using h⟩

theorem Spells.mul (x : Spells V X a) (y : Spells V Y b) : Spells V (X * Y) (a + b) := by
  refine ⟨x.finite.mul y.finite, x.letters.add y.letters, by rw [map_add, x.cls, y.cls, cls_mul x.finite y.finite], fun e _ _ _ _ h o => ?_⟩
  rw [show image e (X * Y) = image e X * image e Y from map_mul (Frobenius.push e) X Y] at o
  have := y.split e h (o.split (over_image e h x.finite.over) (over_image e h y.finite.over))
  rw [add_right_comm] at this
  rw [Finsupp.mapDomain_add, smul_add, ← add_assoc, add_right_comm]; exact x.split e h this

theorem Spells.pow (x : Spells V X a) {n : ℕ} (p : 0 < n) : Spells V (X ^ n) ((n : ℝ≥0) • a) := by
  induction p with
  | refl => simpa
  | step _ h => simpa [pow_succ, add_smul] using h.mul x

theorem exists_spells (f : a.Finite V) : ∃ X b, Spells V X b ∧ a ≤ b ∧ 0 < V.cls X ⬝ V.cls X := by
  induction a using Finsupp.induction with
  | zero =>
    obtain ⟨X, t, p, e⟩ := V.axis_eq
    have big : 0 < V.cls X ⬝ V.cls X := by simpa [e, p, -axis_dot_axis] using one_pos.trans_eq (axis_dot_axis (E := V.Cl)).symm
    exact ⟨X, _, .single (not_not.1 fun n => by simp [cls_of_not n] at big), zero_le, big⟩
  | single_add Y t a _ z h =>
    obtain ⟨X, b, x, l, big⟩ := h (f.anti le_add_self)
    have y := (Spells.single (f Y (by simp [z]))).pow (Nat.ceil_pos.2 (pos_iff_ne_zero.2 z))
    refine ⟨_, _, y.mul x, add_le_add (by simpa using Nat.le_ceil t) l, ?_⟩
    simp only [cls_mul y.finite x.finite, add_dot, dot_add, ← add_assoc]
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (cls_dot_nonneg ..) (cls_dot_nonneg ..)) (cls_dot_nonneg ..)) big

theorem add_le_of_triangular {M : Multiplicity V} {B : Fibre V.const} {Γ Δ : Cell F} {m m' : ℝ} {r : ℕ} {y : ℕ → B.Rat} {y' : B.Rat} {u}
    (valid : Γ.Valid V.toPolarised ∧ Δ.Valid V.toPolarised) (fills : M.Fills Γ m ∧ M.Fills Δ m') (thick : Γ.letters ≤ a) (apart : c + Δ.letters ≤ a)
    (fa : a.Finite V) (fb : b.Finite V) (tri : B.Triangular c r fun i => Δ.order (y i)) (o : B.Order b u)
    (top : ∀ w, Γ.order y' w ≠ 0 → u w = ⊤) (zero : ∀ i w, Δ.order (y i) w ≠ 0 → u w = 0) : r * m' + m ≤ a.cls V ⬝ a.cls V := by
  by_contra! vol
  have le := And.intro thick (le_add_self.trans apart)
  have one : V.Finite (sys ⊤ ⊥) := .one
  let d (t : ℝ≥0) := a + t • (b + letter ⊥)
  have : Continuous fun t => (d t).cls V ⬝ (d t).cls V := by simp only [d, map_add, map_smul, NNReal.smul_def]; fun_prop
  obtain ⟨t, p, vol⟩ := ((this.tendsto 0).eventually_lt_const (u := r * m' + m) (by simpa [d] using vol)).exists_gt
  have fin : (d t).Finite V := fa.add ((fb.add (.single one _)).smul t)
  have big : t • (⊤ : ℝ≥0∞) = ⊤ := by simp [ENNReal.smul_def, p.ne']
  have ot : B.Order (d t) (t • ⊤) := (((order_top one).mono le_add_self).smul t).mono le_add_self
  have sum := M.sum_le_of_units fin (r := r + 1) (g := fun | 0 => Γ.order y' | i + 1 => Δ.order (y i)) (fun i h => ?_)
    ot fun _ _ _ => le_top.trans big.ge
  · rw [Finset.sum_range_succ'] at sum
    dsimp only at sum
    grw [← Finset.card_nsmul_le_sum _ _ m' fun i _ => fills.2 _ _ _ fin (le.2.trans le_self_add), ← fills.1 _ _ _ fin (le.1.trans le_self_add),
      M.le_volume fin ot] at sum
    exact vol.not_ge (by simpa using sum)
  obtain - | i := i
  · exact ⟨0, _, 0, (zero_add _).trans_le (thick.trans le_self_add), valid.1.isOrder _, .bot, inf_of_le_left zero_le, nofun⟩
  obtain ⟨g, order, unit, l⟩ := tri i (by omega)
  refine ⟨c + t • (b + Finsupp.single (sys ⊤ ⊥) (exc (⊤ : F.Sub Unit) ⊥).toNNReal), Δ.letters, g + t • u, (add_right_comm ..).trans_le (add_le_add apart le_rfl),
    valid.2.isOrder _, order.add ((o.mono le_self_add).smul t), inf_eq_zero_iff.2 fun w n => by simp [zero i w n, inf_eq_zero_iff.1 unit w n], ?_⟩
  rintro (- | j) lt w
  · by_cases n : Γ.order y' w = 0
    exacts [n.trans_le zero_le, by simp [top w n, big]]
  · exact (l j (by omega) w).trans le_self_add

end SteinbergRankThree.Gauss.Lists
