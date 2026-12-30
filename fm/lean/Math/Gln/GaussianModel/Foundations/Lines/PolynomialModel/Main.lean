import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Graph
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Main

noncomputable section
namespace GaussianFoundations.Lines.Example
open Galois Flags Set
variable {K : Type} [Field K]

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω]

def whole (E : Space Ω) (b : E.bot = ⊥) (t : E.top = ⊤) : Ind Ω E.I ≃o E.Sub where
  toFun X := ⟨X, b ▸ bot_le, t ▸ le_top⟩
  invFun X := X.1
  map_rel_iff' := .rfl

variable (Ω) in
def space : Space Ω := ⟨ℕ, ⊥, ⊤, bot_le⟩

def lift : Ind Ω ℕ ≃o (space Ω).Sub := whole (space Ω) rfl rfl

def lift₂ : Ind Ω (ℕ × ℕ) ≃o ((space Ω).tens (space Ω)).Sub :=
  whole ((space Ω).tens (space Ω)) (sup_eq_bot_iff.2 ⟨Ind.bot_tens _, Ind.tens_bot _⟩) Ind.top_tens_top

theorem rank_lift (X : Ind Ω ℕ) : (lift X).rank = X.excess ⊥ := rfl

theorem rank_lift₂ (X : Ind Ω (ℕ × ℕ)) : (lift₂ X).rank = X.excess ⊥ := by rw [Space.Sub.rank_eq, ← (lift₂ (Ω := Ω)).map_bot]; rfl

theorem lift_tens (X Y : Ind Ω ℕ) : (lift X).tens (lift Y) = lift₂ (X.tens Y) :=
  Space.Sub.induce_val (lift₂ (X.tens Y))

end

def order (a : K) (c : ℝ) : (space (field K)).Sub := lift (piece a (Ici c))

variable (K) in
def degree (t : ℝ) : (space (field K)).Sub := lift (piece 0 (Iio t))

abbrev model (a b : K) : Flags (field K) := ⟨space _, degree K, order a, order b⟩

theorem degree_eq (a : K) (t) : degree K t = lift (piece a (Iio t)) := by rw [degree, piece_Iio, piece_Iio]

theorem isFlag_order (a : K) : IsFlag (order a) :=
  ⟨fun _ _ h => lift.monotone (piece_mono a (Ici_subset_Ici.2 h)), fun h => by rw [order, piece_of_nonpos a h, OrderIso.map_top]⟩

@[simp] theorem unit_model (a b : K) : (model a b).unit = 1 := by simp [Flags.unit, degree, rank_lift, rank_piece]

theorem isTripod {a b : K} (h : a ≠ b) : (model a b).IsTripod where
  mono _ _ h := lift.monotone (piece_mono _ (Iio_subset_Iio h))
  union := by simp only [degree]; rw [← OrderIso.map_iSup, iSup_piece, OrderIso.map_top]
  isSpace t := Space.Sub.isSpace_iff.2 ⟨(line K).box ⌈t⌉₊, le_sup_of_le_right <|
    ((piece_Iio 0 t).trans ((line K).of_up (degreeLT_le t)).symm).le.trans (Ind.of_mono _ le_top)⟩
  flag_x := isFlag_order a
  flag_m := isFlag_order b
  unit_pos := by simp
  rank t _ _ u v := by simp only [degree, order, ← OrderIso.map_inf, rank_lift, rank_orders h 0 t u v, unit_model, one_mul]

theorem total_degree (a b : K) (t) : Flags.total (degree K) (degree K) t = lift₂ (region a b {p | p.1 + p.2 < t}) := by
  simp only [← total_Iio, OrderIso.map_iSup, ← lift_tens, ← degree_eq, Flags.total]

theorem total_order (a b : K) (t) : Flags.total (order a) (order b) t = lift₂ (region a b {p | p.1 + p.2 < t}ᶜ) := by
  simp only [← total_Ici, OrderIso.map_iSup, ← lift_tens, order, Flags.total]

theorem box (a b z : K) : Flags.Box (fun c => lift₂ (graph a b c)) (order (a * z + b)) (order z) := fun u v => by
  simpa only [OrderIso.map_sup, ← lift_tens, OrderIso.map_top, order] using lift₂.monotone (graph_box a b z u v)

theorem homogeneous (a b z : K) (c) :
    Homogeneous (Flags.total (degree K) (degree K)) (Flags.total (order (a * z + b)) (order z)) (lift₂ (graph a b c)) :=
  fun t => by simpa only [total_degree (a * z + b) z, total_order, OrderIso.map_sup, OrderIso.map_inf] using lift₂.monotone (graph_homogeneous a b z c t)

theorem isStraightGraph (b c : K) : IsStraightGraph (model b c) (model 0 1) fun t => lift₂ (graph (c - b) b t) where
  flag := ⟨fun _ _ h => lift₂.monotone (graph_anti _ _ h), fun h => by rw [graph_of_nonpos _ _ h, OrderIso.map_top]⟩
  homogeneous {t} _ := by simpa using homogeneous (c - b) b 0 t
  density t h := by simp only [total_degree ((c - b) * 0 + b) 0, ← OrderIso.map_inf, rank_lift₂, graph_density _ _ _ h.le, unit_model, one_mul]
  box := by simpa using box (c - b) b 1
  straight {t} _ := by simpa using homogeneous (c - b) b 1 t

instance : (model (0 : K) 1).IsLine := ⟨isTripod zero_ne_one, _, isStraightGraph 0 1⟩

def point (a : K) : (model (0 : K) 1).Point where
  step := order a
  flag := isFlag_order a
  corank {c} _ := by rw [unit_model, one_mul]; exact corank_piece a c
  box g := by
    rw [g.unique (isTripod zero_ne_one) (isTripod zero_ne_one) (isStraightGraph 0 1).toIsGraph]; simpa using box 1 0 a

theorem point_injective : Function.Injective (point (K := K)) := fun a b e => by_contra fun n => by
  have h := (isTripod n).rank 2 zero_le_one zero_le_one
  have k := (isTripod n).rank 2 zero_le_one le_rfl
  simp only [show order a = order b from congrArg Point.step e, inf_right_idem, (isFlag_order b).top le_rfl, inf_top_eq, unit_model] at h k
  rw [k] at h; norm_num at h

variable (K) in
theorem exists_model : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (A : Flags Ω) (_ : A.IsLine) (P : K ↪ A.Point),
    (⊤ : SubField Ω).Rich ∧ A.unit = 1 ∧ (P 0).step = A.x ∧ (P 1).step = A.m ∧ ∀ b c,
      ∃ L, IsStraightGraph (A.about (P b).step (P c).step) A L ∧ ∀ z, Flags.Box L (P ((c - b) * z + b)).step (P z).step :=
  ⟨_, _, inferInstance, model (0 : K) 1, inferInstance, ⟨point, point_injective⟩, rich K, unit_model .., rfl, rfl,
    fun b c => ⟨_, isStraightGraph b c, box _ _⟩⟩

end GaussianFoundations.Lines.Example
