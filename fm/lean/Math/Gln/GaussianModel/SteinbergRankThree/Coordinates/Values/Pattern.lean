import Gln.GaussianModel.SteinbergRankThree.Coordinates.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Half Set

variable [Datum] {F : Type} {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K''] {A A' β : Addr → ℝ} {c : ℝ}

theorem hasBasis_thinThicknessFilter : thinThicknessFilter.HasBasis (fun p : Set Addr × ℝ => p.1 ∈ 𝓝 0 ∧ 0 < p.2)
    fun p => {β | IsThickness β ∧ 0 < β 0 ∧ (∀ u, β u ≤ p.2) ∧ ∀ u ∉ p.1, β u ≤ 0} := by
  convert hasBasis_biInf_principal' (p := fun p : Set Addr × ℝ => p.1 ∈ 𝓝 0 ∧ 0 < p.2) (fun p a q b => ?_) ⟨(univ, 1), by simp⟩
  · simp only [thinThicknessFilter, iInf_prod, iInf_and]; exact iInf_congr fun _ => iInf_comm
  refine ⟨(p.1 ∩ q.1, min p.2 q.2), ⟨inter_mem a.1 b.1, lt_min a.2 b.2⟩, ?_, ?_⟩ <;> rintro β ⟨a, b, c, d⟩ <;> refine ⟨a, b, ?_, ?_⟩ <;> grind

instance : thinThicknessFilter.NeBot := hasBasis_thinThicknessFilter.neBot_iff.2 fun {p} ⟨v, e⟩ => by
  obtain ⟨f, a, b, c, d⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (0 : Addr))) (isOpen_interior (s := p.1)).isClosed_compl
    (by simpa [mem_interior_iff_mem_nhds])
  exact ⟨_, (IsThickness.of_support f.continuous c).const_mul e.le, by simpa [a rfl], fun u => mul_le_of_le_one_right e.le (d u).2,
    fun u n => by simp [b fun m => n (interior_subset m)]⟩

theorem eventually_thin_le (p : 0 < c) : ∀ᶠ β in thinThicknessFilter, ∀ u, β u ≤ c :=
  hasBasis_thinThicknessFilter.eventually_iff.2 ⟨(univ, c), ⟨univ_mem, p⟩, fun _ h => h.2.2.1⟩

theorem eventually_thin_mul_le (C : ℝ) (p : 0 < c) : ∀ᶠ β in thinThicknessFilter, ∀ u, 0 < β u → C * β u ≤ c := by
  obtain ⟨d, q, l⟩ := exists_pos_mul_lt p (max C 0)
  filter_upwards [eventually_thin_le q] with β h u p
  grw [← l, ← h u, ← le_max_left]

theorem eventually_thin_mem {V : Set Addr} (h : V ∈ 𝓝 0) : ∀ᶠ β in thinThicknessFilter, ∀ u, 0 < β u → u ∈ V :=
  hasBasis_thinThicknessFilter.eventually_iff.2 ⟨(V, 1), ⟨h, one_pos⟩, fun _ h u p => by_contra fun n => (h.2.2.2 u n).not_gt p⟩

structure IsBoundedThickness (β : Addr → ℝ) : Prop extends IsThickness β where
  pos : 0 < β 0
  small (u) : 0 < β u → u ∈ Addr.small 1 1

theorem eventually_isBoundedThickness : ∀ᶠ β in thinThicknessFilter, IsBoundedThickness β := by
  filter_upwards [hasBasis_thinThicknessFilter.mem_of_mem (i := (univ, 1)) (by simp), eventually_thin_mem (Addr.small_mem_nhds one_ne_zero one_pos)]
    with β a b using ⟨a.1, a.2.1, b⟩

theorem IsBoundedThickness.const_mul (h : IsBoundedThickness β) (p : 0 < c) : IsBoundedThickness fun u => c * β u :=
  ⟨h.1.const_mul p.le, mul_pos p h.pos, fun u l => h.small u (pos_of_mul_pos_right l p.le)⟩

theorem IsBoundedThickness.inf (h : IsBoundedThickness β) (k : IsThickness A) (p : 0 < A 0) : IsBoundedThickness (β ⊓ A) :=
  ⟨h.1.inf k, lt_min h.pos p, fun u l => h.small u (lt_min_iff.1 l).1⟩

namespace Pattern
variable (p : Pattern K) (g h : Addrˣ) (u v : Addr) (s t s' t' τ : ℝ) (j : SitedFieldEmbedding K K') {P Q : Class K}

theorem ext {p q : Pattern K} (d : p.degree = q.degree) (h : p.height = q.height) (n : p.n = q.n) (t : ∀ a u, p.thick a u = q.thick (a.cast n) u)
    (s : ∀ a, p.sub a = q.sub (a.cast n)) (l : p.label = q.label) : p = q := by
  cases p; cases q; cases d; cases h; cases n; cases l; congr 1; exacts [funext₂ t, funext s]

@[simp] theorem pull_one : p.pull 1 0 = p := ext rfl rfl rfl (fun a _ => congrArg (p.thick a) (by simp)) (fun _ => rfl) rfl

theorem pull_pull : (p.pull h v).pull g u = p.pull (g * h) (u * h + v) :=
  ext rfl rfl rfl (fun a _ => congrArg (p.thick a) (by simp [add_mul, mul_assoc, add_assoc])) (fun _ => rfl) rfl

@[simp] theorem scale_zero : p.scale 0 0 = p := ext (by simp) (by simp) rfl (fun _ _ => rfl) (fun _ => rfl) rfl

theorem scale_scale : (p.scale s' t').scale s t = p.scale (s + s') (t + t') :=
  ext (by simp [Real.exp_add, mul_assoc]) (by simp [Real.exp_add, mul_assoc]) rfl (fun _ _ => rfl) (fun _ => rfl) rfl

theorem pull_scale : (p.scale s t).pull g u = (p.pull g u).scale s t := rfl

theorem _root_.SteinbergRankThree.Coordinates.log_modulus_mul : Real.log (modulus (g * h)) = Real.log (modulus g) + Real.log (modulus h) := by
  rw [map_mul, Real.log_mul (modulus_pos g).ne' (modulus_pos h).ne']

@[simp] theorem act_one : p.act 1 = p := by simp [act]

theorem act_mul : p.act (g * h) = (p.act h).act g := by simp only [act, pull_scale, pull_pull, scale_scale, log_modulus_mul, zero_mul, add_zero]

@[simp] theorem translate_one : p.translate 1 = p := by simp [translate]

theorem translate_mul : p.translate (g * h) = (p.translate h).translate g := by
  simp only [translate, pull_scale, pull_pull, scale_scale, log_modulus_mul, zero_mul, add_zero, neg_add]

theorem act_eq_scale : p.act h = (p.translate h).scale (Real.log (modulus h)) (Real.log (modulus h)) := by simp [act, translate, scale_scale]

theorem act_scale : (p.scale s t).act h = (p.act h).scale s t := by simp only [act, pull_scale, scale_scale, add_comm]

theorem translate_scale : (p.scale s t).translate h = (p.translate h).scale s t := by simp only [translate, pull_scale, scale_scale, add_comm]

theorem act_eq_pull {h} (e : modulus h = 1) : p.act h = p.pull h 0 := by simp [act, e]

theorem translate_eq_pull {h} (e : modulus h = 1) : p.translate h = p.pull h 0 := by simp [translate, e]

theorem map_pull : (p.pull g u).map j = (p.map j).pull g u := rfl
theorem map_scale : (p.scale s t).map j = (p.map j).scale s t := rfl
theorem map_act : (p.act h).map j = (p.map j).act h := rfl
theorem map_translate : (p.translate h).map j = (p.map j).translate h := rfl

theorem label_ext {a b : Label K ℝ} (e : ∀ V, a V = b V) (l : a.law = b.law) : a = b := by cases a; cases b; congr; exact funext e

theorem map_congr {p : Pattern K} (h : p.In P) {j k : SitedFieldEmbedding K K'} (e : ∀ X : K.Sub Unit, P X → j X = k X) : p.map j = p.map k :=
  ext rfl rfl rfl (fun _ _ => rfl) (fun a => e _ (h.sub a)) (label_ext (fun V => e _ (h.label V)) rfl)

theorem map_eq_self {p : Pattern K} (h : p.In P) {j : SitedFieldEmbedding K K} (e : ∀ X : K.Sub Unit, P X → j X = X) : p.map j = p :=
  ext rfl rfl rfl (fun _ _ => rfl) (fun a => e _ (h.sub a)) (label_ext (fun V => e _ (h.label V)) rfl)

theorem map_map (k : SitedFieldEmbedding K' K'') : (p.map j).map k = p.map (k.comp j) := rfl

theorem in_top : p.In ⊤ := ⟨fun _ => trivial, fun _ => trivial⟩

theorem exists_on : ∃ S : Set Site, S.Countable ∧ p.In (On S) :=
  let ⟨_, _, s, t, _, a, b⟩ := p.apart; ⟨_, s.union t, fun i => On.inl (a i), fun V => On.inr (b V)⟩

theorem degreeAt_pos : 0 < p.degreeAt τ := mul_pos (by positivity) p.degree_pos

theorem degree_le_degreeAt : p.degree ≤ p.degreeAt τ := le_mul_of_one_le_left p.degree_pos.le (by simp)

theorem degreeAt_mono : Monotone p.degreeAt := fun _ _ l => by have := p.degree_pos; unfold degreeAt; gcongr

theorem thickAt_anti : Antitone p.thickAt := fun _ _ l _ _ => by have := p.height_pos; unfold thickAt; gcongr

theorem isThickness_thickAt (a) : IsThickness (p.thickAt τ a) := ((p.isThickness a).sub_const (le_max_right ..)).const_mul p.height_pos.le

theorem isProblem (ζ : Fin 3 → F) : IsProblem (p.problem τ ζ) := ⟨finite_range _, forall_mem_range.2 (p.isThickness_thickAt τ)⟩

@[simp] theorem degreeAt_pull : (p.pull g u).degreeAt τ = p.degreeAt τ := rfl
@[simp] theorem degreeAt_map : (p.map j).degreeAt τ = p.degreeAt τ := rfl
@[simp] theorem degreeAt_scale : (p.scale s t).degreeAt τ = Real.exp s * p.degreeAt τ := mul_left_comm ..
@[simp] theorem thickAt_pull (a) : (p.pull g u).thickAt τ a = fun x => p.thickAt τ a (x * g + u) := rfl
@[simp] theorem thickAt_map (a) : (p.map j).thickAt τ a = p.thickAt τ a := rfl
@[simp] theorem thickAt_scale (a) : (p.scale s t).thickAt τ a = fun x => Real.exp t * p.thickAt τ a x := funext fun _ => mul_assoc ..

namespace In
variable {p} (i : p.In P)
include i

protected theorem pull : (p.pull g u).In P := ⟨i.1, i.2⟩
protected theorem scale : (p.scale s t).In P := ⟨i.1, i.2⟩
protected theorem act : (p.act h).In P := ⟨i.1, i.2⟩
protected theorem translate : (p.translate h).In P := ⟨i.1, i.2⟩
protected theorem mono (l : ∀ X : K.Sub Unit, P X → Q X) : p.In Q := ⟨fun a => l _ (i.1 a), fun V => l _ (i.2 V)⟩
protected theorem map {Q : Class K'} (l : ∀ X : K.Sub Unit, P X → Q (j X)) : (p.map j).In Q := ⟨fun a => l _ (i.1 a), fun V => l _ (i.2 V)⟩

end In

variable {σ : Scale} [Complete K] [AdicAction σ K]

theorem coord_mul : p.coord (g * h) = (p.translate h).coord g := by unfold coord; rw [translate_mul]

@[simp] theorem coord_one (z) : p.coord 1 z = p.value z 0 := by simp [coord]

theorem coord_eq_pull {g} (e : modulus g = 1) (z) : p.coord g z = (p.pull g 0).value z 0 := by rw [coord, p.translate_eq_pull e]

end SteinbergRankThree.Coordinates.Pattern
