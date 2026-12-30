import Gln.GaussianModel.QuaternionForms.Walls.Concave.Defs
import Gln.GaussianModel.QuaternionForms.Walls.Concave.Measures

noncomputable section
namespace QuaternionForms.Walls.Concave
open Variety Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

section
variable {Y : Type} {U : Set Y} {T T' T'' : (Y → ℝ≥0∞) → Prop} {ψ χ : Y → ℝ≥0∞} {u w : U → ℝ}

structure Lifts (ψ : Y → ℝ≥0∞) (u : U → ℝ) : Prop where
  nonneg (x) : 0 ≤ u x
  bounded : ∃ C : ℝ≥0, ∀ x, u x ≤ C
  eq (x : U) : ψ x = .ofReal (u x)

theorem lifts_of_le {C : ℝ≥0} (l : ∀ x : U, ψ x ≤ C) : Lifts ψ fun x : U => (ψ x).toReal :=
  ⟨by simp, ⟨C, fun x => ENNReal.toReal_le_coe_of_le_coe (l x)⟩, fun x => (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (l x))).symm⟩

theorem lifts_tr (ψ : Y → ℝ≥0∞) (C : ℝ≥0) : Lifts (fun x => min (ψ x) C) (tr (fun x : U => ψ x) C) := lifts_of_le fun _ => min_le_right ..
theorem lifts_one : Lifts (fun _ => (1 : ℝ≥0)) fun _ : U => 1 := ⟨by simp, ⟨1, by simp⟩, by simp⟩
theorem Lifts.toReal (a : Lifts ψ u) (x : U) : (ψ x).toReal = u x := by simp [a.eq, a.nonneg]

theorem Lifts.add : Lifts ψ u → Lifts χ w → Lifts (fun x => ψ x + χ x) fun x => u x + w x := fun ⟨p, ⟨C, c⟩, e⟩ ⟨q, ⟨D, d⟩, h⟩ =>
  ⟨fun x => add_nonneg (p x) (q x), ⟨C + D, fun x => add_le_add (c x) (d x)⟩, fun x => by rw [e, h, ENNReal.ofReal_add (p x) (q x)]⟩

protected theorem Lifts.min : Lifts ψ u → Lifts χ w → Lifts (fun x => min (ψ x) (χ x)) fun x => min (u x) (w x) := fun ⟨p, ⟨C, c⟩, e⟩ ⟨q, _, h⟩ =>
  ⟨fun x => le_min (p x) (q x), ⟨C, fun x => min_le_of_left_le (c x)⟩, by simp [e, h]⟩

theorem Lifts.mul (r : ℝ≥0) : Lifts ψ u → Lifts (fun x => r * ψ x) fun x => r * u x := fun ⟨p, ⟨C, c⟩, e⟩ =>
  ⟨fun x => mul_nonneg r.2 (p x), ⟨r * C, fun x => mul_le_mul_of_nonneg_left (c x) r.2⟩, by simp [e]⟩

inductive IsFiniteMinimum (T : (Y → ℝ≥0∞) → Prop) : (Y → ℝ≥0∞) → Prop
  | of {f} : T f → IsFiniteMinimum T f
  | min {f g} : IsFiniteMinimum T f → IsFiniteMinimum T g → IsFiniteMinimum T fun x => min (f x) (g x)

theorem IsFiniteMinimum.map (a : IsFiniteMinimum T ψ) (F : Y → ℝ≥0∞ → ℝ≥0∞) (m : ∀ x, Monotone (F x)) (h : ∀ f, T f → IsFiniteMinimum T' fun x => F x (f x)) :
    IsFiniteMinimum T' fun x => F x (ψ x) := by
  induction a with
  | of a => exact h _ a
  | min _ _ a b => simpa only [(m _).map_min] using a.min b

theorem IsFiniteMinimum.add (a : IsFiniteMinimum T ψ) (b : IsFiniteMinimum T' χ) (h : ∀ {f g}, T f → T' g → T'' fun x => f x + g x) : IsFiniteMinimum T'' fun x => ψ x + χ x :=
  a.map (fun x r => r + χ x) (fun _ _ _ _ => by dsimp; gcongr) fun f p => b.map (f · + ·) (fun _ _ _ _ => by dsimp; gcongr) fun _ q => .of (h p q)

theorem IsFiniteMinimum.exists_fin (a : IsFiniteMinimum T ψ) : ∃ (m : ℕ) (h : Fin m → Y → ℝ≥0∞), (∀ j, T (h j)) ∧ ∀ x, ψ x = ⨅ j, h j x := by
  induction a with
  | of a => exact ⟨1, _, fun _ => a, by simp⟩
  | min _ _ a b =>
    obtain ⟨m, f, a, e⟩ := a
    obtain ⟨n, g, b, h⟩ := b
    exact ⟨m + n, Fin.append f g, by simp [Fin.forall_fin_add, a, b], fun x => eq_of_forall_le_iff (by simp [Fin.forall_fin_add, e, h])⟩

end

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] {Z : Variety B R ι} {y : Pt B} [y.IsAnchored] {u : Z.space y → ℝ} {i : ι}

instance : IsCone (Z.coords y) where
  const c := (Coord.const c).mem
  add := by rintro _ _ ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact (Coord.add a b).mem
  mul := by rintro _ c ⟨_, a, rfl⟩; exact (Coord.const_mul a c).mem

theorem IsMin.lifts (a : IsMin (Z.coords y) u) : ∃ ψ, Lifts ψ u ∧ IsPot (Z.space y) ψ ∧ IsFiniteMinimum (Z.Coord y) ψ := by
  induction a with
  | tr C m => obtain ⟨h, a, rfl⟩ := m; exact ⟨_, lifts_tr h C, (Coord.isPot a).min (.const _), .min (.of a) (.of (.const C))⟩
  | add _ _ a b => obtain ⟨_, l, p, a⟩ := a; obtain ⟨_, k, q, b⟩ := b; exact ⟨_, l.add k, p.add q, a.add b .add⟩
  | min _ _ a b => obtain ⟨_, l, p, a⟩ := a; obtain ⟨_, k, q, b⟩ := b; exact ⟨_, l.min k, p.min q, a.min b⟩
  | @mul _ r _ n a =>
    obtain ⟨_, l, p, a⟩ := a
    lift r to ℝ≥0 using n
    exact ⟨_, l.mul r, p.const_mul (by simp), a.map (fun _ t => r * t) (fun _ _ _ _ => by dsimp; gcongr) fun _ c => .of (c.const_mul r)⟩

variable (Z y) in
def setup : Setup (Z.coords y) ι where
  Pot u := ∃ ψ, Lifts ψ u ∧ IsPot (Z.space y) ψ
  Proper i u := ∃ ψ n, Lifts ψ u ∧ Z.Proper y i n ψ
  θ i := tr (fun x => Z.depth i x) 1
  nonneg := fun ⟨_, l, _⟩ => l.1
  bounded := fun ⟨_, l, _⟩ => l.2
  measurable := fun ⟨_, l, p⟩ => by
    obtain ⟨w, -, s, e⟩ := p.exists_baire
    rw [← funext l.toReal]
    simp only [fun x : Z.space y => e x.2]
    exact (s.measurable.comp measurable_subtype_coe).ennreal_toReal
  potential_of_isMin a := a.lifts.imp fun _ h => ⟨h.1, h.2.1⟩
  potential_add := fun ⟨_, l, p⟩ ⟨_, k, q⟩ => ⟨_, l.add k, p.add q⟩
  potential_min := fun ⟨_, l, p⟩ ⟨_, k, q⟩ => ⟨_, l.min k, p.min q⟩
  dense {φ K} c k ε p := by
    have := isCompact_iff_compactSpace.1 k
    obtain ⟨F, e⟩ := ContinuousMap.exists_extension' (e := fun x : K => x.1.1)
      (Continuous.isClosedEmbedding (by fun_prop) (Subtype.val_injective.comp Subtype.val_injective)) ⟨fun x => φ x, by fun_prop⟩
    obtain ⟨f, g, a, b, l⟩ := Pt.exists_sub_near F.continuous p
    have t {f} (a : IsBasicPotential f) : ∃ ψ, Lifts ψ (fun x : Z.space y => f x) ∧ IsPot (Z.space y) ψ :=
      let ⟨C, c⟩ := (a.isContinuousPotential₂ (K := univ)).bounded
      ⟨_, ⟨fun _ => a.nonneg _, ⟨C.toNNReal, fun x => (c x trivial).trans C.le_coe_toNNReal⟩, fun _ => rfl⟩, a.isContinuousPotential₂.isPot⟩
    exact ⟨_, _, t a, t b, fun x m => (show F x = φ x from congrFun e ⟨x, m⟩) ▸ l x⟩
  continuous i := ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) (by simp)
  pos i x := ENNReal.toReal_pos (lt_min (x.2.2 i) one_pos).ne' (by simp)
  pot := fun ⟨_, _, l, p⟩ => ⟨_, l, p.isPot⟩
  proper_depth i := ⟨_, _, lifts_tr .., isProper_min one_pos⟩
  proper_add := fun ⟨_, _, l, p⟩ ⟨_, _, k, q⟩ => ⟨_, _, l.add k, p.add q⟩
  proper_smul := fun ⟨_, _, l, p⟩ q => ⟨_, _, l.mul _, p.const_mul q⟩
  proper_min := fun ⟨_, _, l, p⟩ ⟨_, k, q⟩ => ⟨_, _, l.min (lifts_one.add k), p.min_add one_pos q⟩

variable (Z y) in
def PosTerm (w : Pt R → ℝ≥0∞) : Prop := ∃ c > (0 : ℝ≥0), ∃ f, Z.Coord y f ∧ ∀ x ∈ Z.space y, w x = c + f x

theorem posTerm_one : PosTerm Z y fun _ => (1 : ℝ≥0) := ⟨1, one_pos, _, .zero, by simp⟩
theorem PosTerm.coord {w} : PosTerm Z y w → Z.Coord y w := fun ⟨c, _, _, a, e⟩ => ((Coord.const c).add a).congr fun x m => (e x m).symm

theorem PosTerm.add {w h} : PosTerm Z y w → Z.Coord y h → PosTerm Z y fun x => w x + h x := fun ⟨c, p, _, a, e⟩ b =>
  ⟨c, p, _, a.add b, fun x m => by simp only [e x m, add_assoc]⟩

theorem Setup.ProperMinimum.lifts (a : (setup Z y).ProperMinimum i u) :
    ∃ n > (0 : ℝ≥0), ∃ w, IsFiniteMinimum (PosTerm Z y) w ∧ Lifts (fun x => Min.min (n * Z.depth i x) (w x)) u := by
  induction a with
  | @depth n p => exact ⟨n, p, fun _ => n, .of ⟨n, p, _, .zero, by simp⟩, by convert (lifts_tr (Z.depth i) 1).mul n using 2 <;> simp [mul_min, setup]⟩
  | min _ b a =>
    obtain ⟨n, p, w, a, l⟩ := a
    obtain ⟨ψ, k, -, b⟩ := b.lifts
    exact ⟨n, p, _, a.min (.add (.of posTerm_one) b PosTerm.add), by simpa only [min_assoc] using l.min (lifts_one.add k)⟩
  | add _ _ a b =>
    obtain ⟨n, p, w, a, l⟩ := a
    obtain ⟨m, q, v, b, k⟩ := b
    have t (n) : IsFiniteMinimum (Z.Coord y) _ := .of ((Coord.depth i).const_mul n)
    refine ⟨n + m, add_pos p q, _, (a.add (t m) PosTerm.add).min ((b.add (t n) PosTerm.add).min (a.add b fun a b => a.add b.coord)), (l.add k).1, (l.add k).2,
      fun x => .trans ?_ ((l.add k).3 x)⟩
    simp only [min_add, add_min, ENNReal.coe_add, add_mul, min_assoc, add_comm (v _)]

theorem IsFiniteMinimum.proper {w} {n : ℝ≥0} (a : IsFiniteMinimum (PosTerm Z y) w) (p : 0 < n) : Z.Proper y i n fun x => Min.min (n * Z.depth i x) (w x) := by
  induction a with
  | of a => obtain ⟨c, q, f, a, e⟩ := a; exact ⟨p, c, q, f, a.isPot, fun x m => by rw [e x m]⟩
  | min _ _ a b => simpa only [min_self, ← inf_inf_distrib_left] using a.inf b

theorem proper_of_isMinimum {ψ} : Z.IsMinimum y i ψ → ∃ n, (Lifts ψ fun x : Z.space y => (ψ x).toReal) ∧ Z.Proper y i n ψ := by
  rintro ⟨n, b, m, c, h, p, q, t, e⟩
  refine ⟨n, lifts_of_le (C := b) fun x => by simp [e x x.2], ?_⟩
  suffices ∀ s : Finset (Fin m), Z.Proper y i n fun x => min (min (n * Z.depth i x) b) (s.inf fun a => c a + h a x) from
    (this .univ).congr fun x m => by simp only [e x m, Finset.inf_univ_eq_iInf]
  intro s
  induction s using Finset.induction with
  | empty => simpa using isProper_min_const p q
  | insert a s _ ih => exact (ih.min_add (t a).1 (t a).2.isPot).congr fun x _ => by simp only [Finset.inf_insert]; ac_rfl

theorem exists_isForm {K p δ f} (k : IsCompact K) (a : PolyhedralOn (Z.coords y) p K) (d : ∀ x ∈ K, |f x - p x| ≤ δ) (i) : ∃ ψ, Z.IsForm y K δ i f ψ := by
  obtain ⟨u, w, b, t, e⟩ := poly_of_polyhedral k a
  obtain ⟨v, -, c, h⟩ := (setup Z y).exists_proper i k ((setup Z y).potential_of_isMin b)
  obtain ⟨n, q, W, c, l⟩ := (c b).lifts
  obtain ⟨L, lin, o⟩ := ((term_const zero_le_one).add t).linear
  have e (x) (m : x ∈ K) : v x = L x + p x := by linarith [h x m, e x m, o x m]
  refine ⟨fun x => min (n * Z.depth i x) (W x), ?_, ?_, L, lin, fun x m => by rw [l.toReal, e x m, add_sub_cancel_left, abs_sub_comm]; exact d x m⟩
  · obtain ⟨m, g, b, e⟩ := c.exists_fin
    obtain ⟨C, s⟩ := l.bounded
    choose c p g a h using b
    refine ⟨n, C + 1, m, c, g, q, by positivity, fun j => ⟨p j, a j⟩, fun x m => ?_⟩
    simp only [← h _ x m, ← e]
    rw [min_right_comm, l.eq ⟨x, m⟩]
    exact (min_eq_left (ENNReal.ofReal_le_coe.2 ((s _).trans (by simp)))).symm
  · obtain ⟨n, g, b, h⟩ := Elem.polyhedralOn_add (f := L) ⟨0, fun _ => L, fun _ => lin, by simp⟩ a
    exact ⟨n, g, b, fun x m => ((l.toReal x).trans (e x m)).trans (h x m)⟩

section
variable {ψ : ι → Pt R → ℝ≥0∞}

instance finite_zerosOn : IsFiniteMeasure (Z.zerosOn y ψ) := by unfold zerosOn; infer_instance

theorem zerosOn_apply (A) : Z.zerosOn y ψ A = Z.zeros y ψ (Subtype.val '' A) := comap_subtype_coe_apply (Z.measurableSet_space y) ..

theorem inner_zerosOn : (Z.zerosOn y ψ).InnerRegular := by
  refine ⟨fun A m r l => ?_⟩
  obtain ⟨K, s, k, l⟩ := ((Z.measurableSet_space y).subtype_image m).exists_lt_isCompact (l.trans_eq (zerosOn_apply A))
  obtain ⟨K, t, rfl⟩ := subset_image_iff.1 s
  exact ⟨K, t, Subtype.isCompact_iff.2 k, by rwa [zerosOn_apply]⟩

theorem lintegral_zerosOn (f : Pt R → ℝ≥0∞) : ∫⁻ x, f x ∂Z.zerosOn y ψ = ∫⁻ x, f x ∂Z.zeros y ψ := by
  rw [zerosOn, lintegral_subtype_comap (Z.measurableSet_space y), Measure.restrict_eq_self_of_ae_mem ae_mem_space]

theorem Lifts.integral {f} (l : Lifts f u) (p : IsPot (Z.space y) f) : ∫ x, u x ∂Z.zerosOn y ψ = (∫⁻ x, f x ∂Z.zeros y ψ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall l.1) ((setup Z y).measurable ⟨f, l, p⟩).aestronglyMeasurable, ← lintegral_zerosOn]
  simp only [l.eq]

variable (Z y) in
def realZeros (u : ι → Z.space y → ℝ) : Measure (Z.space y) := Z.zerosOn y fun i => extend Subtype.val (fun x => .ofReal (u i x)) 0

theorem realZeros_eq {u : ι → Z.space y → ℝ} (l : ∀ i, Lifts (ψ i) (u i)) : realZeros Z y u = Z.zerosOn y ψ := by
  unfold realZeros zerosOn
  rw [zeros_congr (ψ' := ψ) fun i x m => ?_]
  exact (Subtype.val_injective.extend_apply _ _ ⟨x, m⟩).trans ((l i).eq _).symm

end

theorem isZeros [DecidableEq ι] : (setup Z y).IsZeros (realZeros Z y) := by
  refine ⟨fun _ => finite_zerosOn, fun {u} p i => ?_⟩
  choose ψ n l p using p
  have e {f w} (k : Lifts f w) : realZeros Z y (update u i w) = Z.zerosOn y (update ψ i f) := realZeros_eq (by grind)
  refine ⟨fun _ => finite_zerosOn, fun _ => inner_zerosOn, ?_, ?_, ?_, ?_⟩
  · rintro v w ⟨f, _, l, a⟩ ⟨g, _, k, b⟩
    ext A
    simp [e l, e k, e (w := v + w) (l.add k), zerosOn_apply, zeros_add (fun j _ => p j) a b]
  · rintro v r ⟨f, _, l, a⟩ q
    ext A
    simp [e l, e (w := (r : ℝ) • v) (l.mul r), zerosOn_apply, zeros_const_mul (fun j _ => p j) a q]
  · rintro v w ⟨f, _, l, a⟩ ⟨g, _, k, b⟩
    rw [e l, e k, l.integral a.isPot, k.integral b.isPot, reciprocity (fun j _ => p j) a b]
  rintro v _ C a ⟨h, c, rfl⟩
  obtain ⟨r, q, w, a, l⟩ := a.lifts
  have t {h} (c : Z.Coord y h) := posTerm_one.add c
  have k := l.min (lifts_one.add (lifts_tr h C))
  obtain ⟨m, g, b, d⟩ := (a.min (.of (t (.const C)))).exists_fin
  have P := (a.min ((IsFiniteMinimum.of (t c)).min (.of (t (.const C))))).proper (i := i) q
  simp only [← min_assoc, ← add_min] at P
  have W := walls (Z := Z) (y := y) (i := i) (n := update n i r) (ψ := update ψ i fun x => min (min (r * Z.depth i x) (w x)) ((1 : ℝ≥0) + min (h x) C))
    (fun j => by obtain rfl | n := eq_or_ne j i; exacts [by simpa only [update_self], by simpa [n] using p j]) (J := Option (Option (Fin m)))
    (w := fun j => j.elim (fun x => r * Z.depth i x) fun j => j.elim (fun x => (1 : ℝ≥0) + h x) g) none (by simp)
    (by rintro (_ | _ | j) n; exacts [(n rfl).elim, t c, b j]) fun x _ => by simp only [iInf_option, Option.elim, ← d, update_self, add_min]; ac_rfl
  rw [e k, zerosOn_apply]
  refine measure_mono_null ?_ (ae_iff.1 W)
  rintro _ ⟨x, ⟨c, s, t⟩, rfl⟩ W
  obtain ⟨j, n, z⟩ := W (some none) (continuousWithinAt_const.add ((continuousWithinAt_iff_continuousAt_domRestrict h x.2).2 c)).upperSemicontinuousWithinAt
    (by simpa using s.ne_top)
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ((lifts_one.add (lifts_tr h C)).1 x), ← l.eq, ← (lifts_one.add (lifts_tr h C)).eq, min_eq_left s.le,
    lt_min_iff] at t
  rcases j with _ | _ | j
  · exact t.1.not_ge z
  · exact n rfl
  · exact (lt_min t.2 (ENNReal.add_lt_add_left (by simp) s)).not_ge ((d x).trans_le (iInf_le_of_le j z))

theorem hasWalls [DecidableEq ι] {μ} (L : (setup Z y).AreLims (realZeros Z y) μ) : Z.HasWalls y fun c => (μ c).restrict (concaveSet (Z.coords y) c) := by
  refine ⟨L.isWalls isZeros, fun {ψ K A} a _ s => ?_⟩
  choose n l p using fun i => proper_of_isMinimum (a i).1
  rw [L.eq isZeros (fun i => ⟨_, _, l i, p i⟩) inner_zerosOn, realZeros_eq l]
  exact Measure.restrict_eq_self _ fun x m => Multiset.forall_mem_map_iff.2 fun i _ => ⟨K, s x m, (a i).2.concOn⟩

end QuaternionForms.Walls.Concave

namespace QuaternionForms.Variety
open Walls Walls.Concave

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] (Z : Variety B R ι) (y : Pt B) [y.IsAnchored]

theorem exists_form {x K} (m : K ∈ boxes (Z.coords y) x) :
    ∃ K' ∈ boxes (Z.coords y) x, K' ⊆ K ∧ ∀ i f, PolyhedralOn (Z.coords y) f K → ∃ ψ, Z.IsForm y K' 0 i f ψ :=
  let ⟨L, m, s, k, _⟩ := exists_box m
  ⟨L, m, s, fun i f ⟨n, l, a, e⟩ => exists_isForm (p := f) k ⟨n, l, fun j => Elem.linearOn_mono s (a j), fun x m => e x (s m)⟩ (by simp) i⟩

theorem exists_walls : ∃ μ, Z.HasWalls y μ := by
  classical
  obtain ⟨μ, L⟩ := (isZeros (Z := Z) (y := y)).exists_lims
  exact ⟨_, hasWalls L⟩

end QuaternionForms.Variety
