import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.HalfLevelBox
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.CompositeForm
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.FormAtTwoSizes
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PolesAndAgreement
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingSeparatesNumbers

noncomputable section

open Function Real Filter NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (ι : InfinitePlace B.E)

abbrev trueValue (q i : ℕ) (φ : Γ) : ℂ := B.emb (T.trace (φ ^ i)) ι / (√q : ℝ) ^ (i * T.w)

def error (S : W.Stage) {q : ℕ} (i : ℕ) (X : ℝ) (t n : ℕ) (v : S.Place q) : ℝ :=
  miss (S.atDepth v X) ((B.shift (M := T.M) t n).comp (T.rep t (S.frob v ^ i)).toAddMonoidHom)
    (vector ι T S t n (q ^ i * X)) (T.valueForm S t X) (seedMul B ι t (trueValue T ι q i (S.frob v)))

structure Pair where
  S : W.Stage
  (k n q i : ℕ)
  X : ℝ
  k_pos : 1 ≤ k
  k_le_n : k ≤ n
  n_le : (2 * n : ℕ) ≤ log X ^ 3
  prime : q.Prime
  good : q ∉ W.bad
  large : FibrePointBoxesNoise.IsLarge W X
  sees : T.Sees S (q ^ i * X)

namespace Pair

def filter : Filter (Pair T) where
  sets := {s | ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ i, ∀ᶠ X in atTop, ∀ p : Pair T, p.q = q → p.i = i → p.X = X → p ∈ s}
  univ_sets := by simp
  sets_of_superset h le q a b i := (h q a b i).mono fun _ k c e f g => le (k c e f g)
  inter_sets h h' q a b i := ((h q a b i).and (h' q a b i)).mono fun _ k c e f g => ⟨k.1 c e f g, k.2 c e f g⟩

variable {T} (l : Filter (Pair T))

theorem eventually_iff {Q : Pair T → Prop} : (∀ᶠ p in filter T, Q p) ↔ ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ i,
    ∀ᶠ X in atTop, ∀ p : Pair T, p.q = q → p.i = i → p.X = X → Q p := .rfl

def scale : Scale (Pair T) := .power l (fun p => p.k) fun p => mod_cast p.k_pos

variable (T) in
abbrev Place := Σ p : Pair T, p.S.Place p.q

abbrev places : Scale (Place T) := (scale l).average fun p => p.S.Place p.q

abbrev Elements := Fine.Elements (places l) (P := fun j => j.1.S.toPoints) fun j => j.1.S.atDepth j.2 j.1.X

theorem le_high (p : Pair T) : p.X ≤ p.q ^ p.i * p.X :=
  le_mul_of_one_le_left p.large.pos.le (one_le_pow₀ (mod_cast p.prime.pos))

def Sizes (t n : Pair T → ℕ) : Prop := ∀ p, p.k ≤ t p ∧ t p ≤ 2 * p.k ∧ t p ≤ n p ∧ n p ≤ 2 * p.n

variable (T) in
theorem single : Sizes (T := T) k n := fun p => by have := p.k_le_n; omega

variable (T) in
theorem double : Sizes (T := T) (2 * ·.k) (2 * ·.k) := fun p => by have := p.k_le_n; dsimp only; omega

variable {t n : Pair T → ℕ} (h : Sizes t n)

abbrev low (p : Pair T) : Case T :=
  ⟨p.S, t p, n p, p.q, p.X, p.X, p.k_pos.trans (h p).1, (h p).2.2.1, (Nat.cast_le.2 (h p).2.2.2).trans p.n_le,
    p.prime, p.good, p.large.1, p.large.2, p.sees.mono p.le_high⟩

abbrev high (p : Pair T) : Case T :=
  ⟨p.S, t p, n p, p.q, p.q ^ p.i * p.X, p.X, (p.low h).k_pos, (h p).2.2.1,
    (p.low h).n_le.trans (pow_le_pow_left₀ (log_nonneg p.large.1) (log_le_log p.large.pos p.le_high) 3),
    p.prime, p.good, p.large.1.trans p.le_high, fun _ bad => (p.large.2 _ bad).trans_le p.le_high, p.sees⟩

abbrev lower : (places l).Marked fun j => j.1.S.toModel := fibrePointNoiseMarked (places l) (·.1.low (single T)) fun _ => le_rfl

abbrev upper : (places l).Marked fun j => j.1.S.toModel := readMarked (places l) (·.1.high (single T)) fun _ => le_rfl

theorem tendsto_low : Tendsto (low h) (filter T) (Case.filter T) := fun _ mem q prime good _ =>
  (mem q prime good 1 one_pos).mono fun _ k p a _ b => k (p.low h) a b (one_mul _).le

theorem tendsto_high : Tendsto (high h) (filter T) (Case.filter T) := fun _ mem q prime good i => by
  have pos : (0 : ℝ) < q ^ i := by have := prime.pos; positivity
  filter_upwards [(tendsto_id.const_mul_atTop pos).eventually (mem q prime good _ (inv_pos.2 pos))]
  rintro _ k p rfl rfl rfl
  exact k (p.high h) rfl rfl (inv_mul_cancel_left₀ pos.ne' _).le

include h

theorem Sizes.self : Sizes t t := fun p => by have := h p; omega

theorem Sizes.bounded : (places l).Bounded fun j => t j.1 :=
  Scale.bounded_of_le 2 fun j => show (t j.1 : ℝ) ≤ 2 * j.1.k from mod_cast (h j.1).2.1

variable {l} (hl : l ≤ filter T)
include hl

theorem pulls_low : (Case.scale T).Pulls (scale l) (low h) :=
  fun {_} => Scale.pulls_power ((tendsto_low h).mono_left hl) fun p => mod_cast (h p).2.1

theorem pulls_high : (Case.scale T).Pulls (scale l) (high h) :=
  fun {_} => Scale.pulls_power ((tendsto_high h).mono_left hl) fun p => mod_cast (h p).2.1

theorem isSection_form : (places l).IsSection (fun j => j.1.S.atDepth j.2 j.1.X) (fun _ => .fst _ _)
    fun j => T.valueForm j.1.S (t j.1) j.1.X := by
  have := ((isTightFor_valueForm T).isSection (β := fun c (v : c.S.Place c.q) => c.S.atDepth v c.δ)
    (small_pole_valueForm T)).pull (Scale.Pulls.average (pulls_low h hl))
  exact this

theorem isSection_vector : (places l).IsSection (fun j => j.1.S.atDepth j.2 j.1.X) (fun _ => .snd _ _)
    fun j => vector ι T j.1.S (t j.1) (t j.1) (j.1.q ^ j.1.i * j.1.X) := by
  have := ((isTightFor_vector T ι).isSection (β := fun c (v : c.S.Place c.q) => c.S.atDepth v c.δ)
    (small_pole_vector T ι)).pull (Scale.Pulls.average (pulls_high h hl))
  exact this

variable (E : Elements l)

theorem value_error : (E.value fun j => error T ι j.1.S j.1.i j.1.X (t j.1) (n j.1) j.2) =
    (E.entropy fun j => B.Digits (t j.1)) - E.dim (E.agreeing
      (E.groupOn (fun j => vector ι T j.1.S (t j.1) (n j.1) (j.1.q ^ j.1.i * j.1.X)) fun j =>
        ((B.shift (M := T.M) (t j.1) (n j.1)).comp (T.rep (t j.1) (j.1.S.frob j.2 ^ j.1.i)).toAddMonoidHom).prodMap (.id _))
      (E.group fun j => T.valueForm j.1.S (t j.1) j.1.X)
      (E.mul (fun j => t j.1) fun j => Pi.single ι (trueValue T ι j.1.q j.1.i (j.1.S.frob j.2)))) ∧
    (places l).IsCrudeSubgroupOn (fun j => ((B.shift (M := T.M) (t j.1) (n j.1)).comp
      (T.rep (t j.1) (j.1.S.frob j.2 ^ j.1.i)).toAddMonoidHom).prodMap (.id (B.Digits (t j.1))))
      fun j => vector ι T j.1.S (t j.1) (n j.1) (j.1.q ^ j.1.i * j.1.X) := by
  have := (h.bounded l).moderate_level B T.M
  have := (h.bounded l).moderate_level B B.Adic
  have pulls : (Case.scale T).Pulls (places l) (·.1.high h) := fun s => (pulls_high h hl s).average
  obtain ⟨a, b, c⟩ := isApproxSubgroupOn_markVector T ι
  have crude := Scale.IsCrudeSubgroupOn.mk (a.pull _ pulls) (b.pull _ pulls) (c.pull _ pulls)
  refine and_iff_right_of_imp (fun crude => ?_) |>.2 (crude.of_range _ fun j x => ⟨(_, x.2), rfl⟩)
  have hom := (places l).isAlmostHom_mul (fun j => (Pi.single ι (trueValue T ι j.1.q j.1.i (j.1.S.frob j.2)) : B.Space))
    (fun j => t j.1) fun j => t j.1
  have graph := (hom.represents_graph (P := fun j => j.1.S.toPoints)).isCrudeSubgroup
  have eq := E.group_graphOf_mul (fun j => t j.1) fun j => (Pi.single ι (trueValue T ι j.1.q j.1.i (j.1.S.frob j.2)) : B.Space)
  unfold Points.graphOf at graph eq
  rw [← E.value_agreement crude (fun j => (B.shift_injective (M := T.M) (h j.1).2.2.1).comp (T.act _ _).injective)
    (isSection_form h hl).isCrudeSubgroup graph eq]
  exact E.value_sub _ _

theorem exists_maps : ∃ f u, E.IsDefHom f ∧ E.IsDefHom u ∧
    E.IsFormOf (lower l) (fun j => t j.1) (fun j _ v => T.ρ (j.1.S.frob v) T.vec)
      (fun j p v => T.formSlope j.1.X p (j.1.S.frob v)) f ∧
    E.IsVectorOf (upper l) (fun j => t j.1) (fun j _ v => T.reader.form ((j.1.S.frob j.2 ^ j.1.i)⁻¹ * j.1.S.frob v))
      (fun j _ v => slope ι T.w (j.1.q ^ j.1.i * j.1.X) (T.trace (j.1.S.frob v))) u ∧
    (E.value fun j => error T ι j.1.S j.1.i j.1.X (t j.1) (t j.1) j.2) =
      E.rank (f.comp u - E.mul (fun j => t j.1) fun j => Pi.single ι (trueValue T ι j.1.q j.1.i (j.1.S.frob j.2))) := by
  have := (h.bounded l).moderate_level B T.M
  have := (h.bounded l).moderate_level B B.Adic
  have form := isSection_form h hl
  have vec := isSection_vector ι h hl
  obtain ⟨f, _, hf⟩ := form.exists_form E
  obtain ⟨u, _, hu⟩ := vec.exists_vector E
  let back := E.map fun j => (T.rep (t j.1) (j.1.S.frob j.2 ^ j.1.i)⁻¹).toAddMonoidHom
  have inv (x y) : y = E.map (fun j => (T.rep (t j.1) (j.1.S.frob j.2 ^ j.1.i)).toAddMonoidHom) x ↔ back y = x := by
    constructor <;> rintro rfl
    · exact E.map_map_eq_self (fun j => (T.rep _).inv_self_apply _) _
    · exact (E.map_map_eq_self (fun j => (T.rep _).self_inv_apply _) _).symm
  obtain ⟨crude, mem⟩ := relabel_spec E vec.isCrudeSubgroup (fun j => markAct T.toAdicRep (t j.1) (t j.1) (j.1.S.frob j.2 ^ j.1.i)⁻¹)
    (fun j => (T.rep (t j.1) (j.1.S.frob j.2 ^ j.1.i)).toAddMonoidHom.prodMap (.id _))
    fun j x => by rw [markAct_symm_apply, inv_inv]; rfl
  have above := isUpper_vector ι (places l) (·.1.high (single T)) (fun _ => le_rfl) (fun j => t j.1) (fun j => t j.1)
    (fun j => (j.1.S.frob j.2 ^ j.1.i)⁻¹) fun _ => le_rfl
  simp only [value_self] at above
  refine ⟨f, back.comp u, ‹_›, inferInstance, ⟨_, ?_, form.isCrudeSubgroup, hf⟩, ⟨_, above, crude, fun x z => ?_⟩, ?_⟩
  · refine (lower l).isLower (x := fun j p v => graphNoiseFibrePoint j.1.S.toPoints (t j.1) (T.ρ (j.1.S.frob v) T.vec)
      (T.coord (j.1.S.frob v)) (B.mul (T.formSlope j.1.X p (j.1.S.frob v)) (t j.1) (t j.1)))
      (fun j => T.isBarycentre_lower j.1.S j.1.large.pos fun p g =>
        graphNoiseFibrePoint j.1.S.toPoints (t j.1) (T.ρ g T.vec) (T.coord g) (B.mul (T.formSlope j.1.X p g) (t j.1) (t j.1))) fun x => ?_
    exact FibrePointBoxesNoise.represents_graph (T := T) (fun j : Place T => j.1.S.toPoints) (fun j => j.1.S.frob (x.v j))
      ((places l).isAlmostHom_mul (fun j => T.formSlope j.1.X (x.p j) (j.1.S.frob (x.v j))) (fun j => t j.1) fun j => t j.1)
  · simp only [mem, E.prodMap_map, E.fst_pair, E.snd_pair, E.id_map, hu, inv, AddMonoidHom.comp_apply]
  obtain ⟨eq, _⟩ := value_error ι h.self hl E
  have := form.isCrudeSubgroup
  have self : (fun j : Place T => B.shift (M := T.M) (t j.1) (t j.1)) = fun _ => .id _ :=
    funext fun j => AddMonoidHom.ext (B.shift_self (M := T.M))
  rw [eq, E.dim_agreeing _ _ _ (back.comp u) f, sub_sub_cancel]
  · simp only [E.mem_groupOn, E.prodMap_map, E.fst_pair, E.snd_pair, E.comp_map, self, E.id_map, hu, inv,
      AddMonoidHom.comp_apply, implies_true]
  · exact AddSubgroup.ext (E.forall_pair.2 fun x r => by rw [hf, E.mem_graph, E.fst_pair, E.snd_pair])

theorem value_error_le : (E.value fun j => error T ι j.1.S j.1.i j.1.X (t j.1) (n j.1) j.2) ≤
    E.value fun j => error T ι j.1.S j.1.i j.1.X (t j.1) (t j.1) j.2 := by
  have := (h.bounded l).moderate_level B T.M
  have := (h.bounded l).moderate_level B B.Adic
  have := (isSection_form h hl).isCrudeSubgroup
  obtain ⟨eq, _⟩ := value_error ι h hl E
  obtain ⟨eq', _⟩ := value_error ι h.self hl E
  have arrow := (arrow_vector ι Case.n Case.k_le_n).pull (T := places l) (·.1.high h) fun s => (pulls_high h hl s).average
  rw [eq, eq']
  refine sub_le_sub_left (E.dim_mono (inf_le_inf_right _ fun x mem => ?_)) _
  have := arrow.map_mem (E := E) (fun j => (B.shift (M := T.M) (t j.1) (n j.1)).prodMap (.id _)) ((E.mem_groupOn).1 mem)
  refine E.mem_groupOn.2 (Set.mem_of_eq_of_mem (E.map_map _ (fun j a => ?_) x).symm this)
  simp only [AddMonoidHom.coe_prodMap, Prod.map, AddMonoidHom.comp_apply, B.shift_self, AddMonoidHom.id_apply]

end Pair

end FontaineMazurTheory.Fine.HalfLevelBoxReading
