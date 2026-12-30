import Gln.GaussianModel.Varieties.Descent.Qubits
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Slices GaussianFoundations GaussianFoundations.Laurent Filter Topology Function
variable {F F' : Type} [OpField F] [OpField F'] {S S' : Set Site} (q : ℕ → Fin 2 → Fin 2 → F) (μ : ℕ → F)

def arrows : Option (Bool × Fin 2 × Fin 2) → F
  | none => q 0 1 0 * pack (q <| · + 1) μ
  | some (false, a, b) => q 0 0 0 * q 1 a b
  | some (true, a, b) => q 0 0 0 * pack (q <| · + 1) (fun j => q (j + 2) a b)

def vertices : F := q 0 0 0 * 1 + q 0 1 1 * pack (q <| · + 1) μ

variable (S S') in
structure IsCode : Prop extends Qubits S' q where
  countable : (S ∪ S').Countable
  disjoint : Disjoint S S'
  marks (j) : Lies S (μ j)
  idem (j) : μ j * μ j = μ j

namespace IsCode
variable {q μ} (h : IsCode S S' q μ) {f x y : F} {X U V : Submodule F F}
include h

theorem commute_mark (i a b j) : Commute (q i a b) (μ j) := ((h.lies ..).apart (h.marks j) h.disjoint.symm).commute
theorem mark_cell (i j) : Commute (μ i) (cell (q <| · + 1) j) := commute_cell (fun _ _ _ => (h.commute_mark ..).symm) j
theorem head_tail (a b i c d) : Commute (q 0 a b) (q (i + 1) c d) := h.commute _ _ _ _ (by simp)
theorem head_pack (a b) : Commute (q 0 a b) (pack (q <| · + 1) μ) := commute_pack (h.head_tail a b) (h.commute_mark 0 a b)

theorem block (k : ∀ a b, Commute (q 0 a b) x) (a b c d y) : q 0 a b * x * (q 0 c d * y) = if b = c then q 0 a d * (x * y) else 0 := by
  simp [(k ..).symm.mul_mul_mul_comm, (h.units 0).mul]

theorem map_arrows (φ : F →+* F') (c : Continuous φ) : φ ∘ arrows q μ = arrows (fun i a b => φ (q i a b)) (φ <| μ ·) := by
  funext j; rcases j with _ | ⟨_ | _, a, b⟩ <;> simp [arrows, h.tail.map_pack φ c]

theorem map_vertices (φ : F →+* F') (c : Continuous φ) : φ (vertices q μ) = vertices (fun i a b => φ (q i a b)) (φ <| μ ·) := by
  simp [vertices, h.tail.map_pack φ c]

theorem map (φ : F →ₒ F') : IsCode S S' (fun i a b => φ (q i a b)) (φ <| μ ·) :=
  ⟨⟨fun i => isUnits_map (h.units i) φ.toRingHom, fun _ _ _ _ n => (h.commute _ _ _ _ n).map φ, by simpa using h.lies⟩, h.countable, h.disjoint, by simpa using h.marks,
    by simp [← map_mul, h.idem]⟩

theorem smul (g : Laurent.Sym) : IsCode (g '' S) (g '' S') (fun i a b => g • q i a b) (g • μ ·) :=
  ⟨⟨fun i => isUnits_map (h.units i) (MulSemiringAction.toRingHom _ _ g), fun _ _ _ _ n => (h.commute _ _ _ _ n).map (MulSemiringAction.toRingHom _ _ g),
    fun _ _ _ => (h.lies ..).image g⟩, Set.image_union .. ▸ h.countable.image g, Set.disjoint_image_of_injective g.injective h.disjoint, fun j => (h.marks j).image g,
    by simp only [← smul_mul', h.idem, implies_true]⟩

theorem lies_all : Lies (S ∪ S') (arrows q μ) ∧ Lies (S ∪ S') (vertices q μ) := by
  have a i a b : q i a b ∈ lying F (S ∪ S') := (h.lies ..).mono Set.subset_union_right
  have b {y} := pack_mem (y := y) (isClosed_lying _) (a <| · + 1)
  have c := b fun j => (h.marks j).mono Set.subset_union_left
  refine ⟨lies_pi.2 ?_, add_mem (mul_mem (a ..) (one_mem _)) (mul_mem (a ..) c)⟩
  rintro (_ | ⟨_ | _, _, _⟩)
  exacts [mul_mem (a ..) c, mul_mem (a ..) (a ..), mul_mem (a ..) (b fun _ => a ..)]

theorem hom (c : ∀ i a b, Commute f (q i a b)) (k : ∀ j, f ∈ keeping (F ∙ μ j)) :
    vertices q μ * f * vertices q μ = vertices q μ * f ∧ ∀ j, Commute (arrows q μ j) (vertices q μ * f) := by
  have m : pack (q <| · + 1) μ * f * pack (q <| · + 1) μ = pack (q <| · + 1) μ * f := by
    refine (((h.tail.hasSum μ).mul_right f).mul_right _).unique (((h.tail.hasSum μ).mul_right f).congr_fun fun j => ?_)
    have c := (h.mark_cell j j).mul_left (commute_cell (c <| · + 1) j)
    rw [mul_assoc _ _ f, ← c.eq, mul_assoc, h.tail.cell_mul_pack, ← (h.mark_cell ..).eq, ← mul_assoc, (projects_span (h.idem j)).keeping_iff.1 (k j)]
  have b := h.block fun a b => (c 0 a b).symm
  have b' := h.block fun a b => (h.head_pack a b).mul_right (c 0 a b).symm
  rw [show vertices q μ * f = q 0 0 0 * f + q 0 1 1 * (pack (q <| · + 1) μ * f) by simp [vertices, add_mul, mul_assoc]]
  have top {y} (k : ∀ a b, Commute (q 0 a b) y) (l : Commute f y) : Commute (q 0 0 0 * y) (q 0 0 0 * f + q 0 1 1 * (pack (q <| · + 1) μ * f)) := by
    simp [commute_iff_eq, mul_add, add_mul, b, b', h.block k, l.eq]
  refine ⟨by simp only [vertices, mul_add, add_mul, b, b']; simp [m], ?_⟩
  rintro (_ | ⟨_ | _, i, j⟩)
  exacts [by simp [arrows, commute_iff_eq, mul_add, add_mul, b, b', h.block h.head_pack, m], top (h.head_tail · · 0 i j) (c ..),
    top (fun a b => commute_pack (h.head_tail a b) fun _ => h.head_tail ..) (commute_pack (c <| · + 1) fun _ => c ..)]

theorem vertices_idem : vertices q μ * vertices q μ = vertices q μ := by simpa using (h.hom (f := 1) (by simp) (by simp)).1
theorem isHom : IsHom (S ∪ S') (arrows q μ) (vertices q μ) := ⟨h.lies_all.2, by simpa using (h.hom (f := 1) (by simp) (by simp)).2⟩

theorem near_made (d : Definable (ratWords (S ∪ S') (arrows q μ)) X) : Near (Made (F ∙ μ ·) (withQubits q .univ (lying F (S ∪ S')ᶜ))) (img X (vertices q μ)) := by
  set Λ := withQubits q .univ (lying F (S ∪ S')ᶜ)
  let t j := cell (q <| · + 1) j * μ j
  have tc i j : t i * cell (q <| · + 1) j = if i = j then t j else 0 := by by_cases i = j <;> simp [t, (h.mark_cell ..).right_comm, h.tail.cell_mul, *]
  have tt i j : t i * t j = if i = j then t j else 0 := by rw [← mul_assoc, tc]; simp [t, mul_assoc, h.idem]
  have ht j a b : Commute (q 0 a b) (t j) := (h.commute_head ..).mul_right (h.commute_mark ..)
  have mc j : cell (q <| · + 1) j ∈ Λ := cell_mem fun _ _ a b => qubit_mem a b
  let p (s : Finset ℕ) := q 0 0 0 * 1 + q 0 1 1 * ∑ j ∈ s, t j
  have b₁ := h.block (x := 1) (by simp)
  have b₂ s := h.block (x := ∑ j ∈ s, t j) fun a b => .sum_right _ _ _ fun j _ => ht j a b
  let B : Subring F := {
    carrier := {b | ∃ c ∈ Λ, ∀ᶠ s in atTop, Commute (p s) b ∧ p s * b = p s * c}
    zero_mem' := ⟨0, by simp⟩
    one_mem' := ⟨1, by simp⟩
    add_mem' := fun ⟨_, m, a⟩ ⟨_, n, b⟩ => ⟨_, add_mem m n, by filter_upwards [a, b] with s a b using ⟨a.1.add_right b.1, by simp [mul_add, a, b]⟩⟩
    neg_mem' := fun ⟨_, m, a⟩ => ⟨_, neg_mem m, by simpa using a⟩
    mul_mem' := fun ⟨_, m, a⟩ ⟨_, n, b⟩ => ⟨_, mul_mem m n, by
      filter_upwards [a, b] with s a b using ⟨a.1.mul_right b.1, by rw [a.1.left_comm, b.2, ← a.1.left_comm, ← mul_assoc, a.2, mul_assoc]⟩⟩ }
  have top {y} (m : y ∈ Λ) (k : ∀ a b, Commute (q 0 a b) y) : q 0 0 0 * y ∈ B :=
    ⟨_, mul_mem (qubit_mem 0 0) m, .of_forall fun s => ⟨by simp only [commute_iff_eq, p, mul_add, add_mul, b₁, b₂, h.block k]; simp, rfl⟩⟩
  have sum {x y} (k : ∀ j, x * (cell (q <| · + 1) j * y j) ∈ B) : x * pack (q <| · + 1) y ∈ B.topologicalClosure :=
    mem_closure_of_tendsto ((h.tail.hasSum y).mul_left x) (.of_forall fun _ => B.sum_mem fun j _ => k j)
  intro η pos
  obtain ⟨_, ⟨T, rfl⟩, close⟩ := near_definable (B := B) (d.mono <| words_le (by
    rintro (_ | ⟨_ | _, a, b⟩)
    · refine sum fun j => ⟨q 0 1 0 * _, mul_mem (qubit_mem 1 0) (mc j), (eventually_ge_atTop {j}).mono fun s l => ?_⟩
      change _ * (_ * t j) = _ * t j * _ ∧ _ * (_ * t j) = _
      simp only [p, mul_add, add_mul, b₁, b₂, h.block (ht j)]
      simp [Finset.sum_mul, Finset.mul_sum, tt, tc, l (Finset.mem_singleton_self j)]
    · exact subset_closure (top (qubit_mem a b) (h.head_tail · · 0 a b))
    · exact sum fun j => top (mul_mem (mc j) (qubit_mem a b)) fun _ _ => (h.commute_head ..).mul_right (h.head_tail ..)) fun c l => by
      have k {x : F} (o : Lies (S ∪ S') x) := (o.apart l disjoint_compl_right).commute
      have k' i a b := k ((h.lies i a b).mono Set.subset_union_right)
      exact subset_closure ⟨c, mem_words l, .of_forall fun s => ⟨((k' ..).mul_left (.one_left _)).add_left ((k' ..).mul_left (.sum_left _ _ _ fun j _ =>
        (commute_cell (fun _ _ _ => (k' ..).symm) j).symm.mul_left (k ((h.marks j).mono Set.subset_union_left)))), rfl⟩⟩) _ (half_pos pos)
  choose c m e using fun b : B => b.2
  obtain ⟨s, a, b, l⟩ := ((eventually_all.2 fun a => e (T.out a)).and <| (eventually_all.2 fun a => eventually_all.2 fun k => e (T.eqs a k)).and <|
    (tendsto_iff_norm_sub_tendsto_zero.1 ((Tendsto.const_mul (q 0 1 1) (h.tail.hasSum μ)).const_add (q 0 0 0 * 1))).eventually_le_const (half_pos pos)).exists
  refine ⟨img (T.space B.subtype) (p s), ?_, add_halves η ▸ (close.img _).trans
    ⟨(relDim_img_img_le_norm_sub ..).trans ((norm_sub_rev ..).trans_le l), (relDim_img_img_le_norm_sub ..).trans l⟩⟩
  have base (s) : Made (F ∙ μ ·) Λ (F ∙ p s) := by
    induction s using Finset.induction with
    | empty => simpa [p, img_top] using Made.top.img (Λ := Λ) (qubit_mem (i := 0) 0 0)
    | insert j s n ih =>
      convert (Made.img (.mark j) (mul_mem (qubit_mem (i := 0) 1 1) (mc j))).sup ih
      have x : p (insert j s) = q 0 1 1 * t j + p s := by simp [p, n, mul_add, add_left_comm]
      have y : q 0 1 1 * t j ∈ F ∙ p (insert j s) := Ideal.mem_span_singleton'.2 ⟨q 0 1 1 * t j, by simp only [p, mul_add, h.block (ht j)]; simp [Finset.mul_sum, tt]⟩
      rw [img_span, ((h.commute_mark ..).symm.mul_right (h.mark_cell ..)).eq, mul_assoc]
      simp only [le_antisymm_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem]
      exact ⟨x ▸ Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _), y,
        (add_mem_cancel_left y).1 (x ▸ Submodule.mem_span_singleton_self _)⟩
  refine (Made.solve (c <| T.out ·) (fun k a => c (T.eqs a k)) (fun _ => base s) (fun _ => m _) fun _ _ => m _).congr fun x => ?_
  have o (v : T.ι → F) : ∑ i, v i * p s * c (T.out i) = (∑ i, v i * T.out i) * p s := by simp only [Finset.sum_mul, mul_assoc, ← (a _).2, (a _).1.eq]
  have z (v : T.ι → F) k : ∑ i, v i * p s * c (T.eqs i k) = (∑ i, v i * T.eqs i k) * p s := by simp only [Finset.sum_mul, mul_assoc, ← (b ..).2, (b ..).1.eq]
  have i : p s * p s = p s := by simp only [p, mul_add, add_mul, b₁, b₂]; simp +contextual [Finset.sum_mul_sum, tt]
  simp only [mem_solve, mem_img, System.mem_space, Ideal.mem_span_singleton', Subring.subtype_apply]
  refine ⟨fun ⟨v, m, e, r⟩ => ?_, fun ⟨_, ⟨v, e, r⟩, r'⟩ => ⟨(v · * p s), by simp, by simp [z, e], by rw [o, r, r']⟩⟩
  choose w m using m
  obtain rfl := funext m
  exact ⟨_, ⟨(w · * p s), by simpa only [mul_assoc, (b ..).2] using e, rfl⟩, by rw [← o]; simpa only [mul_assoc _ _ (p s), i] using r⟩

theorem split (x y : F) : ∑ a, x * q 0 a 0 * (q 0 0 a * y) = x * y := by
  simp [-Fin.sum_univ_two, ← mul_assoc, mul_assoc x (q ..) (q ..), (h.units 0).mul, ← Finset.sum_mul, ← Finset.mul_sum, (h.units 0).sum]

theorem head_mem (Λ) : q 0 0 0 ∈ words (arrows q μ) Λ := by
  simpa only [arrows, ← Finset.mul_sum, (h.units 1).sum, mul_one] using sum_mem (t := .univ) fun a _ => arrow_mem_words (arrows q μ) Λ (some (false, a, a))

theorem entry_mem {Λ : Set F} (o : ∀ c ∈ Λ, Lies S'ᶜ c) (m : f ∈ withQubits q .univ Λ) : ∀ a b, q 0 0 a * f * q 0 b 0 ∈ words (arrows q μ) Λ := by
  have z := arrow_mem_words (arrows q μ) Λ
  set B := words (arrows q μ) Λ
  have u := h.units 0
  have one : q 0 0 0 ∈ B := h.head_mem Λ
  let C : Subring F := {
    carrier := {x | ∀ a b, q 0 0 a * x * q 0 b 0 ∈ B}
    zero_mem' := by simp
    one_mem' := by simp [u.mul, one]
    add_mem' x y a b := by simpa only [mul_add, add_mul] using add_mem (x a b) (y a b)
    neg_mem' x := by simpa using x
    mul_mem' {x y} m n a b := by
      rw [← mul_assoc, mul_assoc, ← h.split]; exact sum_mem fun c _ => mul_mem (m a c) (mul_assoc (q ..) .. ▸ n c b) }
  have diag {x} (c : ∀ a b, Commute (q 0 a b) x) (m : q 0 0 0 * x ∈ B) : x ∈ C := fun a b => by
    rw [(c ..).symm.right_comm, u.mul]; split <;> simp [m]
  have tower i : ∀ a b, q (i + 1) a b ∈ C := by
    induction i using Nat.strong_induction_on with | _ i ih
    intro a b
    obtain _ | j := i; · exact diag (h.head_tail · · 0 a b) (z (some (false, a, b)))
    replace ih i (l : i ≤ j) := ih i (by omega)
    simpa using h.tail.of_cell (p := (· * q (j + 2) a b ∈ C)) (j := j) (fun _ _ a b => add_mul _ _ (q ..) ▸ add_mem a b)
      (fun i l c d x m => by rw [(h.commute _ _ _ _ (by omega)).right_comm, mul_assoc _ x]; exact mul_mem (mul_mem (ih i l c d) m) (ih i l d c))
      (h.tail.cell_mul_pack (y := fun j => q (j + 2) a b) j ▸ mul_mem (cell_mem ih)
        (diag (fun a b => commute_pack (h.head_tail a b) fun _ => h.head_tail ..) (z (some (true, a, b)))))
  have le : withQubits q .univ Λ ≤ C := withQubits_le (by rintro (_ | i) _; exacts [by simp [C, u.mul, one], tower i])
    fun c m => diag (fun _ _ => ((h.lies ..).apart (o c m) disjoint_compl_right).commute) (mul_mem one (mem_words m))
  exact le m

theorem definable_mark {Λ : Set F} (o : ∀ c ∈ Λ, Lies S'ᶜ c) (j : Option ℕ) : Definable (words (arrows q μ) Λ) (img (j.elim ⊤ (F ∙ μ ·)) (q 0 0 0)) := by
  obtain _ | j := j; · exact .img .top (h.head_mem Λ)
  have u := h.units 0
  have c i a b : Commute (q (i + 1) a b) (μ j * q 0 0 0) := (h.commute_mark ..).mul_right (h.head_tail ..).symm
  rw [Option.elim, img_span]
  suffices ∃ Y, Definable (words (arrows q μ) Λ) Y ∧ Y ≤ F ∙ (μ j * q 0 0 0) ∧ 1 * (μ j * q 0 0 0) ∈ Y by
    obtain ⟨Y, d, l, m⟩ := this
    rwa [← le_antisymm l (by simpa using m)]
  refine h.tail.of_cell (p := fun x => ∃ Y, Definable (words (arrows q μ) Λ) Y ∧ Y ≤ F ∙ (μ j * q 0 0 0) ∧ x * (μ j * q 0 0 0) ∈ Y) (j := j)
    (fun _ _ ⟨_, d, l, m⟩ ⟨_, d', l', m'⟩ => ⟨_, d.sup d', sup_le l l', by rw [add_mul]; exact Submodule.add_mem_sup m m'⟩) (fun i _ a b x ⟨Y, d, l, m⟩ => ?_)
    ⟨_, .span (mul_mem (arrow_mem_words _ Λ none) (h.entry_mem o (cell_mem (q := (q <| · + 1)) (j := j) fun _ _ a b => qubit_mem a b) 0 0)), ?_⟩
  · have e : μ j * q 0 0 0 * (q 0 0 0 * q (i + 1) b a * q 0 0 0) = q (i + 1) b a * (μ j * q 0 0 0) := by
      rw [(c ..).eq, (h.head_tail ..).symm.right_comm]; simp [u.mul, mul_assoc, ← mul_assoc (q 0 0 0)]
    refine ⟨_, d.img (h.entry_mem o (qubit_mem (i := i + 1) b a) 0 0), (img_mono l).trans ?_, mem_img.2 ⟨_, Y.smul_mem (q (i + 1) a b) m, ?_⟩⟩
    · rw [img_span, e, Submodule.span_singleton_le_iff_mem]; exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩
    · rw [smul_eq_mul, mul_assoc, mul_assoc x, e]; simp only [mul_assoc]
  have e : arrows q μ none * (q 0 0 0 * cell (q <| · + 1) j * q 0 0 0) = q 0 1 0 * (cell (q <| · + 1) j * (μ j * q 0 0 0)) := by
    have : pack (q <| · + 1) μ * cell (q <| · + 1) j = cell (q <| · + 1) j * μ j := by
      simpa [(h.mark_cell ..).right_comm, h.tail.cell_mul] using ((h.tail.hasSum μ).mul_right (cell (q <| · + 1) j)).tsum_eq.symm
    rw [← mul_assoc, arrows, h.block h.head_pack, this]; simp [mul_assoc]
  rw [e, Submodule.span_singleton_le_iff_mem]
  refine ⟨Ideal.mem_span_singleton'.2 ⟨_, mul_assoc ..⟩, Ideal.mem_span_singleton'.2 ⟨q 0 0 1, ?_⟩⟩
  rw [← mul_assoc _ (μ j), ← ((h.commute_head ..).mul_right (h.commute_mark ..)).eq]; simp [← mul_assoc, u.mul]

theorem definable {Λ : Set F} (o : ∀ c ∈ Λ, Lies S'ᶜ c) (m : Made (F ∙ μ ·) (withQubits q .univ Λ) X) (k : ∀ a, y * q 0 a 0 ∈ words (arrows q μ) Λ) :
    Definable (words (arrows q μ) Λ) (pre X y) := by
  have u := h.units 0
  have split := h.split
  obtain ⟨ι, κ, _, _, out, eqs, j, a, b, rfl⟩ := m.flat
  have keeps (j : Option ℕ) a b : q 0 a b ∈ keeping (j.elim ⊤ (F ∙ μ ·)) := j.rec (fun _ _ => trivial) fun j => (projects_span (h.idem j)).keeps (h.commute_mark ..).symm
  have ext {x y : F} : (∀ a, x * q 0 a 0 = y * q 0 a 0) → x = y := fun e => by rw [← mul_one x, ← mul_one y, ← split, ← split y]; simp only [e]
  refine ((Made.solve (fun p : Option (ι × Fin 2) => p.elim 1 0) (fun (k : Option κ × Fin 2) p => p.elim (k.1.elim (-y) 0) (fun p => q 0 0 p.2 * k.1.elim out eqs p.1) * q 0 k.2 0)
    (Y := fun p => p.elim ⊤ fun p => img ((j p.1).elim ⊤ (F ∙ μ ·)) (q 0 0 0)) (Option.rec .top fun _ => .of_definable (h.definable_mark o _)) (by simp [Option.forall]) ?_).congr
      fun x => ?_).definable (m := Empty.elim) (by simp)
  · rintro ⟨_ | r, d⟩ (_ | p)
    exacts [by simpa using k d, h.entry_mem o (a _) _ _, by simp, h.entry_mem o (b _ _) _ _]
  simp only [mem_solve, mem_pre, Option.forall, Prod.forall, Fintype.sum_option, Fintype.sum_prod_type, Option.elim_none, Option.elim_some, Pi.zero_apply,
    ← mul_assoc, ← Finset.sum_mul, mul_zero, zero_mul, zero_add, mul_neg, neg_mul, neg_add_eq_zero]
  refine ⟨fun ⟨v, m, e, r⟩ => ?_, fun ⟨v, m, e, r⟩ => ⟨fun p => p.elim x fun p => v p.1 * q 0 p.2 0, ⟨trivial, fun i c => ⟨_, keeps _ c 0 _ (m i), by simp [mul_assoc, u.mul]⟩⟩, ?_, by simp⟩⟩
  · obtain rfl : v none = x := by simpa using r
    exact ⟨_, fun i => sum_mem fun c _ => keeps _ 0 c _ (mem_keeping.1 (keeps _ 0 0) (m.2 i c)), fun k => ext fun d => (e.2 k d).trans (zero_mul _).symm, (neg_add_eq_zero.1 (ext fun d => (e.1 d).trans (zero_mul _).symm)).symm⟩
  · have x : ∀ x, ∑ a, x * q 0 a 0 * q 0 0 a = x := fun x => by simpa only [mul_one] using split x 1
    simp [-Fin.sum_univ_two, x, e, r]

theorem definable_pre {Λ : Set F} (o : ∀ c ∈ Λ, Lies S'ᶜ c) (m : Made (F ∙ μ ·) (withQubits q .univ Λ) X) : Definable (words (arrows q μ) Λ) (pre X (vertices q μ)) ∧
    Definable (words (arrows q μ) Λ) (img (pre X (q 0 0 0)) (q 0 0 0)) := by
  have z := arrow_mem_words (arrows q μ) Λ
  have one := h.head_mem Λ
  exact ⟨h.definable o m (by simpa [vertices, add_mul, (h.head_pack ..).symm.right_comm, (h.units 0).mul, one, arrows] using z none),
    (h.definable o m (by simp [(h.units 0).mul, one])).img one⟩
end IsCode
end GaussianVarieties.Descent
