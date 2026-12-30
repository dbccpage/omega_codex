import Gln.GaussianModel.SteinbergForms.Cycles.LineBundleForms
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section

namespace SteinbergForms.Cover.Rows

open GaussianFoundations GaussianFoundations.Laurent Finset

set_option linter.unusedSectionVars false

macro "fresh_sites" : tactic => `(tactic| focus (
  (repeat' first | apart_close | apart_step) <;> (apply Laurent.Apart.symm; repeat' first | apart_close | apart_step) <;> fail "apart failed"))

variable {K : Lin} [Tensor K] [Complete K] [Products K] {σ a b c : Type} [Fintype σ] [Fintype a] [Fintype b] [Fintype c] {m n : ℕ} {α : Type*}
  [MulAction Laurent.Sym α] {z : α}

section

variable {𝒜 : Lines K σ} {L L' E M M' : 𝒜.Line} {f : Op K}

theorem lies_line {U} : Lies U L ↔ 𝒜.sites L ⊆ U := by
  refine ⟨fun ⟨T, l, c, h⟩ s m => l (by_contra fun k => ?_), fun h => ⟨_, h, 𝒜.countable L, fun _ => 𝒜.smul_eq⟩⟩
  obtain ⟨t, no⟩ := (Set.ne_univ_iff_exists_notMem (T ∪ 𝒜.sites L)).1 fun e => Set.not_countable_univ (e ▸ c.union (𝒜.countable L))
  have := h (.swap s t) fun u m => Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)
  exact no (.inr (by rw [← this, 𝒜.sites_smul]; exact ⟨s, m, by simp⟩))

instance : Nominal 𝒜.Line := ⟨fun _ => lies_line.2 (Set.subset_univ _)⟩

theorem apart_line : z ⫫ L ↔ Lies (𝒜.sites L)ᶜ z :=
  ⟨fun ⟨_, h, k⟩ => h.mono (Set.subset_compl_comm.1 (lies_line.1 k)), fun h => ⟨_, h, by simp [lies_line]⟩⟩

theorem apart_lines : L ⫫ E ↔ Disjoint (𝒜.sites L) (𝒜.sites E) := by rw [apart_line, lies_line, Set.subset_compl_iff_disjoint_right]

theorem apart_op : f ⫫ L ↔ On (𝒜.sites L)ᶜ f.graph := apart_line.trans Op.lies_iff

theorem line_mul (h : L ⫫ z) (k : E ⫫ z) : L * E ⫫ z := h.of₂ k fun g a b => by rw [smul_mul', a, b]

theorem line_one [Nominal α] : (1 : 𝒜.Line) ⫫ z := .of_fixed smul_one

theorem line_prod [Nominal α] {s : Finset a} {L : a → 𝒜.Line} (h : ∀ i ∈ s, L i ⫫ z) : ∏ i ∈ s, L i ⫫ z :=
  prod_induction _ (· ⫫ z) (fun _ _ => line_mul) line_one h

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | exact line_one | apply line_mul)

theorem isLine_mul (l : 𝒜.IsLine L) (e : 𝒜.IsLine E) (d : L ⫫ E := by fresh_sites) : 𝒜.IsLine (L * E) := 𝒜.isLine_mul.2 ⟨l, e, apart_lines.1 d⟩

theorem twist (h : f ∈ 𝒜.Hom L L') (e : 𝒜.IsLine E) (d : (f, L, L') ⫫ E := by fresh_sites) (p : M = L * E := by first | ac_rfl | simp)
    (p' : M' = L' * E := by first | ac_rfl | simp) : f ∈ 𝒜.Hom M M' := by
  obtain rfl | ne := eq_or_ne f 0
  · exact zero_mem _
  obtain ⟨l, l', -⟩ := 𝒜.width_le h ne
  simp only [prod_apart] at d
  exact p ▸ p' ▸ (𝒜.twist_mem (isLine_mul l e d.2.1) (isLine_mul l' e d.2.2) (apart_op.1 d.1)).2 h

theorem width_one : 𝒜.width 1 = 0 := by simpa only [mul_one, left_eq_add] using 𝒜.width_mul 1 1

theorem width_prod (s : Finset a) (L : a → 𝒜.Line) : 𝒜.width (∏ i ∈ s, L i) = ∑ i ∈ s, 𝒜.width (L i) := by
  classical induction s using Finset.induction <;> simp [*, width_one, 𝒜.width_mul]

attribute [scoped simp] width_one width_prod Lines.width_mul Lines.width_smul

variable (𝒜) in
theorem exists_line [Nominal α] (w) (z : α) : ∃ L, 𝒜.IsLine L ∧ 𝒜.width L = w ∧ L ⫫ z :=
  have ⟨L, l, e⟩ := 𝒜.exists_line w
  have ⟨g, a⟩ := exists_apart_copy L z
  ⟨g • L, 𝒜.isLine_smul g l, by simpa, a⟩

theorem exists_iso (l : 𝒜.IsLine L) (l' : 𝒜.IsLine L') (w : 𝒜.width L = 𝒜.width L') (z : α) (a : (L, L') ⫫ z := by fresh_sites) :
    ∃ f ∈ 𝒜.Hom L L', ∃ g ∈ 𝒜.Hom L' L, f * g = 1 ∧ g * f = 1 ∧ f ⫫ z ∧ g ⫫ z := by
  obtain ⟨f, h, u⟩ := 𝒜.exists_unit l l' w.le
  obtain ⟨g, k, r⟩ := 𝒜.regular h w
  obtain ⟨π, e, a⟩ := a.exists_copy (f, g)
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  refine ⟨π • f, by simpa only [e] using 𝒜.smul_mem π h, π • g, by simpa only [e] using 𝒜.smul_mem π k, ?_, ?_, prod_apart.1 a⟩
  · rw [← smul_mul', show f * g = 1 from u.mul_eq_right.1 r, smul_one]
  · rw [← smul_mul', show g * f = 1 from u.mul_eq_left.1 (mul_assoc f g f ▸ r), smul_one]

theorem one_mem (l : 𝒜.IsLine L) : 1 ∈ 𝒜.Hom L L :=
  have ⟨_, f, _, g, e, _⟩ := exists_iso l l rfl (1 : 𝒜.Line) line_one.symm
  e ▸ 𝒜.comp_mem f g

variable (𝒜) in
def Spans (L : a → 𝒜.Line) (f : a → Op K) (M : 𝒜.Line) (g : Op K) : Prop := ∃ c : a → Op K, (∀ j, c j ∈ 𝒜.Hom M (L j)) ∧ g = ∑ j, f j * c j

theorem spans_single {L : a → 𝒜.Line} {f : a → Op K} {g c} (j) (h : c ∈ 𝒜.Hom M (L j)) (e : g = f j * c) : Spans 𝒜 L f M g := by
  classical exact ⟨Pi.single j c, fun i => by by_cases k : i = j <;> simp [k, h], by simp [Pi.single_apply, e]⟩

theorem twist_all {L : a → 𝒜.Line} {f : a → Op K} (h : ∀ j, f j ∈ 𝒜.Hom (L j) M) (e : 𝒜.IsLine E) (d : (f, L, M) ⫫ E := by fresh_sites) (j) :
    f j ∈ 𝒜.Hom (L j * E) (M * E) := twist (h j) e (d.of (by simp +contextual [funext_iff]))

theorem Spans.comp {L : a → 𝒜.Line} {f : a → Op K} {g h} (s : Spans 𝒜 L f M g) (m : h ∈ 𝒜.Hom E M) : Spans 𝒜 L f E (g * h) :=
  have ⟨c, k, e⟩ := s
  ⟨(c · * h), fun j => 𝒜.comp_mem (k j) m, by simp only [e, sum_mul, mul_assoc]⟩

theorem Spans.cancel {L : a → 𝒜.Line} {f : a → Op K} {g} (s : Spans 𝒜 (L · * E) f (M * E) g) (l : 𝒜.IsLine M) (lE : 𝒜.IsLine E)
    (lL : ∀ j, 𝒜.IsLine (L j)) (d : E ⫫ (M, g, L, f)) : Spans 𝒜 L f M g := by
  obtain ⟨c, mc, e⟩ := s
  obtain ⟨N, lN, w, k⟩ := exists_line 𝒜 (-𝒜.width E) ((E, c), M, g, L, f)
  obtain ⟨k, k'⟩ := apart_prod.1 k
  obtain ⟨_, dc⟩ := apart_prod.1 k
  obtain ⟨τ, mτ, τ', mτ', -, eτ, dτ, dτ'⟩ := exists_iso 𝒜.isLine_one (isLine_mul lE lN) (by simp [w]) (M, g, L, f)
  simp only [apart_prod] at d k' dτ dτ'
  refine ⟨fun j => τ' * (c j * τ), fun j => ?_, ?_⟩
  · have := dτ'.2.2.1.symm.apply j
    have := d.2.2.1.symm.apply j
    have := k'.2.2.1.symm.apply j
    have := dc.symm.apply j
    casesm* _ ∧ _
    exact 𝒜.comp_mem (L' := L j * E * N) (twist mτ' (lL j)) <| 𝒜.comp_mem (L' := M * E * N) (twist (mc j) lN) (twist mτ l)
  · simp only [(dτ'.2.2.2.symm.apply _).commute.left_comm]
    simp only [← mul_sum, ← mul_assoc (f _), ← sum_mul, ← e]
    rw [dτ'.2.1.commute.left_comm, eτ, mul_one]

end

variable (𝒜 : Forms K σ m) {T T' M E : 𝒜.Line} {L : a → 𝒜.Line} {L' : b → 𝒜.Line} {f : a → Op K} {g : b → Op K} {y : Op K}

def row (L : a → 𝒜.Line) (f : a → Op K) : ℝ := 𝒜.len L (.of fun _ : Unit => f)

variable {𝒜}

theorem row_le (h : ∀ j, f j ∈ 𝒜.Hom (L j) T) (s : ∀ k, Spans 𝒜.toLines L f (L' k) (g k)) : row 𝒜 L' g ≤ row 𝒜 L f := by
  choose c m e using s
  exact (𝒜.len_right (L := L') (L'' := fun _ : Unit => T) (f := .of fun j k => c k j) (g := .of fun _ => f) (fun _ _ => m _ _) fun _ => h).trans_eq'
    (congrArg _ (Matrix.ext fun _ k => (e k).symm))

theorem row_le_vol (h : ∀ j, f j ∈ 𝒜.Hom (L j) T) : row 𝒜 L f ≤ Forms.vol m (𝒜.width T) :=
  (𝒜.len_le (L' := fun _ : Unit => T) (f := .of fun _ => f) (fun _ => h) fun _ => le_rfl).trans
    (mul_le_of_le_one_right (by unfold Forms.vol; positivity) (rk_le_one _))

theorem frobenius (l : 𝒜.IsLine T) (l' : 𝒜.IsLine T') (lL : ∀ k, 𝒜.IsLine (L' k)) (hf : ∀ j, f j ∈ 𝒜.Hom (L j) T) (hg : ∀ k, g k ∈ 𝒜.Hom (L' k) T')
    (hy : y ∈ 𝒜.Hom T T') (s : ∀ j, Spans 𝒜.toLines L' g (L j) (y * f j)) :
    row 𝒜 L f + row 𝒜 (Sum.elim (fun _ : Unit => T) L') (Sum.elim (fun _ => y) g) ≤ Forms.vol m (𝒜.width T) + row 𝒜 L' g := by
  classical
  choose c mc e using s
  have o := one_mem l
  let A : Matrix (Unit ⊕ Unit) (Unit ⊕ b) (Op K) := .fromBlocks (.of fun _ _ => 1) 0 0 (.of fun _ => g)
  let B : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (Op K) := .fromBlocks 1 0 (.of fun _ _ => y) 1
  have mB : 𝒜.IsMap (Sum.elim (fun _ : Unit => T) L') (Sum.elim (fun _ : Unit => T) fun _ : Unit => T') (B * A) := by
    rintro (_ | _) (_ | _) <;> simp [A, B, Matrix.mul_apply, *]
  have h₁ := (𝒜.len_blocks (L := L) (L' := fun _ : Unit => T) (E := Sum.elim (fun _ : Unit => T) L') (E' := fun _ : Unit => T')
    (f := .of fun _ => f) (g := .of fun _ => Sum.elim (fun _ => y) g) (h := .of fun _ => Sum.elim 1 0) (fun _ => hf)
    (by rintro _ (_ | _) <;> simp [*]) (by rintro _ (_ | _) <;> simp [*])).2
  have h₂ := 𝒜.len_right (L := Sum.elim L (Sum.elim (fun _ : Unit => T) L')) (f := .fromCols (.of (Sum.elim (fun _ => f) fun k j => -c j k)) (1 : Matrix (Unit ⊕ b) (Unit ⊕ b) (Op K)))
    (by rintro (_ | k) (_ | _ | j) <;> simp [*]; by_cases h : k = j <;> simp [Matrix.one_apply, h, one_mem (lL j)]) mB
  have h₃ := 𝒜.len_left (L' := Sum.elim (fun _ : Unit => T) fun _ : Unit => T') (by rintro (_ | _) (_ | _) <;> simp [A, *]) mB
  have h₄ := (𝒜.len_blocks (L := fun _ : Unit => T) (L' := fun _ : Unit => T) (E := L') (E' := fun _ : Unit => T') (f := .of fun _ _ => 1)
    (g := .of fun _ => g) (h := 0) (fun _ _ => o) (fun _ => hg) fun _ _ => zero_mem _).1
  refine h₁.trans (.trans (le_of_eq (congrArg _ ?_)) (h₂.trans (h₃.trans (h₄.le.trans (add_le_add (row_le_vol fun _ => o) le_rfl)))))
  apply Matrix.ext
  rintro (_ | _) (_ | _ | _) <;> simp [A, B, Matrix.mul_apply, e, Matrix.one_apply]

theorem spans_of_row [Nominal α] (z : α) (l : 𝒜.IsLine M) (lL : ∀ j, 𝒜.IsLine (L j)) (hf : ∀ j, f j ∈ 𝒜.Hom (L j) T) (hy : y ∈ 𝒜.Hom M T)
    (h : ∀ E, 𝒜.IsLine E → E ⫫ z → -𝒜.width M ≤ 𝒜.width E →
      (∀ j, Sum.elim f (fun _ : Unit => y) j ∈ 𝒜.Hom (Sum.elim (L · * E) (fun _ => M * E) j) (T * E)) →
      row 𝒜 (Sum.elim (L · * E) fun _ : Unit => M * E) (Sum.elim f fun _ => y) ≤ row 𝒜 (L · * E) f) : Spans 𝒜.toLines L f M y := by
  obtain ⟨N, lN, w, d⟩ := exists_line 𝒜.toLines (-𝒜.width M) (z, M, T, y, L, f)
  simp only [apart_prod] at d
  casesm* _ ∧ _
  obtain ⟨θ, mθ, θ', mθ', eθ, -⟩ := exists_iso 𝒜.isLine_one (isLine_mul l lN) (by simp [w]) (1 : 𝒜.Line)
  obtain ⟨U, cU, on⟩ := exists_lies (N, z, M, T, y, L, f, θ)
  obtain ⟨c, mc, e⟩ := 𝒜.exists_lift (L := (L · * N)) (L' := fun _ : Unit => T * N) (g := .of fun _ => f) (f := .of fun _ (_ : Unit) => y * θ)
    (fun _ => twist_all (f := f) hf lN (by fresh_sites)) (fun _ _ => 𝒜.comp_mem (twist hy lN) mθ) cU fun E lE p d => by
      have := apart_line.2 (on.mono d.subset_compl_right)
      simp only [prod_apart] at this
      casesm* _ ∧ _
      have lNE := isLine_mul lN lE
      have map : ∀ j, Sum.elim f (fun _ : Unit => y) j ∈ 𝒜.Hom (Sum.elim (L · * (N * E)) (fun _ => M * (N * E)) j) (T * (N * E)) :=
        Sum.forall.2 ⟨twist_all (f := f) (L := L) hf lNE (by fresh_sites), fun _ => twist (f := y) (M := M * (N * E)) hy lNE⟩
      simp only [mul_assoc]
      refine (row_le (g := Sum.elim f fun _ => y * θ) map (Sum.forall.2 ⟨fun j => ?_, fun _ => ?_⟩)).trans
        (h _ lNE (by fresh_sites) (fun s => by simpa [w] using (p s).le) map)
      · exact spans_single (.inl j) (one_mem (isLine_mul (lL j) lNE (.apply (by fresh_sites) j))) (mul_one _).symm
      · exact spans_single (.inr ()) (twist (M := E) (M' := M * (N * E)) mθ lE) rfl
  have : Spans 𝒜.toLines (L · * N) f 1 (y * θ) := ⟨(c · ()), (mc · ()), (congrFun₂ e () ()).symm⟩
  exact Spans.cancel (by simpa only [mul_assoc, eθ, mul_one] using this.comp mθ') l lN lL (by fresh_sites)

theorem exists_spans (l : 𝒜.IsLine T) (lE : 𝒜.IsLine E) (lM : 𝒜.IsLine M) (d : T ⫫ E) (w : 0 ≤ 𝒜.width T)
    (p : ∀ s, 0 < (𝒜.width E - 𝒜.width M) s) (dz : T ⫫ z) : ∃ (n : ℕ) (t : Fin n → Op K), (∀ i, t i ∈ 𝒜.Hom 1 T) ∧ t ⫫ z ∧
      ∀ y ∈ 𝒜.Hom M (T * E), Spans 𝒜.toLines (fun _ => E) t M y := by
  obtain ⟨n, t, mt, onto⟩ := 𝒜.exists_onto l w p
  obtain ⟨g, fix, k⟩ := (apart_prod.2 ⟨d, dz⟩).exists_copy t
  obtain ⟨k, k'⟩ := apart_prod.1 k
  refine ⟨n, g • t, fun i => by simpa [fix] using 𝒜.smul_mem g (mt i), k', fun y m => ?_⟩
  replace fix := inv_smul_eq_iff.2 fix.symm
  replace d := d.smul g⁻¹
  replace k := k.smul g⁻¹
  replace m := 𝒜.smul_mem g⁻¹ m
  simp only [fix, inv_smul_smul, smul_mul'] at d k m
  replace lE := 𝒜.isLine_smul g⁻¹ lE
  obtain ⟨c, mc, e⟩ := spans_of_row (L := fun _ => g⁻¹ • E) (f := t) (T, t, g⁻¹ • E) (𝒜.isLine_smul g⁻¹ lM) (fun _ => lE)
    (fun i => have := k.apply i; twist (mt i) lE) m fun N lN a b map => by
      simp only [apart_prod] at a
      casesm* _ ∧ _
      exact (row_le_vol map).trans_eq <| .symm <| (onto _ (isLine_mul (isLine_mul lE lN) l) (by simpa [sub_eq_add_neg] using b)
        fun i => apart_op.1 (.apply (by fresh_sites) i)).trans (congrArg _ (by simp; abel))
  exact ⟨g • c, fun i => by simpa using 𝒜.smul_mem g (mc i), by simpa [smul_sum] using congrArg (g • ·) e⟩

def diff (m : ℕ) (w u : σ → ℝ) (s : Finset (Fin n)) : ℝ := ∑ t ∈ s.powerset, (-1) ^ (s \ t).card * Forms.vol m (u + ∑ _ ∈ t, w)

theorem diff_insert (w u : σ → ℝ) {s : Finset (Fin n)} {k} (h : k ∉ s) : diff m w u (insert k s) = diff m w (u + w) s - diff m w u s := by
  simp only [diff, sum_powerset_insert h, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t m => ?_
  have no : k ∉ t := fun i => h (mem_powerset.1 m i)
  rw [insert_sdiff_insert, sdiff_insert_of_notMem h, insert_sdiff_of_notMem _ no, card_insert_of_notMem (by simp [h]), sum_insert no, add_assoc]; ring

open Polynomial in
theorem diff_eq_zero {w u : σ → ℝ} (p : 0 ≤ w) (q : 0 ≤ u) {s : Finset (Fin n)} (h : Fintype.card σ * m < s.card) : diff m w u s = 0 := by
  let P : ℝ[X] := ∏ i, (C (w i) * X + C (u i)) ^ m
  have (s : Finset (Fin n)) : ∀ r ≥ (0 : ℝ), diff m w (u + r • w) s = (fwdDiff 1)^[s.card] P.eval r := by
    induction s using Finset.induction with
    | empty => exact fun r k => by simp [diff, P, eval_prod, Forms.vol, add_nonneg (q _) (mul_nonneg k (p _)), mul_comm (w _), add_comm (r * _)]
    | insert k s no ih =>
      intro r k
      rw [diff_insert _ _ no, card_insert_of_notMem no, Function.iterate_succ_apply', fwdDiff, ← ih r k, ← ih _ (by positivity), add_smul, one_smul,
        add_assoc]
  have z := fwdDiff_iter_eq_zero_of_degree_lt (P := P) <| ((natDegree_prod_le _ _).trans
    (sum_le_card_nsmul _ _ m fun i _ => by simpa using natDegree_pow_le_of_le m (natDegree_linear_le (a := w i) (b := u i)))).trans_lt h
  simpa [z] using this s 0 le_rfl

variable (𝒜) in
theorem exists_sequence {w : σ → ℝ} (p : 0 ≤ w) (big : Fintype.card σ * m < n) : ∃ (L : Fin n → 𝒜.Line) (x : Fin n → Op K) (U : Set Site), U.Countable ∧
    (∀ i, 𝒜.IsLine (L i) ∧ 𝒜.width (L i) = w ∧ x i ∈ 𝒜.Hom 1 (L i) ∧ IsUnit (x i)) ∧ (Pairwise fun i j => (L i, x i) ⫫ (L j, x j)) ∧
    ∀ M E, 𝒜.IsLine M → 𝒜.IsLine E → 𝒜.width M ≤ 𝒜.width E → Lies Uᶜ E → ∀ T, ∀ f ∈ 𝒜.Hom M (E * ∏ j ∈ T, L j),
      (T = univ ∨ ∃ k ∉ T, Spans 𝒜.toLines (fun i : T => E * L k * ∏ j ∈ T.erase i, L j) (x ·) M (x k * f)) →
        Spans 𝒜.toLines (fun i : T => E * ∏ j ∈ T.erase i, L j) (x ·) M f := by
  obtain ⟨L, lP, wL⟩ : ∃ L : Fin n → 𝒜.Line, 𝒜.IsLine (∏ i, L i) ∧ ∀ i, 𝒜.width (L i) = w := by
    clear big
    induction n with
    | zero => exact ⟨1, by simp [𝒜.isLine_one]⟩
    | succ n ih =>
      obtain ⟨L, l, e⟩ := ih
      obtain ⟨E, l', e', d⟩ := exists_line 𝒜.toLines w (∏ i, L i)
      exact ⟨Fin.cons E L, by simpa using isLine_mul l' l, Fin.cases e' e⟩
  obtain ⟨U, x, h, dU, reg⟩ := 𝒜.exists_regular L lP fun i => (wL i).symm ▸ p
  choose cU sU on mx ux using h
  replace on (i) : Lies (U i) (L i, x i) := lies_prod.2 ⟨lies_line.2 (sU i), Op.lies_iff.2 (on i)⟩
  have dd : Pairwise fun i j => (L i, x i) ⫫ (L j, x j) := fun i j h => (on i).apart (on j) (dU h)
  have lS (S : Finset (Fin n)) : 𝒜.IsLine (∏ i ∈ S, L i) := (𝒜.isLine_mul.1 (prod_mul_prod_compl S L ▸ lP)).1
  refine ⟨L, x, ⋃ i, U i, Set.countable_iUnion cU, fun i => ⟨by simpa using lS {i}, wL i, mx i, ux i⟩, dd, fun M E lM lE wM oE T f mf alt => ?_⟩
  have off {E : 𝒜.Line} (o : Lies (⋃ i, U i)ᶜ E) (i) : Disjoint (U i) (𝒜.sites E) :=
    disjoint_compl_right.mono (Set.subset_iUnion U i) (lies_line.1 o)
  have dE {E : 𝒜.Line} (o : Lies (⋃ i, U i)ᶜ E) (i) : (L i, x i) ⫫ E := (on i).apart (lies_line.2 le_rfl) (off o i)
  have line {E} (l : 𝒜.IsLine E) (o : Lies (⋃ i, U i)ᶜ E) (S) : 𝒜.IsLine (E * ∏ i ∈ S, L i) :=
    isLine_mul l (lS S) (line_prod fun i _ => (prod_apart.1 (dE o i)).1).symm
  have hom {E} (l : 𝒜.IsLine E) (o : Lies (⋃ i, U i)ᶜ E) {S i} (m : i ∈ S) : x i ∈ 𝒜.Hom (E * ∏ j ∈ S.erase i, L j) (E * ∏ j ∈ S, L j) := by
    obtain ⟨_, _⟩ := apart_prod.1 (line_mul (dE o i).symm (line_prod (s := S.erase i) fun j m => (prod_apart.1 (dd (ne_of_mem_erase m))).1))
    exact twist (mx i) (line l o (S.erase i)) (by fresh_sites) (by simp) (by rw [mul_left_comm, mul_prod_erase _ _ m])
  obtain ⟨z, hz⟩ : ∃ z : Laurent.Frame, ⋃ i, U i ⊆ Set.range z := by
    obtain ⟨s, l⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_iUnion cU)
    have o : Lies (Set.range s) s := ⟨_, le_rfl, Set.countable_range s, fun g h => funext fun i => h _ ⟨i, rfl⟩⟩
    obtain ⟨z, -, V, sub, c, h⟩ := Apart.exists_frame (z := (1 : 𝒜.Line)) ⟨_, o, .of_fixed smul_one⟩
    refine ⟨z, l.trans (Set.range_subset_iff.2 fun i => sub (by_contra fun k => ?_))⟩
    obtain ⟨t, no⟩ := (Set.ne_univ_iff_exists_notMem (insert (s i) V)).1 fun e => Set.not_countable_univ (e ▸ c.insert (s i))
    exact no (.inl (by simpa using congrFun (h (.swap (s i) t) fun u m => Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)) i))
  obtain ⟨k, c, alt⟩ : ∃ (k : Fin n) (c : T → Op K), T = univ ∨ k ∉ T ∧ (∀ i : T, c i ∈ 𝒜.Hom M (E * L k * ∏ j ∈ T.erase i, L j)) ∧
      x k * f = ∑ i : T, x i * c i := alt.elim (fun h => ⟨⟨_, big⟩, 0, .inl h⟩) fun ⟨k, h, c, e⟩ => ⟨k, c, .inr ⟨h, e⟩⟩
  refine spans_of_row (z, E, M, c, L) lM (fun _ => line lE oE _) (fun i => hom lE oE i.2) mf fun N lN d wN map => ?_
  simp only [apart_prod] at d
  obtain ⟨d, _, _, dc, dL⟩ := d
  have lF := isLine_mul lE lN
  have oF : Lies (⋃ i, U i)ᶜ (E * N) :=
    (lies_prod.2 ⟨oE, (Laurent.Frame.apart_iff.1 d.symm).mono (Set.compl_subset_compl.2 hz)⟩).of (by simp +contextual)
  have wF : 0 ≤ 𝒜.width (E * N) := by simpa using add_le_add wM wN
  replace reg (S : Finset (Fin n)) (F) (a : 𝒜.IsLine F) (b : 0 ≤ 𝒜.width F) (c : ∀ i ∈ S, Disjoint (U i) (𝒜.sites F)) :
      Forms.vol m (𝒜.width F + S.card • w) - row 𝒜 (fun i : S => F * ∏ j ∈ S.erase i, L j) (x ·) = diff m w (𝒜.width F) S := by
    simpa only [wL, sum_const, diff, row] using reg S F a b c
  have r₁ := reg T _ lF wF fun i _ => off oF i
  simp only [mul_right_comm E _ N] at map ⊢
  obtain rfl | ⟨no, mc, e⟩ := alt
  · have := row_le_vol map
    rw [diff_eq_zero p wF (by simpa)] at r₁
    simp only [𝒜.width_mul (E * N), width_prod, wL, sum_const] at this; linarith
  have r₂ := reg (insert k T) _ lF wF fun i _ => off oF i
  have r₃ := reg T (E * N * L k) (by simpa using line lF oF {k}) (by rw [𝒜.width_mul, wL]; positivity) fun i m => by
    rw [𝒜.sites_mul]; exact (off oF i).union_right ((dU (ne_of_mem_of_not_mem m no)).mono_right (sU k))
  have eq (i : T) : E * N * ∏ j ∈ (insert k T).erase i, L j = E * N * L k * ∏ j ∈ T.erase i, L j := by
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem i.2 no).symm, prod_insert (by simp [no]), ← mul_assoc]
  have hg (i : T) := eq i ▸ hom lF oF (mem_insert_of_mem (b := k) i.2)
  have hy := erase_insert no ▸ hom lF oF (mem_insert_self k T)
  have fr := frobenius (line lF oF _) (line lF oF _) (fun i => eq i ▸ line lF oF _) map hg hy <| Sum.forall.2
    ⟨fun i => spans_single i (c := x k) (by simpa [no, mul_assoc] using hom lF oF (mem_insert_self k (T.erase i)))
      (apart_prod.1 (prod_apart.1 (dd (ne_of_mem_of_not_mem i.2 no))).2).2.symm.commute, fun _ => ⟨c, fun i =>
        have := dc.symm.apply i
        have := dL.symm.apply k
        have := line_prod (s := T.erase i) fun j _ => dL.symm.apply j
        twist (M := M * N) (mc i) lN, e⟩⟩
  have le := row_le (𝒜 := 𝒜) (L := Sum.elim (fun _ : Unit => E * N * ∏ j ∈ T, L j) fun i : T => E * N * L k * ∏ j ∈ T.erase i, L j)
    (f := Sum.elim (fun _ => x k) (x ·)) (L' := fun i : ↥(insert k T) => E * N * ∏ j ∈ (insert k T).erase i, L j) (g := (x ·))
    (Sum.forall.2 ⟨fun _ => hy, hg⟩) fun ⟨i, m⟩ => by
      obtain rfl | m := mem_insert.1 m
      · exact spans_single (.inl ()) (by simpa [no] using one_mem (line lF oF T)) (mul_one _).symm
      · exact spans_single (.inr ⟨i, m⟩) (by rw [Sum.elim_inr, ← eq]; exact one_mem (line lF oF _)) (mul_one _).symm
  rw [diff_insert _ _ no, card_insert_of_notMem no, succ_nsmul', ← add_assoc] at r₂
  simp only [𝒜.width_mul (E * N), width_prod, wL, sum_const] at fr r₃
  linarith

end SteinbergForms.Cover.Rows
