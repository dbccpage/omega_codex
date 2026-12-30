import Gln.GaussianModel.SteinbergForms.Descent.Words.PairingSideData

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Finset
variable {Ω : Lin} [Tensor Ω] {I Θ : Type} [Fintype I] [DecidableEq I] [Fintype Θ] {π : LetterRoles I} {tail : Θ → List I} {B η : ℝ} {C : Class Ω}
set_option linter.unusedSectionVars false

theorem Small.uniform {ι β : Type*} {u : ι → ℝ} {f : ι → β → ℝ} {p : ι → β → Prop} (n : ∀ i, ∃ b, p i b) (bdd : ∀ i, ∃ c, ∀ b, f i b ≤ c) (pos : ∀ i b, 0 ≤ f i b)
    (h : ∀ b : ι → β, (∀ i, p i (b i)) → Small u fun i => f i (b i)) : ∀ᶠ c in Filter.atTop, ∀ i b, p i b → f i b ≤ c * |u i| := by
  have k (i) : ∃ a, p i a ∧ ∀ b, p i b → f i b ≤ 2 * f i a := by
    have l {b} (m : p i b) := le_csSup (s := f i '' {b | p i b}) ((bdd i).imp fun _ h => Set.forall_mem_image.2 fun b _ => h b) ⟨b, m, rfl⟩
    obtain z | z := le_or_gt (sSup (f i '' {b | p i b})) 0
    · exact (n i).imp fun a m => ⟨m, fun b m => by linarith [l m, pos i a]⟩
    obtain ⟨_, ⟨a, m, rfl⟩, k⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image (s := {b | p i b}) _ (n i)) (half_lt_self z)
    exact ⟨a, m, fun b m => by linarith [l m]⟩
  choose a m k using k
  obtain ⟨c, -, h⟩ := (h a m).const_mul zero_le_two
  exact (Filter.eventually_ge_atTop c).mono fun _ l i b m => (k i b m).trans ((h i).trans (by gcongr))

theorem Small.eventually {ι : Type*} {u f : ι → ℝ} (h : Small u f) : ∀ᶠ c in Filter.atTop, ∀ i, f i ≤ c * |u i| :=
  have ⟨c, _, h⟩ := h; (Filter.eventually_ge_atTop c).mono fun _ l i => (h i).trans (by gcongr)

def square {α : Type*} [Lattice α] (f : α → ℝ) (a b : α) : ℝ := f (a ⊓ b) + f (a ⊔ b) - f a - f b

theorem square_eq {α : Type*} [Lattice α] (f : α → ℝ) (a b) : square f a b = ∑ r, ![1, 1, -1, -1] r * f (![a ⊓ b, a ⊔ b, a, b] r) := by
  simp [square, Fin.sum_univ_four, sub_eq_add_neg]

theorem square_mem {α : Type*} [Lattice α] {L : Set α} (h : IsSublattice L) {a b} (x : a ∈ L) (y : b ∈ L) (r) : ![a ⊓ b, a ⊔ b, a, b] r ∈ L := by
  fin_cases r; exacts [h.2 x y, h.1 x y, x, y]

namespace SecondFactorBundle
variable (K K' : SecondFactorBundle π B η C)

def Steps (R : Obj Ω) (v : ℝ) : Prop := ∀ ⦃t c : Finset I⦄ ⦃k⦄, insert k (t ∪ c) ⊆ π.coins → Disjoint t c → k ∉ t → k ∉ c →
  (K.N.cut (insert k c) t * R).dim + (K.N.cut c (insert k t) * R).dim - (K.N.cut c t * R).dim ≤ η * (K.unit * v)

def Holds (X : Obj Ω) : Prop := On K.priv X.top ∧ On (K.priv ∪ K.mark) X.rel
def Off (R : Obj Ω) : Prop := On (K.priv ∪ K.mark)ᶜ R.top ∧ On K.privᶜ R.rel

structure Joins (M : Obj Ω) : Prop where
  far : Disjoint (K.priv ∪ K.mark) (K'.priv ∪ K'.mark)
  off : K.Off M
  steps {t c : Finset I} : t ∪ c ⊆ π.coins → Disjoint t c → K.Steps (M * K'.N.cut c t) K'.unit

theorem joins {ι : Type*} {η : ι → ℝ} {C : ι → Class Ω} {K K' : ∀ i, SecondFactorBundle π B (η i) (C i)} {M : ι → Obj Ω} (h : ∀ i, (K i).Joins (K' i) (M i)) :
    (stem K).Joins (stem K') M := ⟨(h · |>.far), (h · |>.off.1), (h · |>.off.2), fun a b c d e f => .of_le (h · |>.steps a b c d e f)⟩

end SecondFactorBundle

abbrev LetterRoles.Piece (π : LetterRoles I) := Fin (π.d + 1) × Fin (π.length + 2)

namespace Stage
variable (S T : Stage π tail B η C) (a : π.Piece)

def part : Obj Ω := S.piece (S.flat a.1) a.2
def weight : ℝ := S.uf a.1 * S.unit / Nat.card (Word I)
def scale : ℝ := S.ul 0 * S.unit / S.P 0 ^ (π.d + 1)

instance : Nonempty (Word I) := ⟨[], .nil⟩

theorem weight_pos : 0 < S.weight a := div_pos (mul_pos (S.flat_spec _).1.pos S.unit_pos) (Nat.cast_pos.2 Nat.card_pos)

structure Linked (M : Obj Ω) : Prop where
  left : S.Joins T.K M
  right : T.Joins S.K M
  mem : M.In C
  le (a b : π.Piece) : (S.piece (S.wild a.1) a.2 * (M * T.piece (T.wild b.1) b.2)).dim / (S.uw a.1 * T.uw b.1) ≤ (S.part a * (M * T.part b)).dim / (S.uf a.1 * T.uf b.1)

variable (inj : tail.Injective) (all : Set.range tail = {t | t.Sublist π.l})
include inj all

theorem holds : S.Holds (S.part a) := by
  obtain ⟨A, e, -⟩ := exists_side (S := fun _ : Unit => S) inj all
  have := ((A.flat_spec a).1 ()).2; rw [(e a ()).1] at this; exact ⟨this.1, this.2⟩

variable (Ω B)

theorem bound_size : ∀ᶠ c in Filter.atTop, ∀ {η} {C : Class Ω} (S : Stage π tail B η C) a, (S.part a).dim ≤ c * S.weight a := by
  obtain ⟨A, e, -⟩ := exists_side (S := fun i : Σ (η : _) (C : Class Ω), Stage π tail B η C => i.2.2) inj all
  refine (Filter.eventually_all.2 (A.flat_spec · |>.2.eventually)).mono fun c h η C S a => ?_
  have := h a ⟨η, C, S⟩; simp only [e] at this; exact this.trans_eq (congrArg _ (abs_of_pos (S.weight_pos a)))

theorem bound_one (b : ℝ) : ∀ᶠ c in Filter.atTop, ∀ {η} {C : Class Ω} (S : Stage π tail B η C) (R : Ω.Sub Unit → Obj Ω) {L x y v}, IsSublattice L → x ∈ L → y ∈ L →
    (∀ x ∈ L, S.Off (R x) ∧ rk (R x).top ≤ b * v ∧ S.Steps (R x) v) → (∀ Z, S.Holds Z → 0 ≤ square (fun x => (Z * R x).dim) x y) →
      (∀ t, square (fun x => (S.N t * R x).dim) x y ≤ 0) → ∀ a, square (fun x => (S.part a * R x).dim) x y ≤ c * |η * (S.weight a * v)| := by
  let ι := Σ' (η : _) (C : Class Ω) (S : Stage π tail B η C) (R : Fin 4 → Obj Ω) (v : _), (∀ r, S.Off (R r) ∧ rk (R r).top ≤ b * v ∧ S.Steps (R r) v) ∧
    (∀ Z, S.Holds Z → 0 ≤ ∑ r, ![1, 1, -1, -1] r * (Z * R r).dim) ∧ ∀ t, ∑ r, ![1, 1, -1, -1] r * (S.N t * R r).dim ≤ 0
  obtain ⟨A, e, -⟩ := exists_side (S := fun i : ι => i.2.2.1) inj all
  have h (i : ι) := i.2.2.2.2.2
  refine (Filter.eventually_all.2 fun a => ((A.flat_flat a).exact (v := (·.2.2.2.2.1)) ![1, 1, -1, -1] (fun r i => i.2.2.2.1 r) (fun r =>
    ⟨⟨⟨(h · |>.1 r |>.1.1), (h · |>.1 r |>.1.2), fun _ => ⊥, by simp, .of_le_mul fun i => (excess_bot₂ _).trans_le ((h i).1 r).2.1⟩, fun a b c d => .of_le (h · |>.1 r |>.2.2 a b c d)⟩,
      fun _ => ⟨trivial, trivial⟩⟩) (fun i Z z => (h i).2.1 Z ⟨z.1, z.2⟩) fun t _ => .of_nonpos (h · |>.2.2 t)).eventually).mono fun c h η C S R L x y v l m n p q r a => ?_
  simp only [square_eq] at q r ⊢
  simpa only [e] using! h a ⟨η, C, S, _, v, fun r => p _ (square_mem l m n r), q, r⟩

theorem bound_two : ∀ᶠ c in Filter.atTop, ∀ {η} {C : Class Ω} (S T : Stage π tail B η C) (M : Ω.Sub Unit → Obj Ω) {L x y}, IsSublattice L → x ∈ L → y ∈ L →
    (∀ x ∈ L, S.Joins T.K (M x) ∧ T.Joins S.K (M x)) → (∀ X Y, S.Holds X → T.Holds Y → 0 ≤ square (fun x => (X * (M x * Y)).dim) x y) →
      (∀ t u, square (fun x => (S.N t * (M x * T.N u)).dim) x y ≤ 0) →
        ∀ a b, square (fun x => (S.part a * (M x * T.part b)).dim) x y ≤ c * |η * (S.weight a * T.weight b)| := by
  let ι := Σ' (η : _) (C : Class Ω) (S T : Stage π tail B η C) (M : Fin 4 → Obj Ω), (∀ r, S.Joins T.K (M r) ∧ T.Joins S.K (M r)) ∧
    (∀ X Y, S.Holds X → T.Holds Y → 0 ≤ ∑ r, ![1, 1, -1, -1] r * (X * (M r * Y)).dim) ∧ ∀ t u, ∑ r, ![1, 1, -1, -1] r * (S.N t * (M r * T.N u)).dim ≤ 0
  obtain ⟨A, e, -⟩ := exists_side (S := fun i : ι => i.2.2.1) inj all; obtain ⟨D, f, -⟩ := exists_side (S := fun i : ι => i.2.2.2.1) inj all
  have h (i : ι) := i.2.2.2.2.2
  refine (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (A.exact D ![1, 1, -1, -1] (fun r i => i.2.2.2.2.1 r) (fun r => SecondFactorBundle.joins (h · |>.1 r |>.1))
    (fun r => SecondFactorBundle.joins (h · |>.1 r |>.2)) (fun i X Y x y => (h i).2.1 X Y ⟨x.1, x.2⟩ ⟨y.1, y.2⟩) (fun t _ u _ => .of_nonpos (h · |>.2.2 t u)) a b).eventually).mono
      fun c h η C S T M L x y l m n p q r a b => ?_
  simp only [square_eq] at q r ⊢
  simpa only [e, f] using! h a b ⟨η, C, S, T, _, fun r => p _ (square_mem l m n r), q, r⟩

theorem bound_near (β γ : Type) [Finite β] [Finite γ] : ∀ᶠ c in Filter.atTop, ∀ {η} {C : Class Ω} (S : β → Stage π tail B η C) (T : γ → Stage π tail B η C),
    (∀ x y, ∃ M, (S x).Linked (T y) M) → ∃ (p : β → π.Piece → ℝ) (q : γ → π.Piece → ℝ), (∀ x a, |p x a| ≤ c) ∧ (∀ y a, |q y a| ≤ c) ∧ ∀ x y M, (S x).Linked (T y) M →
      |∑ a, ∑ b, p x a * (q y b * (((S x).part a * (M * (T y).part b)).dim / (S x).weight a / (T y).weight b)) -
        ((S x).limit 0 * (M * (T y).limit 0)).dim / (S x).scale / (T y).scale| ≤ c * |η| := by
  let ι := Σ' (η : _) (C : Class Ω) (S : β → Stage π tail B η C) (T : γ → Stage π tail B η C), ∀ x y, ∃ M, (S x).Linked (T y) M
  choose A e e' using fun x => exists_side (S := fun i : ι => i.2.2.1 x) inj all; choose D f f' using fun y => exists_side (S := fun i : ι => i.2.2.2.1 y) inj all
  have one (X : Obj Ω) : |X.dim| ≤ 1 := (abs_of_nonneg X.dim_nonneg).trans_le ((excess_le_rk₂ ..).trans (rk_le_one _))
  filter_upwards [Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun a => Small.eventually ((A x).bounded a),
    Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun a => Small.eventually ((D x).bounded a),
    Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => Small.uniform (fun i : ι => i.2.2.2.2 x y) (f := fun i M =>
      |∑ a, ∑ b, (A x).coeff a i * ((D y).coeff b i * (((A x).flat a i * (M * (D y).flat b i)).dim / (A x).uf a i / (D y).uf b i)) -
        ((A x).limit i * (M * (D y).limit i)).dim / (A x).ul i / (D y).ul i|)
      (fun i => ⟨∑ a, ∑ b, |(A x).coeff a i| * (|(D y).coeff b i| * (1 / |(A x).uf a i| / |(D y).uf b i|)) + 1 / |(A x).ul i| / |(D y).ul i|, fun M =>
        (abs_sub ..).trans (add_le_add ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => by
          simp only [abs_mul, abs_div]; grw [one]))) (by simp only [abs_div]; grw [one]))⟩) (fun _ _ => abs_nonneg _) fun M h =>
      ((A x).near (D y) (SecondFactorBundle.joins (h · |>.left)) (SecondFactorBundle.joins (h · |>.right)) (h · |>.mem) fun a b i => by
        have := div_le_div_of_nonneg_right ((h i).le a b) (mul_nonneg (div_nonneg (i.2.2.1 x).unit_pos.le (Nat.card (Word I)).cast_nonneg)
          (div_nonneg (i.2.2.2.1 y).unit_pos.le (Nat.card (Word I)).cast_nonneg))
        simp only [e, f]; convert this using 1 <;> simp only [div_div, mul_div_assoc, part] <;> rw [mul_mul_mul_comm]).abs] with c p q h η C S T n
  let i : ι := ⟨η, C, S, T, n⟩
  exact ⟨(A · |>.coeff · i), (D · |>.coeff · i), fun x a => by simpa using p x a i, fun x a => by simpa using q x a i,
    fun x y M l => by simpa only [e, f, e', f'] using! h x y i M l⟩

end Stage
end SteinbergForms.ModuleWords
