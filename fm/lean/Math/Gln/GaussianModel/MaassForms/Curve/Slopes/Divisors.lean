import Gln.GaussianModel.MaassForms.Curve.GroundField

noncomputable section

namespace Maass.Slopes

open GaussianFoundations Divisor

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι] {C : Curve Ω G P} (F : C.Ground)
  {A B E E' : Divisor G P}

theorem exists_rational (E : Divisor G P) : ∃ A, F.Div A ∧ ∀ y, F.Rational y → E y = A y := by
  obtain ⟨n, α, x, -, rfl⟩ := E.exists_cells Filter.univ_mem
  refine Finset.sum_induction _ (fun E : Divisor G P => ∃ A, F.Div A ∧ ∀ y, F.Rational y → E y = A y)
    (fun _ _ ⟨A, a, e⟩ ⟨B, b, f⟩ => ⟨_, a.add b, fun y r => by simp [e y r, f y r]⟩) ⟨0, F.div_zero, fun _ _ => rfl⟩ fun i _ => ?_
  by_cases r : F.Rational (x i)
  · exact ⟨_, r.div (α i), fun _ _ => rfl⟩
  refine ⟨0, F.div_zero, fun y q => by_contra fun n => ?_⟩
  obtain ⟨u, -, rfl⟩ := about_pos.1 (apply_pos.2 n)
  exact r (by simpa using q.smul u⁻¹)

def Diff (D : {y // F.Rational y} → ℝ) (m : ℝ) : Prop := ∃ A B, F.Div A ∧ F.Div B ∧ m = A.mass - B.mass ∧ ∀ y, D y = A y - B y

variable {F} {D D' : {y // F.Rational y} → ℝ} {m m' : ℝ}

theorem div_ext (a : F.Div A) (b : F.Div B) (h : ∀ y : {y // F.Rational y}, A y = B y) : A = B := Divisor.ext fun y => by
  by_cases r : F.Rational y
  exacts [h ⟨y, r⟩, (not_not.1 (mt (a y) r)).trans (not_not.1 (mt (b y) r)).symm]

theorem isDiv_sup (a : F.Div A) (b : F.Div B) : F.Div (A ⊔ B) := (a.add b).mono (sup_le le_self_add le_add_self)

namespace Diff

theorem add : Diff F D m → Diff F D' m' → Diff F (D + D') (m + m') := fun ⟨A, B, a, b, e, f⟩ ⟨A', B', a', b', e', f'⟩ =>
  ⟨_, _, a.add a', b.add b', by simp [e, e']; ring, fun y => by simp [f, f']; ring⟩

theorem smul (c : ℝ) : Diff F D m → Diff F (c • D) (c * m) := fun ⟨A, B, a, b, e, f⟩ => by
  obtain p | p := le_total 0 c
  · exact ⟨_, _, a.smul c, b.smul c, by simp [e, p]; ring, fun y => by simp [f, p]; ring⟩
  · exact ⟨_, _, b.smul (-c), a.smul (-c), by simp [e, p]; ring, fun y => by simp [f, p]; ring⟩

theorem unique : Diff F D m → Diff F D m' → m = m' := fun ⟨A, B, a, b, e, f⟩ ⟨A', B', a', b', e', f'⟩ => by
  have := congrArg mass (div_ext (a.add b') (a'.add b) fun y => by simp; linarith [f y, f' y])
  simp only [mass_add] at this; linarith

theorem sup : Diff F D m → Diff F D' m' → ∃ m, Diff F (D ⊔ D') m := fun ⟨A, B, a, b, _, f⟩ ⟨A', B', a', b', _, f'⟩ =>
  ⟨_, _, _, isDiv_sup (a.add b') (a'.add b), b.add b', rfl, fun y => by simp [f, f', ← max_sub_sub_right]; congr 1; ring⟩

end Diff

variable (F)

def divisors : Divisors where
  P := {y // F.Rational y}
  group := ⟨⟨⟨{D | ∃ m, Diff F D m}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩⟩, _, 0, 0, F.div_zero, F.div_zero, rfl, by simp⟩, fun c _ ⟨_, a⟩ => ⟨_, a.smul c⟩⟩
  sup_mem := fun ⟨_, a⟩ ⟨_, b⟩ => a.sup b
  degree := ⟨⟨fun D => Exists.choose D.2, fun D D' => (Exists.choose_spec (D + D').2).unique ((Exists.choose_spec D.2).add (Exists.choose_spec D'.2))⟩,
    fun c D => (Exists.choose_spec (c • D).2).unique ((Exists.choose_spec D.2).smul c)⟩
  degree_nonneg D p := by
    obtain ⟨A, B, a, b, e, f⟩ := Exists.choose_spec D.2
    refine (sub_nonneg.2 (mass_mono (sup_eq_left.1 (div_ext (isDiv_sup a b) a fun y => ?_)))).trans e.ge
    simpa using (p y).trans (f y).le

def toDiv : Divisor G P →+ (divisors F).group where
  toFun E := ⟨fun y => E y.1, (exists_rational F E).elim fun A h => ⟨_, A, 0, h.1, F.div_zero, rfl, fun y => by simpa using h.2 y y.2⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {F}

theorem toDiv_smul {c : ℝ} (E : Divisor G P) (p : 0 ≤ c) : toDiv F (c • E) = c • toDiv F E :=
  Subtype.ext (funext fun y => show (c • E) y.1 = c * E y.1 by simp [p])

theorem toDiv_sup (E E') : toDiv F (E ⊔ E') = toDiv F E ⊔ toDiv F E' := rfl

theorem toDiv_inj (a : F.Div A) (b : F.Div B) (h : toDiv F A = toDiv F B) : A = B := div_ext a b (congrFun (congrArg Subtype.val h))

theorem degree_toDiv (d : F.Div E) : (divisors F).degree (toDiv F E) = E.mass :=
  Diff.unique (Exists.choose_spec (toDiv F E).2) ⟨E, 0, d, F.div_zero, by simp, fun _ => (sub_zero _).symm⟩

theorem sub_inf_sub (A E E') : (toDiv F A - toDiv F E) ⊓ (toDiv F A - toDiv F E') = toDiv F A - toDiv F (E ⊔ E') :=
  Subtype.ext (funext fun y => min_sub_sub_left (A y.1) (E y.1) (E' y.1))

theorem le_of_sub_le (d : F.Div E) (d' : F.Div E') (h : toDiv F A - toDiv F E ≤ toDiv F A - toDiv F E') : E' ≤ E :=
  sup_eq_left.1 (toDiv_inj (isDiv_sup d d') d (sub_right_injective ((sub_inf_sub A E E').symm.trans (inf_eq_left.2 h))))

theorem exists_toDiv (D : (divisors F).group) : ∃ A B, F.Div A ∧ F.Div B ∧ D = toDiv F A - toDiv F B :=
  have ⟨_, A, B, a, b, _, f⟩ := D.2
  ⟨A, B, a, b, Subtype.ext (funext f)⟩

theorem exists_common (D : ι → (divisors F).group) :
    ∃ (A : _) (E : ι → _), F.Div A ∧ (∀ i, F.Div (E i)) ∧ D = fun i => toDiv F A - toDiv F (E i) := by
  classical
  have := Fintype.ofFinite ι
  choose A B a b e using fun i => exists_toDiv (D i)
  have s (s : Finset ι) : F.Div (∑ i ∈ s, A i) := Finset.sum_induction _ F.Div (fun _ _ => .add) F.div_zero fun i _ => a i
  refine ⟨_, _, s .univ, fun i => (s (Finset.univ.erase i)).add (b i), funext fun i => ?_⟩
  rw [e, ← Finset.sum_erase_add _ A (Finset.mem_univ i), map_add, map_add]; abel

end Maass.Slopes
