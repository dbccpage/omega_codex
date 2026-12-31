import Gln.GaussianModel.Foundations.Cube.Volumes.MaximumOfRanks
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Defs

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Matrix GaussianFoundations.Cost GaussianFoundations.Cube GaussianFoundations.Cube.CubeVolumes
variable {K A ι : Type} [Field K] [Ring A] [Fintype ι] [DecidableEq ι] {Φ : Coeffs K A} {v : AbsoluteValue K ℝ} {T : Letters ι} {ε q b : ℝ}

variable (Φ) in
theorem val_zero : ∀ᶠ n in Φ.U, Φ.val 0 n = 0 := by simpa using Φ.val_add 0 0

variable (Φ) in
theorem val_int (z : ℤ) : ∀ᶠ n in Φ.U, Φ.val z n = z := by
  induction z with
  | zero => simpa using val_zero Φ
  | succ z h => filter_upwards [h, Φ.val_one, Φ.val_add z 1]; simp +contextual
  | pred z h =>
    filter_upwards [h, Φ.val_one, Φ.val_add (-z - 1) 1] with n a b c
    push_cast at *
    rw [eq_sub_iff_add_eq, ← a, ← b, ← c, sub_add_cancel]

theorem small_nil : Φ.Small v 0 b := fun c _ => (val_zero Φ).mono fun n h i j => by simp [h, Real.exp_nonneg]

theorem small_int (z : ℤ) (hb : 0 ≤ b) : Φ.Small v z b := fun c hc => by
  have := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp Φ.tendsto).const_mul_atTop (hb.trans_lt hc))
  filter_upwards [val_int Φ z, this.eventually_ge_atTop (v z)] with n h l i j
  rw [h, ← diagonal_intCast, diagonal_apply]; split_ifs
  exacts [l, by simp [Real.exp_nonneg]]

theorem int_mem (g : Matrix ι ι ℤ) (hε : 0 < ε) (hb : 0 ≤ b) : term (g.map Int.cast) 1 b ∈ leftOrder ι Φ v ε :=
  Subring.subset_closure ⟨_, _, fun _ _ => small_int _ (by positivity), rfl⟩

theorem letter_mem {g l} (h : (g, l) ∈ T) : term (g.map Int.cast) 1 (q * l) ∈ rightOrder Φ T q v ε := Subring.subset_closure (.inr ⟨_, h, rfl⟩)

theorem scalar_mem {a} (h : Φ.Small v a (b / ε)) : term (scalar ι a) 1 b ∈ rightOrder Φ T q v ε := Subring.subset_closure (.inl ⟨_, _, h, rfl⟩)

theorem word_mem {w l} (h : T.Word w l) : term (w.map Int.cast) 1 (q * l) ∈ rightOrder Φ T q v ε := by
  induction h with
  | one => simp
  | @mul g w l m a _ b =>
    convert mul_mem (letter_mem a) b
    rw [term_mul, mul_one, Nat.cast_add, mul_add]
    exact congrArg (term · _ _) (Matrix.map_mul (f := Int.castRingHom A))

theorem orders (hv : Φ.Bounded v) (hε : 0 < ε) (hq : 0 ≤ q) (hT : T.Spans) : Orders (leftOrder ι Φ v ε) (rightOrder Φ T q v ε) where
  le := Subring.closure_le.2 <| by
    rintro _ (⟨a, e, h, rfl⟩ | ⟨p, -, rfl⟩)
    · refine Subring.subset_closure ⟨_, _, fun i j => ?_, rfl⟩
      rw [scalar_apply, diagonal_apply]; split_ifs; exacts [h, small_nil]
    · exact int_mem _ hε (by positivity)
  gate γ := Subsingleton.elim 1 γ ▸ one_mem _
  loc g h := Subsingleton.elim 1 (loc g h) ▸ one_mem _
  shift {e} he := Subring.subset_closure (.inl ⟨1, e, small_one (by positivity), by simp [shift]⟩)
  bounded {x} hx := by
    clear hx
    induction x using induction with
    | zero => simp
    | add x y h h' => filter_upwards [h, h'] with e h h'; rw [mul_add]; exact add_mem h h'
    | term a γ f =>
      obtain rfl := Subsingleton.elim 1 γ
      simp only [shift_mul_term]
      induction a using Matrix.induction_on' with
      | h_zero => simp [term]
      | h_add a b h h' => filter_upwards [h, h'] with e h h'; simpa [term] using add_mem h h'
      | h_std_basis i j a =>
        obtain ⟨b, hb⟩ := hv a; obtain ⟨l, hl⟩ := hT i j
        filter_upwards [eventually_ge_atTop (b * ε - f + q * l)] with e he
        convert mul_mem (scalar_mem (b := e + f - q * l) (small_mono hb ((le_div_iff₀ hε).2 (by linarith)))) (word_mem (q := q) hl)
        rw [term_mul, mul_one, sub_add_cancel]; congr 1
        ext; simp [single_apply]

section
variable {t ε' : ℝ} {x : Entry A ι} (h : ∀ a e, Φ.Small v a (e / ε) → Φ.Small v a (t * e / ε'))
include h

theorem magnify_mem_leftOrder (hx : x ∈ leftOrder ι Φ v ε) : magnusAuxiliaryRingMap t x ∈ leftOrder ι Φ v ε' :=
  (Subring.closure_le (t := (leftOrder ι Φ v ε').comap (magnusAuxiliaryRingMap t))).2 (by
    rintro _ ⟨a, e, ha, rfl⟩; exact Subring.subset_closure (R := Entry A ι) ⟨a, _, fun i j => h _ e (ha i j), by simp⟩) hx

theorem magnify_mem_rightOrder (hx : x ∈ rightOrder Φ T 1 v ε) : magnusAuxiliaryRingMap t x ∈ rightOrder Φ T t v ε' :=
  (Subring.closure_le (t := (rightOrder Φ T t v ε').comap (magnusAuxiliaryRingMap t))).2 (by
    rintro _ (⟨a, e, ha, rfl⟩ | ⟨p, hp, rfl⟩) <;> apply Subring.subset_closure (R := Entry A ι)
    exacts [.inl ⟨a, _, h _ e ha, by simp⟩, .inr ⟨p, hp, by simp⟩]) hx
end

variable (Φ ι v) in
def sized (b : ℝ) : AddSubgroup (Entry A ι) := AddSubgroup.closure {x | ∃ a e, (∀ r s, Φ.Small v (a r s) b) ∧ x = term a 1 e}

theorem magnification_mem_sized (t : ℝ) {x : Entry A ι} (hx : x ∈ sized ι Φ v b) : magnusAuxiliaryRingMap t x ∈ sized ι Φ v b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h => obtain ⟨a, e, h, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨a, t * e, h, by simp⟩
  | zero => simp
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | neg x _ h => simpa using h

theorem eventually_sized (hv : Φ.Bounded v) (x : Entry A ι) : ∀ᶠ b in atTop, x ∈ sized ι Φ v b := by
  induction x using induction with
  | zero => simp
  | add x y h h' => filter_upwards [h, h'] with b using add_mem
  | term a γ e =>
    choose b hb using hv
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (b (a i j))] with c h
    exact AddSubgroup.subset_closure ⟨a, e, fun i j => small_mono (hb _) (h i j), by rw [Subsingleton.elim γ 1]⟩

theorem short_sized {x : Entry A ι} (hx : x ∈ shorts A ι) : x ∈ sized ι Φ v 0 := by
  refine AddSubgroup.closure_mono (fun y hy => ?_) (Subring.mem_closure_iff.1 hx)
  obtain ⟨g, e, h⟩ : ∃ (g : Matrix ι ι ℤ) (e : ℝ), y = term ((Int.castRingHom A).mapMatrix g) 1 e := by
    induction hy using Submonoid.closure_induction with
    | mem y h => exact h
    | one => exact ⟨1, 0, by simp⟩
    | mul y z _ _ h h' => obtain ⟨g, e, rfl⟩ := h; obtain ⟨k, f, rfl⟩ := h'; exact ⟨g * k, e + f, by rw [term_mul, map_mul, mul_one]⟩
  exact ⟨_, e, fun _ _ => small_int _ le_rfl, h⟩

variable {P : Type} [Fintype P] {v : P → AbsoluteValue K ℝ} (X : MatrixWeightDataCost Φ T q v)

theorem cost_one_le_constant {α β : Type} [Fintype α] [Fintype β] {m : Matrix α β (Entry A ι)} (h : 0 < X.cost m) :
    1 ≤ X.cost (1 : Matrix Unit Unit (Entry A ι)) :=
  le_of_add_le_add_right ((X.weightCondition₅Cost.unit m h).trans (X.weightCondition₅Cost.add ..))

theorem cost_one_le_localValue_one (h : 1 ≤ X.cost (1 : Matrix Unit Unit (Entry A ι))) (p) (hε : 0 < ε) : 1 ≤ X.costAt p ε (1 : Matrix Unit Unit (Entry A ι)) :=
  (eq_of_mean (fun p => (X.isWeightAt p ε hε).one) (le_trans (by gcongr) (X.product ε _ hε)) p).ge

end Maass.HardSubspace₂.Volume
