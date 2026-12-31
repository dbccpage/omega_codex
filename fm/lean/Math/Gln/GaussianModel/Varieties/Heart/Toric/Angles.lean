import Gln.GaussianModel.Varieties.Heart.Toric.Derived
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.EqualRanks
import Gln.GaussianModel.Cohomology.GenericBundles.Koszul
import Gln.GaussianModel.Cohomology.State.Koszul

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes.Large GaussianCohomology GaussianCohomology.Angles GaussianVarieties.Heart.Graded Finset
open RamanujanBound.Axes (space lines)
open FormsAsCovers.Hall.Angles (RankFn dim_rankFn)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {ι κ : Type} [Fintype ι] [Fintype κ]

def sumRank (F : ι → RankFn D) : RankFn D where
  r f := ∑ i, (F i).r f
  zero := by simp
  left _ _ := sum_le_sum fun _ _ => RankFn.left ..
  right _ _ := sum_le_sum fun _ _ => RankFn.right ..
  add_le _ _ := sum_add_distrib (M := ℝ) ▸ sum_le_sum fun _ _ => RankFn.add_le ..
  frobenius _ _ _ := by simp only [← sum_add_distrib]; exact sum_le_sum fun _ _ => RankFn.frobenius ..
  exact' t := by simp only [← sum_add_distrib, RankFn.exact' _ t]

theorem rank_map_matrix (F : RankFn D') (Ψ : D ⥤ D') [Ψ.Additive] {A : ι → D} {B : κ → D} (m : ∀ i j, A i ⟶ B j) :
    F.r (Ψ.map (biproduct.matrix m)) = F.r (biproduct.matrix fun i j => Ψ.map (m i j)) := by
  rw [← F.comp_iso _ (sumIso Ψ B).hom, ← F.iso_comp (sumIso Ψ A).inv]
  congr 1; ext; simp [← Ψ.map_comp]
end

variable {R ι : Type} [Ring R] [Norm R] [Neumann R] [Fintype ι] {r : ℕ} [NeZero r] {s : Scale r} {E : (space r).Mod R} {a b θ : ℝ} {n j : ℤ}

variable (R r) in
abbrev Up := FinPart.map (Axes.up r R)

variable (R r) in
abbrev Twist (n : ℤ) := (twists (space r) R).obj n

instance : (Twist R r n).CommShift ℤ := inferInstanceAs ((FinPart.map _).CommShift ℤ)
instance : (Twist R r n).IsTriangulated := inferInstanceAs (FinPart.map _).IsTriangulated

variable (s) in
abbrev Below (a : ℝ) (E : (space r).Mod R) : Prop := (s.lines R).below a ((Up R r).obj E)

variable (s) in
abbrev Above (a : ℝ) (E : (space r).Mod R) : Prop := (s.lines R).above a ((Up R r).obj E)

def upTwist (n : ℤ) (E : (space r).Mod R) : (FinPart.map ((lines r).twist R (n • 1))).obj ((Up R r).obj E) ≅ (Up R r).obj ((Twist R r n).obj E) :=
  ObjectProperty.isoMk _ (eqToIso (by rw [show n • (1 : Fin r → ℤ) = fun _ => n by ext; simp]; rfl) ≪≫ ((Axes.upTwist r R n).app E.obj).symm)

def untwist (n : ℤ) (E : (space r).Mod R) : (Twist R r (-n)).obj ((Twist R r n).obj E) ≅ E :=
  ObjectProperty.isoMk _ (((space r).twistAdd R n (-n) 0 (by simp) ≪≫ (space r).twistZero R).app E.obj)

theorem Below.twist (h : Below s a E) (k : |n| ≤ s.v) (l : a + s.ε ≤ b := by angles) : Below s b ((Twist R r n).obj E) :=
  (((s.turns_lines R k).below h).of_iso (upTwist n E)).mono l

theorem Above.twist (h : Above s a E) (k : |n| ≤ s.v) (l : b ≤ a - s.ε := by angles) : Above s b ((Twist R r n).obj E) :=
  (((s.turns_lines R k).above h).of_iso (upTwist n E)).mono l

theorem Below.shifted (h : Below s a E) (n : ℤ) (l : a ≤ b + n * π := by angles) : Below s b (E⟦n⟧) := (h.shift n l).of_iso (((Up R r).commShiftIso n).app E).symm

theorem Above.shifted (h : Above s a E) (n : ℤ) (l : b + n * π ≤ a := by angles) : Above s b (E⟦n⟧) := (h.shift n l).of_iso (((Up R r).commShiftIso n).app E).symm

theorem hl_up_eq_zero_of_mem_box {c} (h : ∀ n ≤ r, E.obj.hl (c + n) j = 0) {g} (m : g ∈ Lines.box r c) : ((Up R r).obj E).obj.hl g j = 0 :=
  nonpos_iff_eq_zero.1 (((Axes.exists_cohomologyLength_up_le r).choose_spec R _ c j g m).trans (mul_eq_zero_of_right _ (sum_eq_zero fun n m => h n (mem_range_succ_iff.1 m))).le)

theorem above_of_hl_eq_zero (h : ∀ n ≤ r, ∀ i < j, E.obj.hl (s.far + n) i = 0) (l : a ≤ j * π - s.ε := by angles) : Above s a E :=
  Slicing.upper_obj.1 (s.upper_of_box (j := j) (fun _ m i l => hl_up_eq_zero_of_mem_box (h · · i l) m) (by linarith [s.pos]))

theorem below_of_hl_eq_zero (h : ∀ n ≥ s.b₀, ∀ i > 0, E.obj.hl n i = 0) : Below s s.ε E :=
  s.below_of_box (j := 0) (fun _ m i l => hl_up_eq_zero_of_mem_box (fun _ _ => h _ (by omega) i l) m) (by simp; linarith [s.pos])

theorem above_obj [Algebra Qbar R] (M : Graded R r) [Coherent M] : Above s (-s.ε) M.obj := above_of_hl_eq_zero (j := 0) fun _ _ _ l => cohomologyLength_of_obj_eq_zero _ _ (.inl l)

variable (s) in
structure Centred (θ : ℝ) (F : RankFn ((space r).Mod R)) : Prop where
  below {E : (space r).Mod R} : Below s (θ - π / 2 - s.ε) E → F.dim E = 0
  above {E : (space r).Mod R} : Above s (θ + π / 2 + s.ε) E → F.dim E = 0

variable (R) in
def gauge (s : Scale r) (θ : ℝ) (c : ι → ℕ) : RankFn ((space r).Mod R) := sumRank fun i => (((s.lines R).rankFn θ).comap (Up R r)).comap (Twist R r (c i))

theorem centred_gauge {c : ι → ℕ} (h : ∀ i, c i ≤ s.v) : Centred s θ (gauge R s θ c) := by
  constructor <;> refine fun k => sum_eq_zero fun i _ => ?_ <;> simp only [RankFn.r_id, RankFn.comap_dim, dim_rankFn]
  exacts [Stability.rk_of_below _ (k.twist (by simp [h]) le_rfl), Stability.rk_of_above _ (k.twist (by simp [h]) le_rfl)]

theorem between_cycles {Z} (t : IsExt Z E ((Twist R r 1).obj Z)) (h : (s.lines R).Between a b ((Up R r).obj E)) (one : 1 ≤ s.v) :
    (s.lines R).Between a (b + s.ε) ((Up R r).obj Z) := by
  have := s.pos; have := s.le; have := two_le_pi
  obtain ⟨c, -, z⟩ := (s.lines R).exists_between ((Up R r).obj Z)
  obtain ⟨N, l⟩ := exists_nat_ge (max (c + a) (c - b))
  replace z : (s.lines R).Between (a - N) (b + s.ε + N) _ := have ⟨_, _⟩ := max_le_iff.1 l; z.mono
  clear l
  induction N with
  | zero => exact z.mono
  | succ N ih =>
    have := N.cast_nonneg (α := ℝ)
    exact ih ⟨(t.map (Up R r)).above₁ h.above.mono (Above.twist z.above (by simpa) le_rfl),
      (Below.twist (n := -1) ((t.map (Up R r)).below₃ (θ := b + N) z.below h.below.mono) (by simpa)).of_iso ((Up R r).mapIso (untwist 1 Z))⟩

theorem Centred.koszul {F} (h : Centred s θ F) (low : Below s b E) (high : Above s a E) (k : |n| + 3 ≤ s.v) (l : θ - π / 2 + 4 * s.ε ≤ a := by angles)
    (m : b + 4 * s.ε ≤ θ + π / 2 := by angles) : Fintype.card (Finset (Fin (r + 1))) * F.dim ((Twist R r (n + 1)).obj E) ≤
      F.r (linearOn State.koszul n (n + 1) E) + F.r (linearOn State.koszul (n + 1) (n + 1 + 1) E) := by
  obtain ⟨Z, _, _, t, e⟩ := (State.exists_clifford (σ := Fin (r + 1))).choose_spec.exists_large E
  obtain ⟨i, t, tri⟩ := twist_triangle t e
  have := s.pos; have := abs_cases n
  obtain ⟨x, y⟩ := between_cycles t ((Slicing.Between.biproduct fun _ => ⟨high, low⟩).of_iso (sumIso ..).symm) (by omega)
  obtain ⟨l₁, t₁, e₁⟩ := tri n (n + 1) (add_comm ..)
  obtain ⟨l₂, t₂, e₂⟩ := tri (n + 1) (n + 1 + 1) (add_comm ..)
  obtain ⟨l₃, t₃, -⟩ := tri (n + 1 + 1) (n + 1 + 1 + 1) (add_comm ..)
  have ex : F.IsExact (l₁ ≫ (Twist R r _).map i) (l₂ ≫ (Twist R r _).map i) := ⟨by simp [t₂.zero_assoc], by
    rw [F.onto_comp (F.onto' t₁ (h.below ((Below.twist y (by omega) le_rfl).shifted 1))), F.comp_inj _ (F.inj' t₃ (h.above (
      (Above.twist x (abs_le.2 (by omega)) le_rfl).shifted (-1)))), F.exact t₂]⟩
  rw [e₁, e₂] at ex
  exact piece_of_exact ex (u := 1) (v := 1) (x := 1) (y := 1) (by simp) (by simp) (by simp)

theorem linear_twistIso [Algebra Qbar R] (M : Graded R r) [Coherent M] (c : Fin (r + 1) → ℤ) :
    (∑ i, c i • (twists (space r) R).times n (n + 1) M.obj ((space r).x i)) =
      (M.twistIso n).hom ≫ Graded.arrow (∑ i, c i • M.axis i rfl) ≫ (M.twistIso (n + 1)).inv := by
  simp only [map_sum, map_zsmul, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← twist_times_assoc]; simp

end GaussianVarieties.Heart
