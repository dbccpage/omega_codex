import Gln.GaussianModel.Varieties.Heart.Toric.Angles
import Gln.GaussianModel.Varieties.Heart.Toric.Depth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes.Large GaussianCohomology GaussianVarieties.Heart.Graded Submodule
open RamanujanBound.Axes (space)
open FormsAsCovers.Hall.Angles (RankFn)
variable {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra Qbar R] {r c : ℕ} {M : Graded R r} [Coherent M]

def Graded.power (M : Graded R r) (c : ℕ) (a : ℤ) (j : Fin (r + 1)) : M.twist (a - c) ⟶ M.twist a :=
  homMk (M.P.axis j ^ c) (fun h => pow_mem (M := M) j (by rwa [add_sub_assoc])) fun i v => congr($((M.P.comm j i).pow_left c) v)

variable (M c) in
structure Cones where
  Q : ℕ → ℤ → (space r).Mod R
  π (i : ℕ) (a : ℤ) : (M.twist a).obj ⟶ Q i a
  iso (a : ℤ) : IsIso (π 0 a)
  sheaf (i : ℕ) (a g : ℤ) : ∀ j < 0, (Q i a).obj.hl g j = 0
  step (i : Fin (r + 1)) (a : ℤ) : ∃ x p, IsTri x p ∧ π i (a - c) ≫ x = arrow (M.power c a i) ≫ π i a ∧ π i a ≫ p = π (i + 1) a

theorem nonempty_cones (B : ℕ → Submodule R M.V) (zero : B 0 = ⊥) (stable : ∀ i j, B i ≤ (B i).comap (M.P.axis j))
    (succ : ∀ i : Fin (r + 1), B (i + 1) = B i ⊔ (M.P.axis i ^ c).range) (reg : ∀ (i : Fin (r + 1)) v, (M.P.axis i ^ c) v ∈ B i → v ∈ B i)
    (homog : ∀ (i : Fin (r + 1)) a, M.P.deg a ⊓ B (i + 1) ≤ B i ⊔ (M.P.deg (a - c)).map (M.P.axis i ^ c)) : Nonempty (Cones c M) := by
  let Q (i : ℕ) : Graded R r := ⟨⟨fun a => (M.P.deg a).map (B i).mkQ, fun j => mapQ _ _ _ (stable i j), fun j _ _ ⟨v, m, e⟩ => e ▸ ⟨_, M.P.axis_mem j m, rfl⟩,
    fun j k => linearMap_qext _ (congrArg ((B i).mkQ ∘ₗ ·) (M.P.comm j k))⟩⟩
  let π (i) : M ⟶ Q i := homMk (B i).mkQ mem_map_of_mem fun _ _ => rfl
  let p (i : Fin (r + 1)) : Q i ⟶ Q (i + 1) := homMk (factor (le_sup_left.trans (succ i).ge)) (fun ⟨v, m, e⟩ => e ▸ ⟨v, m, rfl⟩) fun _ => (mkQ_surjective _).forall.2 fun _ => rfl
  have null (i v) : lin (π i) v = 0 ↔ v ∈ B i := Quotient.mk_eq_zero _
  have short (i : Fin (r + 1)) (a) : Short 0 ((Q i).power c a i) (twistMap (p i) a) := by
    constructor
    · rintro _ _ ⟨v, -, rfl⟩
      exact (congrArg (lin (p i)) (lin_pow (π i) i v).symm).trans ((null (i + 1) _).2 ((succ i).ge (mem_sup_right ⟨v, rfl⟩)))
    · rintro _ - _ ⟨v, -, rfl⟩ z
      exact (null ..).2 (reg i v ((null ..).1 ((lin_pow (π i) i v).trans z)))
    · rintro g - _ ⟨⟨v, m, rfl⟩, z⟩
      obtain ⟨u, k, _, ⟨w, m, rfl⟩, rfl⟩ := mem_sup.1 (homog i _ ⟨m, (null (i + 1) v).1 z⟩)
      exact ⟨_, ⟨w, by rwa [← add_sub_assoc], rfl⟩, (lin_pow (π i) i w).symm.trans (show _ = lin (π i) _ by rw [map_add, (null ..).2 k, zero_add])⟩
    · rintro _ - _ ⟨v, m, rfl⟩
      exact ⟨_, ⟨v, m, rfl⟩, rfl⟩
  have iso (a) : IsIso (twistMap (π 0) a) := ⟨homMk ((B 0).liftQ .id (by simp [zero])) (by rintro _ _ ⟨_, m, rfl⟩; exact m) fun _ => (mkQ_surjective _).forall.2 fun _ => rfl, rfl,
    hom_ext ((mkQ_surjective _).forall.2 fun _ => rfl)⟩
  have fin (i) (l : i ≤ r + 1) : ∀ a, Coherent ((Q i).twist a) := by
    induction i with
    | zero => exact fun a => ⟨(isFin _).prop_of_iso (asIso ((large R r).map (twistMap (π 0) a))) Coherent.out⟩
    | succ i h => exact fun a => ⟨(isFin _).ext_of_isTriangulatedClosed₃ _ (short ⟨i, l⟩ a).isTri.choose_spec (h (by omega) _).1 (h (by omega) _).1⟩
  have := fun i => fin (min i (r + 1)) (by simp)
  have step (i : Fin (r + 1)) (a u w) (e : u = i.1) (e' : w = i.1 + 1) [∀ a, Coherent ((Q u).twist a)] [∀ a, Coherent ((Q w).twist a)] : ∃ x p, IsTri x p ∧
      arrow (twistMap (π u) (a - c)) ≫ x = arrow (M.power c a i) ≫ arrow (twistMap (π u) a) ∧ arrow (twistMap (π u) a) ≫ p = arrow (twistMap (π w) a) := by
    subst e e'
    exact ⟨_, _, (short i a).arrow, by rw [arrow_comp, arrow_comp]; exact congrArg _ (hom_ext fun v => (lin_pow (π i) i v).symm), arrow_comp ..⟩
  exact ⟨_, fun i a => arrow (twistMap (π (min i (r + 1))) a), fun a => (ObjectProperty.isIso_hom_iff _).1 (inferInstanceAs (IsIso ((large R r).map (twistMap (π 0) a)))),
    fun _ _ _ _ l => cohomologyLength_of_obj_eq_zero _ _ (.inl l), fun i a => step i a _ _ (by omega) (by omega)⟩

variable (R r c) in
def cones : Cones c (line R r) := Nonempty.some <| nonempty_cones (box R r c) (by simp [box]) (fun _ => box_axis)
  (fun i => by simp only [box_eq, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]) (fun _ _ => box_regular)
  fun i _ => multiples_line.ge.trans ((multiples_succ i).trans_le (sup_le_sup_right (multiples_line.trans_le inf_le_right) _))

theorem hl_twist_line_eq_zero_of_neg {a g j : ℤ} (l : j < r) (neg : a + g + j < 0) : ((line R r).twist a).obj.obj.hl g j = 0 := by
  have K := cones R r 1
  have edge (i : ℕ) : ∀ a j : ℤ, i + j < r → a + g + j = -1 → (K.Q i a).obj.hl g j = 0 := by
    induction i with
    | zero =>
      intro a j l e
      have := K.iso a
      refine (cohomologyLength_congr₂ (asIso (K.π 0 a).hom) ..).symm.trans ((hl_large_twist_line (by omega) j).trans (ite_eq_right_iff.2 fun _ => ?_))
      rw [(Submodule.eq_bot_iff _).2 fun _ m => line_neg m (by omega)]; exact moduleDim_eq_zero_iff_realDim_nonpos.2 (by simp)
    | succ i h =>
      intro a j l e
      obtain k | k := lt_or_ge j 0; exact K.sheaf _ _ _ _ k
      obtain ⟨_, _, t, -⟩ := K.step ⟨i, by omega⟩ a
      simpa [h a j (by omega) e, h (a - 1) (j + 1) (by omega) (by omega)] using cohomologyLength_le_add (FinPart.isTri_iff.1 t).isExt.rot g j
  have all (n : ℕ) : ∀ (i : ℕ) (a j : ℤ), i + j < r → a + g + j < 0 → 0 ≤ a + g + n → (K.Q i a).obj.hl g j = 0 := by
    induction n with
    | zero => exact fun _ _ _ _ _ _ => K.sheaf _ _ _ _ (by omega)
    | succ n h =>
      intro i a j l neg e
      obtain k | k := lt_or_ge j 0; exact K.sheaf _ _ _ _ k
      by_cases k : a + g + j = -1; exact edge i a j l k
      obtain ⟨_, _, t, -⟩ := K.step ⟨i, by omega⟩ (a + 1)
      simpa [h i (a + 1) j l (by omega) (by omega), h (i + 1) (a + 1) (j + -1) (by omega) (by omega) (by omega)] using cohomologyLength_le_add (FinPart.isTri_iff.1 t).isExt.inv g j
  have := K.iso a
  exact (cohomologyLength_congr₂ (asIso (K.π 0 a).hom) ..).trans (all (-a - g).toNat 0 a j (by omega) neg (by omega))

variable (R r c) in
def powers (i : ℕ) (a : ℤ) := biproduct.desc fun j : Fin (r + 1) => if j < i then arrow ((line R r).power c a j) else 0

theorem Centred.regular [NeZero r] {s : Scale r} {θ F} (h : Centred s θ F) (start : s.b₀ = 0) (mid : |θ| ≤ Real.pi / 3) {g : ℤ} (far : g + s.far + 2 * r < 0) (pos : 0 ≤ g + c)
    (i : Fin (r + 1)) {a} (e : (c : ℤ) ∣ a - g) :
    F.r (powers R r c i a) + F.dim ((line R r).twist (a - c)).obj ≤ F.r (powers R r c (i + 1) a) + F.r (powers R r c i (a - c)) := by
  have K := cones R r c
  have := K.iso; have := s.le; have := Real.two_le_pi; have ⟨_, _⟩ := abs_le.1 mid
  have prev {a} (e : (c : ℤ) ∣ a - g) : (c : ℤ) ∣ a - c - g := sub_right_comm a g c ▸ e.sub dvd_rfl
  have zero (i : ℕ) : ∀ a j : ℤ, (c : ℤ) ∣ a - g → 0 < j → i + j < r → F.dim (K.Q i a⟦j⟧) = 0 := by
    induction i with
    | zero =>
      intro a j ⟨k, e⟩ p l
      rw [← F.dim_iso (asIso (K.π 0 a⟦j⟧'))]
      obtain m | m := le_or_gt k 0
      · exact h.above (above_of_hl_eq_zero (j := 1) fun n _ _ _ => (FormsAsCovers.Hall.Angles.Free.cohomologyLength_shift_obj ..).trans (hl_twist_line_eq_zero_of_neg (by omega) (by have : a ≤ g := (by nlinarith); omega)))
      · exact h.below ((below_of_hl_eq_zero fun n _ _ l => (regular_line.twist a (b := 0) (by nlinarith)).cohomologyLength_eq_zero l (by omega)).shifted j
          (by nlinarith [show (1 : ℝ) ≤ j from mod_cast p]))
    | succ i ih =>
      intro a j e p l
      obtain ⟨_, _, t, -⟩ := K.step ⟨i, by omega⟩ a
      refine (F.dim_nonneg _).antisymm' ((F.dim_le (t.isExt.shift j).rot).trans ?_)
      exact add_nonpos (ih a j e p (by omega)).le ((F.dim_iso ((shiftFunctorAdd _ j 1).app _)).ge.trans (ih _ _ (prev e) (by omega) (by omega)).le)
  have onto (i) (l : i < r) (a) (e : (c : ℤ) ∣ a - g) : F.r (K.π i a) = F.dim (K.Q i a) := by
    induction i with
    | zero => simpa using F.iso_comp (K.π 0 a) (𝟙 _)
    | succ i ih =>
      obtain ⟨_, _, t, -, w⟩ := K.step ⟨i, by omega⟩ a
      rw [← w, F.onto_comp (ih (by omega)), F.onto' t (zero _ _ _ (prev e) one_pos (by dsimp; omega))]
  have kill (i) (l : i ≤ r + 1) (a) : powers R r c i a ≫ K.π i a = 0 := biproduct.hom_ext' _ _ fun j => by
    suffices j < i → arrow ((line R r).power c a j) ≫ K.π i a = 0 by simpa [powers, ite_comp]
    induction i with
    | zero => nofun
    | succ i ih =>
      obtain ⟨_, _, t, v, w⟩ := K.step ⟨i, l⟩ a
      rw [← w, Nat.lt_succ_iff_lt_or_eq]
      rintro (k | rfl)
      exacts [by simp [reassoc_of% ih (by omega) k], by simp [← reassoc_of% v, t.zero]]
  have gain (i : Fin (r + 1)) (a) : F.r (powers R r c i a) + F.r (K.π i (a - c)) ≤ F.r (powers R r c (i + 1) a) := by
    obtain ⟨_, _, t, v, -⟩ := K.step i a
    have f := F.frobenius (biproduct.map fun j : Fin (r + 1) => if j < i then 𝟙 _ else 0) (powers R r c (i + 1) a) (K.π i a)
    rw [← Category.assoc, show _ ≫ powers R r c (i + 1) a = powers R r c i a from biproduct.hom_ext' _ _ fun j => by by_cases l : j < i <;> simp [powers, l, le_of_lt],
      kill _ i.2.le, F.zero] at f
    rw [← F.comp_inj (K.π ..) (F.inj' t (h.above ((above_of_hl_eq_zero (fun _ _ => K.sheaf _ _ _) le_rfl).shifted (-1)))), v]
    linarith [F.le_of_eq_comp (biproduct.ι (fun _ => ((line R r).twist (a - c)).obj) i) (𝟙 _) (g := powers R r c (i + 1) a ≫ K.π i a) (f := arrow ((line R r).power c a i) ≫ K.π i a) (by simp [powers])]
  have exact (i) (l : i ≤ r) : F.dim ((line R r).twist (a - c)).obj ≤ F.r (powers R r c i (a - c)) + F.r (K.π i (a - c)) := by
    induction i with
    | zero => exact le_add_of_nonneg_of_le (F.nonneg _) (by simpa using (F.comp_iso (𝟙 _) (K.π 0 (a - c))).ge)
    | succ i ih =>
      obtain ⟨_, _, t, -, w⟩ := K.step ⟨i, by omega⟩ (a - c)
      linarith [ih (by omega), gain ⟨i, by omega⟩ (a - c), onto i l _ (prev (prev e)), w ▸ F.le_comp_add' t (K.π i (a - c))]
  linarith [gain i a, exact i i.is_le]

end GaussianVarieties.Heart
