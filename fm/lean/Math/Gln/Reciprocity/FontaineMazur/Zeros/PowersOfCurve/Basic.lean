import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.DivisorBounds
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [Countable ι]
  [DecidableEq ι] {E : ι → ι → Pt K → ℝ} {β A B e : ℝ} {s : Finset ι} {j : ι} {P P' D D' : ι → Pt K → ℝ} {Ψ : Pt K → ℝ}

omit [Countable ι] [DecidableEq ι] in
theorem Ample.degree_nonneg (h : Ample Q β A B s P D) (j : ι) : 0 ≤ A :=
  (deg_nonneg (h.bounded j).nonneg).trans (h.bounded j).deg_le

omit [Countable ι] in
theorem Ample.room_erase (h : Ample Q β A B s P D) (hj : j ∈ s) {l : ι} (hl : l ∈ s) :
    deg (P l) + (A + β) + #(s.erase j) * β < 1 := by
  rw [cast_card_erase_of_mem hj]
  linarith [h.room l hl]

omit [Countable ι] in
theorem Ample.add_lt_one (h : Ample Q β A B s P D) (hE : Edges Q β E) (hj : j ∈ s) : A + β < 1 := by
  linarith [h.room_erase hj hj, deg_nonneg (h.test j).nonneg, mul_nonneg (#(s.erase j)).cast_nonneg hE.pos.le]

omit [Countable ι] in
theorem Ample.isSlight_base (h : Ample Q β A B s P D) (hE : Edges Q β E) (hj : j ∈ s) : IsSlight (D j) :=
  (h.bounded j).isSlight (by linarith [h.add_lt_one hE hj, hE.pos])

theorem Ample.fibre (h : Ample Q β A B s P D) (hE : Edges Q β E) (hj : j ∈ s) (x : Pt K) :
    Ample Q β (A + β) (B + x.freq * β) (s.erase j) P fun l => D l + left x (E j l) :=
  ⟨h.test, fun l => (h.bounded l).add ((hE.bounded j l).left x), fun _ hl => h.room_erase hj (mem_of_mem_erase hl)⟩

theorem Ample.old (h : Ample Q β A B s P D) : Ample Q β 0 0 s P 0 :=
  ⟨h.test, fun _ => .zero le_rfl le_rfl, fun l hl => by linarith [h.room l hl, h.degree_nonneg l]⟩

omit [Countable ι] [DecidableEq ι] in
theorem Ample.specialise (h : Ample Q β A B s P D) : Ample Q β 0 0 s (fun l => P l + D l) 0 :=
  ⟨fun l => (h.test l).add (h.bounded l).toIsTestDivisor, fun _ => .zero le_rfl le_rfl, fun l hl => by
    linarith [h.room l hl, (h.bounded l).deg_le, (h.test l).deg_add (h.bounded l).toIsTestDivisor]⟩

omit [Countable ι] in
theorem piecewise_insert_eq_add {M : Type*} [AddCommGroup M] (f g : ι → M) (out : j ∉ s) :
    (insert j s).piecewise f g = s.piecewise f g + Pi.single j (f j - g j) := by
  funext l
  by_cases h : l = j <;> simp [piecewise, h, out]

omit [Countable ι] in
theorem raise_between {p : (ι → Pt K → ℝ) → Prop} (hD : ∀ l, Bounded Q A B (D l)) (hD' : ∀ l, Bounded Q A B (D' l))
    (le : D ≤ D') (start : p D)
    (raise : ∀ j ∈ s, ∀ (D : ι → Pt K → ℝ) Ψ, IsTestDivisor Ψ → (∀ l, Bounded Q A B (D l)) →
      (∀ l, Bounded Q A B ((D + Pi.single j Ψ : ι → Pt K → ℝ) l)) → p D → p (D + Pi.single j Ψ)) :
    p (s.piecewise D' D) := by
  have all (t : Finset ι) (l : ι) : Bounded Q A B (t.piecewise D' D l) := t.piecewise_cases _ _ _ (hD' l) (hD l)
  induction s using Finset.induction_on with
  | empty => simpa using start
  | insert j s out ih =>
    have next := all (insert j s)
    rw [piecewise_insert_eq_add _ _ out] at next ⊢
    exact raise j (mem_insert_self ..) _ _ ((hD' j).toIsTestDivisor.sub (hD j).toIsTestDivisor (le j)) (all s) next
      (ih fun l hl => raise l (mem_insert_of_mem hl))

theorem raise_induction {p : (ι → Pt K → ℝ) → Prop} (hD : ∀ l, Bounded Q A B (D l))
    (zero : ∀ D : ι → Pt K → ℝ, (∀ l, Bounded Q A B (D l)) → (∀ l ∈ s, D l = 0) → p D)
    (raise : ∀ j ∈ s, ∀ (D : ι → Pt K → ℝ) Ψ, IsTestDivisor Ψ → (∀ l, Bounded Q A B (D l)) →
      (∀ l, Bounded Q A B ((D + Pi.single j Ψ : ι → Pt K → ℝ) l)) → p D → p (D + Pi.single j Ψ)) : p D := by
  have start (l : ι) : Bounded Q A B (s.piecewise 0 D l) := s.piecewise_cases _ _ _
    (.zero ((deg_nonneg (hD l).nonneg).trans (hD l).deg_le) ((wt_nonneg (hD l).nonneg).trans (hD l).wt_le)) (hD l)
  simpa [piecewise_same] using raise_between start hD (s.piecewise_le_of_le_of_le (fun l => (hD l).nonneg) le_rfl)
    (zero _ start fun l hl => by simp [hl]) raise

namespace Euler

variable (χ : Euler Q E)

omit [Countable ι] in
theorem chi_congr_on (h : ∀ l ∈ s, P l = P' l ∧ D l = D' l) : χ.chi s P D e = χ.chi s P' D' e :=
  congrArg₂ (· + e * ·) (χ.degree_congr fun l hl => by simp [h l hl]) (χ.rank_congr fun l hl => by simp [h l hl])

theorem chi_of_zero (h : ∀ l ∈ s, D l = 0) : χ.chi s P D e = e * χ.rank s fun l => 1 - deg (P l) := by
  rw [χ.chi_congr_on (P' := P) (D' := 0) fun l hl => ⟨rfl, h l hl⟩]
  simp [chi, χ.degree_zero, deg_zero]

theorem rank_eq_chi (hj : j ∈ s) : (χ.rank s fun l => 1 - deg (P l)) = χ.chi (s.erase j) P (E j) (1 - deg (P j)) :=
  χ.rank_eq hj _

theorem rank_sub_single (hj : j ∈ s) (e : ι → ℝ) (a : ℝ) :
    χ.rank s (e - Pi.single j a) = χ.rank s e - a * χ.rank (s.erase j) fun l => e l - deg (E j l) := by
  rw [χ.rank_eq hj, χ.rank_eq hj e,
    χ.degree_congr (s := s.erase j) (e' := e) (D := E j) (D' := E j) fun l hl => by simp [ne_of_mem_erase hl],
    χ.rank_congr (s := s.erase j) (e' := fun l => e l - deg (E j l))
      fun l hl => by simp [ne_of_mem_erase hl]]
  simp only [Pi.sub_apply, Pi.single_eq_same]
  ring

end Euler

namespace Curves

variable (C : Curves G Q ι)

theorem divisor_subspace_anti (j : ι) {P P' : Pt K → ℝ} (hP : IsTestDivisor P) (hP' : IsTestDivisor P') (le : P ≤ P') :
    C.old j P' ≤ C.old j P := by
  rw [← inf_eq_right, ← C.mapSupEqInf j hP hP', sup_eq_right.2 le]

theorem val_eq_max_one_sub_deg (j : ι) {P : Pt K → ℝ} (hP : IsTestDivisor P) : val (C.old j P) = max (1 - deg P) 0 := by
  simpa [C.far_zero, deg_zero] using C.val_inf j hP ((Bounded.zero (Q := Q) le_rfl le_rfl).isSlight one_pos)

theorem on_space : G.IsSupportedOnFactors (s : Set ι) (C.space E s P D) :=
  .inf (.finsetInf fun i hi => .finsetInf fun l hl => (C.on_link i l _).mono (Set.pair_subset hi hl))
    (.finsetInf fun l hl => ((C.onSingleton l _).inf (C.on_far l _)).mono (Set.singleton_subset_iff.2 hl))

omit [DecidableEq ι] in
theorem degGE_inf_link : (s.inf fun i => s.inf fun j => C.link i j (E i j)).DegGE 0 := by
  simpa using Bundle.Sub.DegGE.finsetInf (s := s) fun i _ => .finsetInf (s := s) fun j _ => C.degGE_link i j (E i j)

theorem finDeg_space (hE : Edges Q β E) (h : Ample Q β A B s P D) : (C.space E s P D).FinDeg :=
  C.degGE_inf_link.finDeg.inf (.finsetInf fun l hl => (C.degGE_zero_copy l _).finDeg.inf (C.finDeg_far l (h.isSlight_base hE hl)))

theorem degGE_space : (C.space E s P 0).DegGE 0 :=
  C.degGE_inf_link.inf_zero (by simpa [C.far_zero] using Bundle.Sub.DegGE.finsetInf (s := s) fun j _ => C.degGE_zero_copy j (P j))

theorem space_le (hj : j ∈ s) : C.space E s P D ≤ C.old j (P j) ⊓ C.far j (D j) :=
  inf_le_right.trans (Finset.inf_le hj)

theorem space_congr (h : ∀ l ∈ s, P l = P' l ∧ D l = D' l) : C.space E s P D = C.space E s P' D' :=
  congrArg (_ ⊓ ·) (inf_congr rfl fun l hl => by simp [h l hl])

theorem space_eq_inf {X : G.Sub} (hj : j ∈ s) (other : ∀ l ≠ j, P' l = P l ∧ D' l = D l)
    (here : C.old j (P' j) ⊓ C.far j (D' j) = C.old j (P j) ⊓ C.far j (D j) ⊓ X) :
    C.space E s P' D' = C.space E s P D ⊓ X := by
  rw [space, space, inf_assoc]
  congr 1
  rw [← insert_erase hj, inf_insert, inf_insert, here, inf_right_comm _ X]
  congr 2
  exact inf_congr rfl fun l hl => by simp [other l (ne_of_mem_erase hl)]

theorem space_add_single_eq_inf (hj : j ∈ s) (hP : IsTestDivisor (P j)) (hΨ : IsTestDivisor Ψ) :
    C.space E s (P + Pi.single j Ψ) D = C.space E s P D ⊓ C.old j (P j + Ψ) :=
  C.space_eq_inf hj (fun l hl => by simp [hl]) (by
    rw [inf_right_comm, inf_eq_right.2 (C.divisor_subspace_anti j hP (hP.add hΨ) (le_add_of_nonneg_right hΨ.nonneg))]; simp)

theorem space_add_far (hj : j ∈ s) (hD : IsTestDivisor (D j)) (hΨ : 0 ≤ Ψ) (slight : IsSlight (D j + Ψ)) :
    C.space E s P (D + Pi.single j Ψ) = C.space E s P D ⊓ (C.old j (P j) ⊓ C.far j (D j + Ψ)) :=
  C.space_eq_inf hj (fun l hl => by simp [hl]) (by
    rw [inf_eq_right.2 (inf_le_inf_left _ (C.far_anti j hD slight (le_add_of_nonneg_right hΨ)))]; simp)

end Curves

end FontaineMazurTheory.Zeros
