import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs
import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.Main
import Mathlib.CategoryTheory.Triangulated.Adjunction

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Filter Topology Real RamanujanBound RamanujanBound.Descent
open scoped ENNReal

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Induced (T : Cond M) (S : Cond V) (U : M → V) : Prop where
  mem (X) : T.P X ↔ S.P (U X)
  Z (X) : T.Z X = S.Z (U X)
  mass_le (X) : T.mass X ≤ S.mass (U X)
  le_mass (X) : S.mass (U X) ≤ 2 * T.mass X
  below {θ X} : T.below θ X → S.below (θ + 1 / 5) (U X)
  above {θ X} : T.above θ X → S.above (θ - 1 / 5) (U X)
  of_below {θ X} : S.below θ (U X) → T.below (θ + 1 / 5) X

structure IsImage (S : Cond V) (τ : Stability M) (F : M → V) : Prop where
  mem (Y) : S.P Y ↔ ∃ X, Nonempty (F X ≅ Y)
  Z (X) : S.Z (F X) = τ.Z X
  mass (X) : S.mass (F X) = τ.mass X
  below {θ X} : S.below θ (F X) ↔ τ.below θ X
  above {θ X} : S.above θ (F X) ↔ τ.above θ X

variable [IsTriangulated V] [IsTriangulated M]

theorem exists_isImage (τ : Stability M) (F : M ⥤ V) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] : ∃ S, IsImage S τ F.obj := by
  let G := F.essImage.lift F F.obj_mem_essImage
  have : G.IsEquivalence := { essSurj := ⟨fun Y => ⟨_, ⟨ObjectProperty.isoMk _ Y.2.getIso⟩⟩⟩ }
  have j : G ⊣ G.inv := G.asEquivalence.toAdjunction
  let := j.rightAdjointCommShift ℤ
  have := j.commShift_of_leftAdjoint ℤ
  have := j.isTriangulated_rightAdjoint
  have e X : G.inv.obj (G.obj X) ≅ X := (G.asEquivalence.unitIso.app X).symm
  let S : Cond V := ⟨F.essImage, τ.comap G.inv⟩
  have m X : S.P (F.obj X) := F.obj_mem_essImage X
  exact ⟨S, fun _ => .rfl, fun X => (S.Z_eq (m X)).trans (τ.additive.iso (e X)),
    fun X => (S.mass_eq (m X)).trans ((τ.mass_comap G.inv _).trans (τ.mass_iso (e X))),
    @fun _ X => (exists_prop_of_true (m X)).trans (Slicing.below_congr (e X)),
    @fun _ X => (exists_prop_of_true (m X)).trans (Slicing.above_congr (e X))⟩

variable [HasCoproducts.{0} V] [HasProductsOfShape ℕ V] [HasCoproducts.{0} M] [HasProductsOfShape ℕ M]

omit [IsTriangulated V] in
theorem milnor_iff [Sized V] {σ : Slicing (FinPart V)} : σ.Milnor ↔ ∀ a b, Converges (isFin V) (fun X => (esize X).toReal)
    fun X => (∃ h, σ.above a ⟨X, h⟩) ∧ ∃ h, σ.below b ⟨X, h⟩ := by
  have u {A B : ℕ → V} (f : ∀ n, A n ⟶ B n) (a : ∀ n, isFin V (A n)) (b : ∀ n, isFin V (B n)) :
      ∑' n, coneSize (f n) ≠ ∞ ↔ Summable fun n => (esize (cone (f n))).toReal :=
    ⟨ENNReal.summable_toReal, fun s => ne_of_eq_of_ne (tsum_congr fun n => (ENNReal.ofReal_toReal (mem_cone _ (f n) (a n) (b n)).ne).symm)
      s.tsum_ofReal_ne_top⟩
  have v {A B : ℕ → V} (f : ∀ n, A n ⟶ B n) (a : ∀ n, isFin V (A n)) (b : ∀ n, isFin V (B n)) :
      Tendsto (fun n => (esize (cone (f n))).toReal) atTop (𝓝 0) ↔ Tendsto (fun n => coneSize (f n)) atTop (𝓝 0) :=
    ENNReal.tendsto_toReal_zero_iff fun n => (mem_cone _ (f n) (a n) (b n)).ne
  refine ⟨fun h a b => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> intro A f L i k s t
  · have m n := (k n).1.fst
    have b : σ.Bounded fun n => ⟨A n, m n⟩ := ⟨a, b, fun n => ⟨(k n).1.snd, (k n).2.snd⟩⟩
    replace s := (u f m fun _ => m _).2 s
    have p := h.fin_colimit b s t
    exact ⟨p, (v i m fun _ => p).2 (h.colimit b s t)⟩
  · have m n := (k n).1.fst
    have b : σ.Bounded fun n => ⟨A n, m n⟩ := ⟨a, b, fun n => ⟨(k n).1.snd, (k n).2.snd⟩⟩
    replace s := (u f (fun _ => m _) m).2 s
    have p := h.fin_limit b s t
    exact ⟨p, (v i (fun _ => p) m).2 (h.limit b s t)⟩
  all_goals obtain ⟨a, b, k⟩ := k; have m n := (A n).2
  · have c := (h a b).colimit (fun n => ⟨⟨m n, (k n).1⟩, m n, (k n).2⟩) (ENNReal.summable_toReal s) t
    exact (v i m fun _ => c.1).1 c.2
  · have c := (h a b).limit (fun n => ⟨⟨m n, (k n).1⟩, m n, (k n).2⟩) (ENNReal.summable_toReal s) t
    exact (v i (fun _ => c.1) m).1 c.2

namespace Stable

def ofSpacious [Sized V] {σ : Stability (FinPart V)} (h : σ.Spacious) : Stable V where
  P := isFin V
  σ := σ
  converges a b := by
    obtain ⟨C, -, l⟩ := h.norm_le
    obtain ⟨C', l'⟩ := h.mass_le
    refine (milnor_iff.1 h.milnor a b).of_le (C := C) (C' := C') (fun _ h => h.1.fst) (by simp) (by simp) fun X m => ?_
    rw [Cond.mass_eq _ m]; exact ⟨l ⟨X, m⟩, l' ⟨X, m⟩⟩

def restrict (S : Stable V) (T : Cond V) {η C : ℝ} (closed : ∀ X, S.P X → IsInConeClosure S.mass T.P X → T.P X)
    (below : ∀ θ X, T.below θ X → S.below (θ + η) X) (above : ∀ θ X, T.above θ X → S.above (θ - η) X)
    (l : ∀ X, T.P X → S.mass X ≤ C * T.mass X ∧ T.mass X ≤ C * S.mass X) : Stable V where
  toCond := T
  converges a b := .of_le ((S.converges (a - η) (b + η)).mono (fun X h => ⟨above a X h.1, below b X h.2⟩)
    fun X p h => closed X p fun ε e => (h ε e).imp fun _ => .imp_left (·.1.fst)) (fun _ h => h.1.fst) (by simp) (by simp) l

theorem exists_map (S : Stable M) (F : M ⥤ V) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful]
    [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesLimitsOfShape (Discrete ℕ) F] :
    ∃ T : Stable V, IsImage T.toCond S.σ fun E => F.obj E.obj := by
  obtain ⟨T, h⟩ := exists_isImage S.σ (S.P.ι ⋙ F)
  refine ⟨⟨T, fun a b => ((S.converges a b).map F (ν := T.mass) fun {X _} e => ?_).mono (fun Y k => ?_)
    fun Y ⟨X, p, e⟩ _ => (h.mem Y).2 ⟨⟨X, p⟩, e⟩⟩, h⟩
  · rw [← T.mass_iso e]
    by_cases p : S.P X
    · exact (h.mass ⟨X, p⟩).trans (S.mass_eq p).symm
    rw [S.mass_of_not p, T.mass_of_not fun k => have ⟨E, ⟨i⟩⟩ := (h.mem _).1 k; p (S.P.prop_of_iso (F.preimageIso i) E.2)]
  · obtain ⟨E, ⟨e⟩⟩ := (h.mem Y).1 k.1.fst
    exact ⟨E.obj, ⟨⟨E.2, h.above.1 (k.1.of_iso e.symm)⟩, E.2, h.below.1 (k.2.of_iso e.symm)⟩, ⟨e⟩⟩

variable (S : Stable V) {U : M ⥤ V} {F : V ⥤ M} [U.CommShift ℤ] [U.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) U]
  (j : F ⊣ U) (zero : ∀ X, IsZero (U.obj X) → IsZero X) (h : ∀ θ B, S.below θ B → Generated (S.below (θ + 1 / 10)) (U.obj (F.obj B)))
include j zero h

private theorem induce_of_sized [Sized V] (e : S.P = isFin V) (m : S.mass = fun X => (esize X).toReal) : ∃ T, Induced T S.toCond U.obj := by
  obtain ⟨⟨P, τ⟩, c⟩ := S
  subst e
  let := j.leftAdjointCommShift ℤ
  have := j.commShift_of_rightAdjoint ℤ
  have := j.isTriangulated_leftAdjoint
  have := j.isRightAdjoint
  let : Sized M := ⟨fun X => esize (U.obj X), fun t => esize_le_add (t.map U),
    fun X n => (esize_iso ((U.commShiftIso n).app X)).trans (esize_shift ..), esize_eq_zero.trans ⟨zero _, U.map_isZero⟩⟩
  have : KeepsFin U := ⟨id⟩
  have n (E : FinPart V) : τ.mass E = ‖E‖ := (Cond.mass_eq ⟨_, τ⟩ E.2).symm.trans (congrFun m E.obj)
  have k : HasFree τ U (1 / 10) := .of_adjunction j (by norm_num) (by norm_num) fun θ B b =>
    (h θ B.obj ⟨B.2, b⟩).trans fun _ b => b.snd.lower
  obtain ⟨σ, z, t, low, -⟩ := k.exists_stability (δ := 1 / 5) (C := 1)
    ⟨milnor_iff.2 fun a b => m ▸ c a b, ⟨1, zero_le_one, by simp [n]⟩, 1, by simp [n]⟩
    ⟨zero_le_one, fun _ => by rw [ENNReal.ofReal_one, one_mul]; rfl, fun _ => by rw [ENNReal.ofReal_one, one_mul]; rfl⟩
    (by norm_num) le_rfl (by norm_num)
  refine ⟨⟨isFin M, σ⟩, fun _ => .rfl, fun X => ?_, fun X => ?_, fun X => ?_, fun b => ⟨b.fst, t.below b.snd⟩,
    fun b => ⟨b.fst, t.above b.snd⟩, fun b => ⟨b.fst, low _ _ b.snd⟩⟩ <;> by_cases p : isFin M X
  · rw [Cond.Z_eq _ p, Cond.Z_eq _ (by exact p)]; exact (z ⟨X, p⟩).symm
  · rw [Cond.Z_of_not _ p, Cond.Z_of_not _ (by exact p)]
  · rw [Cond.mass_eq _ p, Cond.mass_eq _ (by exact p)]; exact Stability.mass_le_map t (by linarith [two_le_pi]) (fun E => (z E).symm) ⟨X, p⟩
  · simp [Cond.mass_of_not ⟨_, σ⟩ p]
  · rw [Cond.mass_eq ⟨_, σ⟩ p, Cond.mass_eq _ (by exact p)]; exact Stability.mass_map_le t (by norm_num) (fun E => (z E).symm) ⟨X, p⟩
  · rw [Cond.mass_of_not _ (by exact p)]; simp

theorem induce : ∃ T : Stable M, Induced T.toCond S.toCond U.obj := by
  classical
  let : Sized V :=
    { esize X := if S.P X then .ofReal (S.mass X) else ∞
      esize_le_add {A B C} t := by
        by_cases a : S.P A <;> by_cases c : S.P C <;> simp [a, c]
        grw [ite_eq_left (mem₂ _ t a c), S.mass_le₂ t a c, ENNReal.ofReal_add_le]
      esize_shift A n := by
        have e : S.P (A⟦n⟧) ↔ S.P A := S.P.prop_shift_iff_of_isStableUnderShift A n
        by_cases a : S.P A <;> simp only [e, a, ↓reduceIte]
        rw [S.mass_eq a, ← S.σ.mass_shift _ n]
        exact congrArg _ ((S.mass_iso ((S.P.ι.commShiftIso n).app ⟨A, a⟩).symm).trans (S.mass_eq _))
      esize_eq_zero {A} := by
        by_cases a : S.P A
        · simp only [a, ↓reduceIte, ENNReal.ofReal_eq_zero]
          exact ⟨fun l => S.isZero_iff.1 (S.σ.isZero_of_mass (S.mass_eq a ▸ l)), fun z => (S.mass_zero z).le⟩
        · simpa [a] using mt S.P.prop_of_isZero a }
  have e (X : V) : esize X = if S.P X then .ofReal (S.mass X) else ∞ := rfl
  obtain ⟨T, i⟩ := S.induce_of_sized j zero h (by ext X; by_cases p : S.P X <;> simp [isFin, e, p])
    (by ext X; by_cases p : S.P X <;> simp [e, p, S.mass_of_not])
  have := j.isRightAdjoint
  exact ⟨⟨T, fun a b => .of_le (C := 2) (C' := 1) (((S.converges _ _).comap U S.mass_iso).mono (fun _ k => ⟨i.above k.1, i.below k.2⟩)
    fun X p _ => (i.mem X).2 p) (fun _ h => h.1.fst) (by simp) (by simp) fun X _ => ⟨i.le_mass X, by simpa using i.mass_le X⟩⟩, i⟩

end Stable
end FormsAsCovers.Shear
