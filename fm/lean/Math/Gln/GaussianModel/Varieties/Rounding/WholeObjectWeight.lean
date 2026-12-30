import Gln.GaussianModel.Varieties.Rounding.WholeObjectCut
import Gln.GaussianModel.Varieties.Rounding.HeartRanks

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing Finset FormsAsCovers.Hall.Angles GaussianVarieties.Round.Graded

section
open Real Stability MeasureTheory
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] (σ : Stability D)

theorem exists_no_atom (X : D) {a b : ℝ} (l : a < b) : ∃ θ ∈ Set.Ioo a b, σ.meas X {θ} = 0 :=
  Measure.exists_mem_of_measure_ne_zero_of_ae (by simpa) (ae_restrict_of_ae (σ.ae_no_atom X))

theorem rank_concave {X Y : D} (f : X ⟶ Y) {α δ : ℝ} (l : |δ| ≤ 1) (h : ∀ β ∈ [α - δ, α, α + δ], σ.Between (β - π / 2) (β + π / 2) X ∧ σ.Between (β - π / 2) (β + π / 2) Y) :
    σ.rk (α - δ) Y + σ.rk (α + δ) Y = 2 * Real.cos δ * σ.rk α Y ∧ (σ.rankFn (α - δ)).r f + (σ.rankFn (α + δ)).r f ≤ 2 * Real.cos δ * (σ.rankFn α).r f := by
  have sum : σ.rk (α - δ) Y + σ.rk (α + δ) Y = 2 * Real.cos δ * σ.rk α Y := by
    rw [σ.rk_eq_proj (h _ (by simp)).2, σ.rk_eq_proj (h _ (by simp)).2, σ.rk_eq_proj (h _ (by simp)).2]
    simp only [Stability.proj, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring
  obtain ⟨C, g, t⟩ := IsTri.cone f
  have e (β) (m : β ∈ [α - δ, α, α + δ]) : (σ.rankFn β).r f = σ.rk β Y - σ.rk β C :=
    eq_sub_of_add_eq (by simpa [rank_of_below' t (h β m).1.2] using (σ.rankFn β).exact t)
  have key : 2 * Real.cos δ * σ.rk α C ≤ σ.rk (α - δ) C + σ.rk (α + δ) C := by
    have int {f : ℝ → ℝ} (h : Continuous f := by fun_prop) := σ.integrable h C
    rw [rk, rk, rk, ← integral_const_mul, ← integral_add (int) (int)]
    refine integral_mono (int) (int) fun t => (le_total |t - α| (π / 2)).elim (fun m => ?_) fun m => by simp [arch_of_ge m, add_nonneg]
    have le (x) (h : |x| ≤ π) : Real.cos x ≤ arch x := Real.cos_abs x ▸ cos_le_cos_of_nonneg_of_le_pi (by positivity) h (min_le_left ..)
    have := two_le_pi
    dsimp only; grw [arch_of_le m, ← le _ (by grind), ← le _ (by grind), ← sub_add, ← sub_sub, Real.cos_add, Real.cos_sub _ δ]; linarith
  exact ⟨sum, by rw [e _ (by simp), e _ (by simp), e _ (by simp)]; linarith⟩

end

variable {r w : ℕ} {R : Type} [Ring R] [BigLength R] {B : Graded r} {ι : Type} {tw : ι → ℚ} {π : CatCenter B.Space} {X Y Z : B.Space → (toric r).Mod R}
  {C : Type*} [Category C] [Abelian C] [SemiLength C]

abbrev widen : B.Window w ⥤ B.Free (wide (w + r + 2)) := { obj P := ⟨P.V, P.a.1, by rw [Nat.abs_cast]; exact mod_cast P.a.2⟩, map f := f }
instance : (widen : B.Window w ⥤ _).Additive where

namespace Whole

abbrev functor (E : Whole tw π X) : B.Free tw ⥤ (toric r).Mod R where
  obj P := (T (tw P.a)).obj (X P.V)
  map := E.map
  map_id P := (E.map_x (𝟙 P) 0 (by simp) (B.x_zero _).symm).trans ((line _).act_one _)
  map_comp := E.map_comp

instance (E : Whole tw π X) : E.functor.Additive := ⟨E.map.map_add ..⟩

theorem map_koszul (E : Whole (wide (w + r + 2)) π X) (V a S U) : E.map (widen.map ((koszul _ V (term a)).entry S U)) = (line (X V)).act (term a S).1 (term a U).1 (coef U S) := by
  rw [coef, Koszul.coef, map_sum, map_sum]
  refine sum_congr rfl fun j m => ?_
  split_ifs with k; swap; · rw [map_zero, map_zero]
  have d : ((term a U).1 - (term a S).1 : ℚ) = 1 := by simp [← k, ← card_erase_add_one m]
  rw [map_zsmul, map_zsmul]
  refine congrArg _ (E.map_x (a := (widen.obj ⟨V, term a S⟩).a) (b := (widen.obj ⟨V, term a U⟩).a) _ (Pi.single j 1) ?_ (congrArg Subtype.val (dite_eq_left d)))
  rw [degree_single]; exact (eq_add_of_sub_eq d).symm

theorem defect_le (E : Whole (wide (w + r + 2)) π X) {H : (toric r).Mod R ⥤ C} [H.Additive] (h : Exact H) {e : ℝ} (e0 : 0 ≤ e)
    (small : ∀ (a : Fin (w + r + 2)) (j : ℤ), j ≠ 0 → |j| ≤ r + 3 → len (H.obj (((T a.1).obj (X B.unit))⟦j⟧)) ≤ e) :
    B.defect w (ranks ((widen ⋙ E.functor) ⋙ H)) ≤ (w + 1) * (2 ^ (r + 2) * (r + 3) ^ 2 * e) := by
  rw [defect, _root_.sum_apply]
  refine (sum_le_card_nsmul _ _ (2 ^ (r + 2) * (r + 3) ^ 2 * e) fun a _ => ?_).trans (by simp)
  have := koszul_le h (X B.unit) (a := fun U => (term a U).1) a (by simp) e0 (fun _ => small _) _ (E.map_koszul B.unit a)
  rw [Mat.homology_ranks] at this ⊢; exact this

end Whole

abbrev Commutes.hom {E : Whole (wide (w + r + 2)) π X} {F : Whole _ π Y} {u} (h : Commutes E F u) : widen ⋙ E.functor ⟶ widen ⋙ F.functor :=
  ⟨fun P => (T _).map (u P.V), fun _ _ f => h (widen.map f)⟩

variable [NeZero r] {s : Scale r}

abbrev U : (toric r).Mod R ⥤ (lines r).Mod R := FinPart.map ((toric r).U R)

abbrev Whole.module (E : Whole (wide (w + r + 2)) π X) (s : Scale r) (α : ℝ) := (widen ⋙ E.functor) ⋙ U ⋙ Ψ (R := R) s α

def Whole.ranks (E : Whole (wide (w + r + 2)) π X) (s : Scale r) (α : ℝ) : Ranks (B.Window w) := Round.ranks (E.module s α)

theorem exists_size (s : Scale r) (w : ℕ) : ∃ C ≥ 0, ∀ {R : Type} [Ring R] [BigLength R] (σ : Angles (w + r + 2) R s) {B : Graded r} {π} {X : B.Space → _}
    (E : Whole (wide (w + r + 2)) π X) α, B.size w (E.ranks s α) ≤ C * σ.mass (X B.unit) := by
  choose C p h using exists_mass_twist (n := w + r + 2) s
  refine ⟨∑ a : Fin (w + r + 2), 2 * C a.1, sum_nonneg (by simp [p]), fun {R} _ _ σ B π X E α => ?_⟩
  rw [Whole.ranks, size_ranks, len_def, sum_mul]
  exact sum_le_sum fun a _ => (len_cohomology ..).trans_le (((s.lines R).rk_le_mass ..).trans ((σ.standard.mass_U_le ((T a.1).obj _)).trans (by grw [h, mul_assoc])))

namespace Angles
variable (σ : Angles (w + r + 2) R s)

def Inside (α : ℝ) (X : B.Space → (toric r).Mod R) : Prop := ∃ γ > α - 1.3, ∀ V, σ.Between γ (α + 1.3) (X V)

variable {σ} {α β γ A : ℝ} {φ : Weight (B.Window w)} {E : Whole (wide (w + r + 2)) π X} {F : Whole (wide (w + r + 2)) π Y} {G : Whole (wide (w + r + 2)) π Z}
  {i : ∀ V, X V ⟶ Y V} {p : ∀ V, Y V ⟶ Z V}

theorem inside (h : ∀ V, σ.Between γ β (X V)) (l : α - 1.3 < γ := by linarith) (l' : β ≤ α + 1.3 := by linarith) : σ.Inside α X := ⟨γ, l, fun V => (h V).mono⟩

namespace Inside
variable (h : σ.Inside α X)
include h

theorem between (P : B.Window w) : (s.lines R).Between (α - Real.pi / 2) (α + Real.pi / 2) (U.obj ((T P.a.1).obj (X P.V))) := by
  obtain ⟨γ, l, h⟩ := h
  have := s.le; have := Real.pi_gt_three
  exact ⟨(σ.standard.turns_U.above ((σ.turns (widen.obj P).a).above (h _).1)).mono, (σ.standard.turns_U.below ((σ.turns (widen.obj P).a).below (h _).2)).mono⟩

theorem defect (E : Whole (wide (w + r + 2)) π X) : B.defect w (E.ranks s α) = 0 := by
  refine ((E.defect_le (H := U ⋙ Ψ s α) (fun _ _ _ _ _ t => exact_Ψ s α (t.map U)) le_rfl fun a j n _ => le_of_eq ?_).trans (by simp)).antisymm (defect_nonneg _)
  have k := h.between ⟨B.unit, a⟩
  refine (len_cohomology ..).trans (((s.lines R).rk_iso ((U.commShiftIso j).app _)).trans (((s.lines R).rk_shift ..).trans ?_))
  obtain l | l : (j : ℝ) ≤ -1 ∨ 1 ≤ (j : ℝ) := mod_cast (by omega : j ≤ -1 ∨ 1 ≤ j)
  exacts [Stability.rk_of_above _ k.1 (by nlinarith [Real.pi_pos]), Stability.rk_of_below _ k.2 (by nlinarith [Real.pi_pos])]

variable [Algebra ℚ R]

theorem regular (E : Whole (wide (w + r + 2)) π X) : E.ranks s α ∈ regulars w π :=
  ⟨mem_realised _, fun P f e => by rw [Whole.ranks, ranks_of, Functor.comp_map, show (widen ⋙ E.functor).map f = 0 from E.kills _ _ e, Functor.map_zero, RamanujanBound.rank_zero], h.defect E⟩

theorem add (k : σ.Inside α Z) (a : Commutes E F i) (b : Commutes F G p) (t : ∀ V, IsTri (i V) (p V)) (adds : Adds φ) :
    φ (F.ranks s α) = φ (E.ranks s α) + φ (G.ranks s α) := by
  have mid : σ.Inside α Y := let ⟨_, l, h⟩ := h; let ⟨_, l', k⟩ := k
    ⟨_, lt_min l l', fun V => (t V).isExt.between ((h V).mono (min_le_left ..)) ((k V).mono (min_le_right ..))⟩
  replace t (P : B.Window w) := ((t P.V).map (T P.a.1)).map U
  refine adds.add (X := E.module s α) (Y := F.module s α) (Z := G.module s α) (f := Functor.whiskerRight a.hom _)
    (g := Functor.whiskerRight b.hom _)
    (NatTrans.ext (funext fun P => ((ShortComplex.mk _ _ (t P).zero).map (Ψ s α)).zero)) (fun P => ((exact_Ψ s α).gap_le (t P)).trans ?_) (h.defect E) (mid.defect F) (k.defect G)
  rw [len_cohomology, len_cohomology, Stability.rk_shift, Stability.rk_shift, Stability.rk_of_above _ (k.between P).1, Stability.rk_of_below _ (h.between P).2, add_zero]

theorem add_ranks_eq_two_mul_cos_mul {δ : ℝ} (l : |δ| ≤ 1) (a : σ.Inside (α - δ) X) (b : σ.Inside (α + δ) X) (E : Whole (wide (w + r + 2)) π X) (adds : Adds φ) :
    φ (E.ranks s (α - δ)) + φ (E.ranks s (α + δ)) = 2 * Real.cos δ * φ (E.ranks s α) := by
  have c : 0 ≤ 2 * Real.cos δ := mul_nonneg zero_le_two (Real.cos_pos_of_le_one l).le
  have all : ∀ β ∈ [α - δ, α, α + δ], σ.Inside β X := by simp [h, a, b]
  rw [← map_add, ← smul_eq_mul, ← map_smul]
  refine adds.eq (by simpa using combine_realised (a.regular E).1 (b.regular E).1 zero_le_one zero_le_one)
    (by simpa using combine_realised (h.regular E).1 (h.regular E).1 c le_rfl) (by simp [a.defect, b.defect]) (by simp [h.defect]) (fun P => ?_) fun m => ?_
  · simp only [Pi.add_apply, Pi.smul_apply, Whole.ranks, ranks_of, CategoryTheory.Functor.map_id, rank_id, Functor.comp_obj, len_cohomology]
    exact (rank_concave _ (𝟙 _) l fun β k => ⟨(all β k).between P, (all β k).between P⟩).1
  · have e (β) : E.ranks s β m = ((s.lines R).rankFn β).r (m.map ((widen ⋙ E.functor) ⋙ U)).hom := (Mat.rank_map (m.map ((widen ⋙ E.functor) ⋙ U)) (Ψ s β)).symm
    simp only [Pi.add_apply, Pi.smul_apply, e]
    exact (rank_concave _ _ l fun β k => ⟨.biproduct fun _ => (all β k).between _, .biproduct fun _ => (all β k).between _⟩).2

theorem bound (adds : Adds φ) (mem : ∀ V, π.app V ∈ B.deg V V 0) (le : ∀ ρ ∈ regulars w π, |φ ρ| ≤ A * B.size w ρ) {k : ℕ} (E : Whole (wide (w + r + 2)) (π ^ k) X) :
    |φ (E.ranks s α)| ≤ A * B.size w (E.ranks s α) := by
  induction k generalizing X with
  | zero => exact le _ (h.regular (π := π) { E with kills P f _ := by rw [← Category.id_comp f, E.map_comp, E.kills P (𝟙 P) rfl, zero_comp] })
  | succ k ih =>
    obtain ⟨γ, l, h⟩ := h
    let z (P : B.Free (wide (w + r + 2))) : P ⟶ P := ⟨π.app _, cast_mem (mem _)⟩
    choose u hu using fun V => E.scalar V _ (mem V)
    choose G j t using fun V => IsTri.cone (u V)
    obtain ⟨β, ⟨l, l'⟩, atom⟩ := exists_no_atom σ.toStability (G B.unit) (lt_min l (c := α) (by linarith))
    rw [lt_min_iff] at l'
    choose I i t' using fun V => IsTri.cocone (j V ≫ σ.hiπ β _)
    choose e q o fac _ using fun V => (t V).octahedral_cocone (σ.isTri β _) (t' V)
    have bI (V) : σ.Between β (α + 1.3) (I V) := ⟨(t' V).isExt.above₁ (h V).1.mono (σ.above_hi ..), (o V).isExt.below₂ (h V).2 (σ.below_lo ..).mono⟩
    have bQ (V) := ((t V).isExt.below₃ (h V).2 (h V).2).between_hi β
    obtain ⟨Q, b⟩ := σ.cut (E := E) j (fun {P Q} f => ((t _).map (T _)).map_cone ((t _).map (T _)) (E.map f) _ (by
      rw [← hu _ P.a (z P) rfl, ← hu _ Q.a (z Q) rfl, ← E.map_comp, ← E.map_comp]; exact congrArg _ (Graded.hom_ext (π.naturality f.1).symm))) atom t' (bI ·|>.2) (by linarith)
    obtain ⟨S, a⟩ := σ.fibre b t' (bI ·|>.2) (bQ ·|>.1) (by linarith)
    have x := ih (inside bI) { S with kills P f c := ?_ }
    have y := le _ ((inside (α := α) bQ).regular (π := π) { Q with kills P f c := ?_ })
    · rw [(inside bI).add (inside bQ) a b t' adds, (inside bI).add (inside bQ) a b t' (φ := B.size w) fun _ _ _ _ _ _ _ _ e _ => by simp [len_def, e], mul_add]
      exact (abs_add_le ..).trans (add_le_add x y)
    · refine σ.cancel_right (t' _) (bI _).2 (bQ _).1 (by linarith) ?_
      rw [← b, hu _ P.a f c, ← Functor.map_comp, (t _).zero_assoc, zero_comp, Functor.map_zero, comp_zero]
    · refine σ.cancel_left (t' _) (bI _).2 (bQ _).1 (by linarith) ?_
      obtain ⟨v, d⟩ := ((o _).map (T _)).desc ((T _).map (i _) ≫ E.map f) (by
        rw [← Functor.map_comp_assoc, fac, ← hu _ P.a (z P) rfl, ← E.map_comp]; exact E.kills _ _ (_ ≫= c))
      rw [a, ← d, (Perp.map_iff (T _)).2 ((σ.below_lo β _).perp (h _).1) v, comp_zero, zero_comp]

end Inside
end Angles
end GaussianVarieties.Round
