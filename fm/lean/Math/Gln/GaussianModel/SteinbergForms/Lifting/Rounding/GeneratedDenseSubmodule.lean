import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LevelSubmodule
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.RightExactFunctor
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LargeCategory

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Real poly Degrees Finset

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {r w : ℕ} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {K M : ℝ} {S : Sector D r} {L : S.Line C M} {J : Type}
  {A : Levels J r} {G : A.Mod C} {c : ℕ → ℂ}

namespace Sector.Line

theorem exists_present {P : (poly r).Mod C} (g : Spans (net P 0)) {Z : S.Middle} (φ : L.here.obj (P.obj 0) ⟶ Z) {ψ} (n : L.Next (net P 0) φ.hom ψ) :
    Epi (biprod.inl ≫ cokernel.π (L.presentation.app P)) ∧ ∃ q, (biprod.inl ≫ cokernel.π (L.presentation.app P)) ≫ q = φ := by
  have key {X Y Y' : S.Middle} (f : X ⟶ Y) (g : X ⟶ Y') (_ : Epi g) {φ : Y ⟶ Z} (ψ) (e : f ≫ φ = g ≫ ψ) :
      Epi (biprod.inl ≫ cokernel.π (biprod.lift f g)) ∧ ∃ q, (biprod.inl ≫ cokernel.π (biprod.lift f g)) ≫ q = φ := by
    refine ⟨Preadditive.epi_of_cancel_zero _ fun u h => ?_, cokernel.desc _ (biprod.desc φ (-ψ)) (by simp [e]), by simp⟩
    rw [Category.assoc] at h; apply coequalizer.hom_ext; apply biprod.hom_ext'
    · simpa
    · have := (biprod.lift_eq =≫ _).symm.trans (cokernel.condition_assoc (biprod.lift f g) u)
      rw [← cancel_epi g]; simpa [h] using this
  exact key _ _ (have := spans_iff.1 g; L.before.map_epi _) (ObjectProperty.homMk (S.τ.preimage ((S.τ.objObjPreimageIso _).hom ≫ ψ)))
    (ObjectProperty.hom_ext _ (S.τ.map_injective (by simp [step, next_iff.1 n])))

theorem Round.exists_present {l} (R : L.Round l G) (g : Levels.Generated G) :
    ∃ q : (A.rays G).map (shift l ⋙ L.present) ⟶ R.E.inHeart (θ := -(π / 2)) R.within.mono, ∀ γ, Epi (q.app γ) := by
  let E := R.E.inHeart (θ := -(π / 2)) R.within.mono
  let p γ : L.here.obj (G.obj (γ, l)) ⟶ E.obj γ := ObjectProperty.homMk (R.p γ)
  have eq γ : poly.net ((shift l).obj (A.ray G γ)) 0 = Levels.net G γ l := funext fun i => congrArg _ (A.eval_X i)
  choose ψ n _ using R.isMap
  choose epi q e using fun γ => L.exists_present (P := (shift l).obj (A.ray G γ)) (by rw [eq]; exact g γ l) (p γ) (ψ := ψ γ) (by rw [eq]; exact n γ)
  have nat {P Q : (poly r).Mod C} (u : P ⟶ Q) {Z} (f : _ ⟶ Z) : (biprod.inl ≫ cokernel.π (L.presentation.app P)) ≫ L.present.map u ≫ f =
      L.here.map (u.app 0) ≫ (biprod.inl ≫ cokernel.π (L.presentation.app Q)) ≫ f := by
    simp only [Category.assoc, cokernel.π_desc_assoc, biprod.inl_map_assoc]; rfl
  refine ⟨⟨q, fun {α β s} m => (epi α).1 _ _ (((nat _ _).trans (_ ≫= e β)).trans (.trans ?_ ((Category.assoc ..).symm.trans (e α =≫ _)).symm))⟩, fun γ =>
    have : Epi (p γ) := ⟨fun {Z} _ _ h => ObjectProperty.hom_ext _ (R.ext Z.2.1 congr(($h).hom))⟩; epi_of_epi_fac (h := p γ) (e γ)⟩
  refine ObjectProperty.hom_ext _ (.trans ?_ (R.isMap.act R.within m).symm)
  simp only [show s ∈ A.sec α β 0 from m]; rfl

theorem Tight.len_present [NeZero r] [Linear ℚ C] (h : L.Tight w K c) (l : 2 * r + 2 < w) (P : (poly r).Mod C) :
    |len (L.present.obj ((shift r).obj ((shift (r + 1)).obj P))) - (charge w c P).re| ≤ (2 * K + M * M) * defect w P := by
  obtain ⟨_, _, n⟩ := h.near P
  have key {X Y : C} (m : Fin r → (X ⟶ Y)) i : m i ≫ cokernel.π (biproduct.desc m) = 0 := by
    simpa [-cokernel.condition] using biproduct.ι _ i ≫= cokernel.condition (biproduct.desc m)
  have := rank_le_net (w := w) (cokernel.π (biproduct.desc (net P (r + 1 + r)))) (by omega) (by omega)
  simp only [key, rank_zero, sum_const_zero, zero_add, rank_of_epi] at this
  exact n.len_present.trans (((add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left this (mul_self_nonneg M))).trans_eq (by ring))

end Sector.Line

omit [SemiLength C] in
theorem poly.Dense.isIso {G P : (poly r).Mod C} {i : G ⟶ _} (d : poly.Dense (P := P) i) (span : ∀ a < w, r ≤ a → Spans (net P a)) {a} (l : r + a < w) :
    IsIso (i.app a) := by
  refine @isIso_of_mono_of_epi _ _ _ _ _ _ (d.mono a) ?_
  induction a with
  | zero => exact Preadditive.epi_of_cancel_zero _ fun f z => span r l le_rfl f fun k => (d.first k).elim fun u e =>
              (e.symm =≫ f).trans ((Category.assoc ..).trans ((u ≫= z).trans comp_zero))
  | succ a ih => exact Preadditive.epi_of_cancel_zero _ fun f z => span (r + 1 + a) (by omega) (by omega) f fun k => (ih (by omega)).1 _ _ <|
                   (i.comm_assoc (mem_X a k) f).symm.trans ((_ ≫= z).trans (comp_zero.trans comp_zero.symm))

variable [NeZero r] {B : LenCat ℚ} (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F 1] (N : A.Mod B)
  (i : A.rays G ⟶ (A.rays N).map (Mod.mapFunctor _ F ⋙ shift (r + 1))) (d : ∀ γ, poly.Dense (P := (A.ray N γ).map F) (i.app γ))

omit [SemiLength C] [NeZero r] [PreservesFiniteLimits F] [Scales F 1] in
theorem spans_map {γ a} (_ : Epi (biproduct.desc fun i => N.act (γ, a) (γ, a + 1) (A.x i))) : Spans (poly.net ((A.ray N γ).map F) a) := fun _ f z =>
  zero_of_epi_comp (F.map (biproduct.desc fun i => N.act (γ, a) (γ, a + 1) (A.x i))) <| by
    simp only [poly.net, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, A.eval_X] at z
    simp [biproduct.desc_eq, Preadditive.sum_comp, z]

include d

theorem rounding_of_dense {H : Type*} [Category* H] [Abelian H] [Linear ℚ H] [SemiLength H] (T : (poly r).Mod C ⥤ H) [T.Additive] {E : ℝ}
    (l : 2 * r + 2 < w) (pos : 0 ≤ K) (_ : 0 ≤ M) (_ : 0 ≤ E)
    (exact : ∀ {P Q N} {u : P ⟶ Q} {v : Q ⟶ N}, (∀ a, IsCoker (Mod.Hom.app u a) (Mod.Hom.app v a)) → IsCoker (T.map u) (T.map v))
    (le : ∀ P, len (T.obj P) ≤ M * len (P.obj r) + M * M * len (P.obj (r + 1)))
    (near : ∀ P, |len (T.obj ((shift (r + 1)).obj P)) - (charge w c P).re| ≤ (2 * K + M * M) * defect w P)
    (dense : ∀ {G P} {i : G ⟶ _}, poly.Dense (P := P) i → isoError (T.map i) ≤ E * defect w P ∧ ((∀ a < w, r ≤ a → Spans (net P a)) → IsIso (T.map i)))
    {Q : A.base.Mod H} (q : (A.rays G).map T ⟶ Q) (epi : ∀ γ, Epi (q.app γ))
    (close : ∀ γ, |len (Q.obj γ) - (charge w c ((A.ray N γ).map F)).re| ≤ K * defect w ((A.ray N γ).map F))
    (regular : ∀ {γ n} {y : Fin n → A.B}, A.IsNet γ y → Q.homology γ y = 0) : Nonempty (A.Rounding w (1 + M + M * M + 3 * K + 2 * E) (c · |>.re) N) := by
  replace near (P : (poly r).Mod B) := near (P.map F)
  have same (P : (poly r).Mod B) : defect w (P.map F) = defect w P := by simp [defect, Mod.homology_map _ F (c := 1)]
  have ch (P : (poly r).Mod B) : (charge w c (P.map F)).re = ∑ j ∈ range w, (c j).re * len (P.obj j) := by simp [charge, Scales.len_obj (F := F) (c := 1)]
  simp only [same, ch] at near close
  refine nonempty_rounding ((Mod.mapFunctor _ F ⋙ shift (r + 1)) ⋙ T) ((Mod.mapFunctor _ T).map i) q
    (fun u v e => isCoker_iff.1 (exact fun a => (isCoker_iff.2 (e _)).map F)) (fun P => (le _).trans ?_)
    (fun P => (near P).trans (mul_le_mul_of_nonneg_right (by linarith) (defect_nonneg ..))) epi (fun γ => ?_)
    (fun {γ} e => (dense (d γ)).2 fun a p q => spans_map F N (e a p (by omega))) (fun {α β s} m z => ?_) regular
  · have k {j} (l : j < w) : len (F.obj (P.obj j)) ≤ ∑ j ∈ range w, len (P.obj j) := by
      simpa [Scales.len_obj (F := F) (c := 1)] using single_le_sum (fun j _ => len_nonneg (P.obj j)) (mem_range.2 l)
    dsimp; grw [k (by omega), k (by omega), ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => len_nonneg _)
  · have key {X Y Z : H} (p : X ⟶ Y) (q : X ⟶ Z) (_ : Epi q) {x u v t} (a : isoError p ≤ u) (b : |len Z - x| ≤ v) (c : |len Y - x| ≤ t) :
        isoError p + isoError q ≤ 2 * u + v + t := by
      linarith [isoError_eq q, rank_of_epi q, (abs_le.1 b).1, (abs_le.1 c).2, (abs_le.1 (abs_len_sub_le p)).2]
    exact (key _ _ (epi γ) (dense (d γ)).1 (close γ) (near (A.ray N γ))).trans (by rw [same]; nlinarith [defect_nonneg w (A.ray N γ)])
  · refine (T.congr_map (Mod.hom_ext fun a => ((d β).mono a).1 _ _ (congr($(i.comm m).app a).trans ?_))).trans (Functor.map_zero ..)
    simp [m, z]

namespace Sector.Line

theorem Tight.rounding [Linear ℚ C] [Linear ℚ D] (h : L.Tight w K c) (l : 2 * r + 2 < w) (pos : 0 ≤ K) (g : Levels.Generated G) :
    Nonempty (A.Rounding w (1 + M + M * M + 3 * K + 2 * (((r + 3) * (M * M) + 3 * M) * (r + 1) ^ w)) (c · |>.re) N) := by
  obtain ⟨R⟩ := L.nonempty_round r g
  obtain ⟨q, epi⟩ := R.exists_present g
  have := L.pos
  exact rounding_of_dense F N i d (shift r ⋙ L.present) l pos L.pos (by positivity) (fun e => L.isCoker_present fun _ => e _) (fun _ => L.len_present _)
    (h.len_present l) (fun {_ _ i} d => ⟨(L.isoError_present ((shift r).map i) fun a _ => d.isoError_le (w := w) (a := r + a) (by omega)).trans_eq
      (mul_assoc ..).symm, fun s => L.isIso_present ((shift r).map i) (d.isIso (a := r) s (by omega)) (d.isIso (a := r + 1) s (by omega))⟩) q epi
    (fun γ => by rw [len_middle]; exact (Complex.abs_re_le_norm _).trans (h.round R g (d γ)).1) (R.E.regular _)

end Sector.Line
end SteinbergForms.Lifting
