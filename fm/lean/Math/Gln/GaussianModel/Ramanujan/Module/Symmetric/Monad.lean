import Gln.GaussianModel.Ramanujan.Module.Symmetric.GraphPieces
import Gln.GaussianModel.Ramanujan.Module.Symmetric.StrictMonad

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory Axes Lines

variable {r : ℕ} {J : Ideal (Pairs r)}

def Near {R : Type} [Ring R] [BigLength R] (M : ℕ) (B : (lines r).Large R) : (lines r).Large R → Prop :=
  Built fun X => ∃ (s : Equiv.Perm (Fin r)) (a : Fin r → ℤ), (∀ i, |a i| ≤ M) ∧ X = ((lines r).twist R a).obj (((perm s).push R).obj B)

theorem isExt_of_terms {R : Type} [Ring R] [BigLength R] (S : ShortComplex (LinesMod r R ⥤ LinesMod r R)) [S.X₁.Additive] [S.X₂.Additive]
    [S.X₃.Additive] (K : GradedComplex (linesDeg r) R) (h : ∀ n, (S.map ((evaluation _ _).obj (K.X n))).ShortExact) :
    IsExt (((lines r).Q R).obj ((S.X₁.mapHomologicalComplex _).obj K)) (((lines r).Q R).obj ((S.X₂.mapHomologicalComplex _).obj K))
      (((lines r).Q R).obj ((S.X₃.mapHomologicalComplex _).obj K)) :=
  ((lines r).isTri_Q (S := .mk ((S.f.mapHomologicalComplex _).app K) ((S.g.mapHomologicalComplex _).app K)
    (HomologicalComplex.hom_ext _ _ fun n => NatTrans.congr_app S.zero (K.X n))) (HomologicalComplex.shortExact_of_degreewise_shortExact _ h)).isExt

def isoOfTerms {R : Type} [Ring R] {T T' : LinesMod r R ⥤ LinesMod r R} [T.Additive] [T'.Additive] (τ : T ⟶ T') (K : GradedComplex (linesDeg r) R)
    (h : ∀ n, IsIso (τ.app (K.X n))) : (T.mapHomologicalComplex _).obj K ≅ (T'.mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n => asIso (τ.app (K.X n))) fun i j _ => (τ.naturality (K.d i j)).symm

theorem Peel.near (h : Peel J) (a b) : ∀ᶠ M in Filter.atTop, ∀ (R : Type) [Ring R] [BigLength R] (K : GradedComplex (linesDeg r) R) (B),
    (B ≅ ((lines r).Q R).obj K) → (∀ n, Charted r (tot (K.X n))) → Near M B (((lines r).Q R).obj (((sub R J a b).mapHomologicalComplex _).obj K)) := by
  induction h generalizing a b with
  | top =>
    refine .of_forall fun M R _ _ K _ _ _ => .zero (isZero_Q fun n => ObjectProperty.prop_of_isZero _ ((GrMod.isZero_iff (E := subObj (K.X n) ⊤ a b)).2 fun c => ?_))
    exact (Limits.IsZero.iff_id_eq_zero _).2 (piece_ext _ fun Φ p => Φ.2.1 p trivial)
  | graph w =>
    filter_upwards [Filter.eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop |(a + b ∘ w) i|] with M l R _ _ K B e h
    exact .retract (((perm w).push R ⋙ (lines r).twist R _).mapIso e ≪≫ ((lines r).twist R _).mapIso (((perm w).localisationCompPushIso R).app K) ≪≫
      ((lines r).twistQ R _).app _ ≪≫ ((lines r).Q R).mapIso (isoOfTerms (graphMap R a b w) K fun n => isIso_graphMap _ w (h n))).symm.retract
      (.of ⟨w, _, l, rfl⟩)
  | @step _ _ _ _ c d k s _ _ p q =>
    filter_upwards [p a b, q (c + a) (d + b)] with M p q R _ _ K B e h
    exact .ext (isExt_of_terms (s.complex R k a b) K fun n => s.shortExact _ k a b (h n)) (p R K B e h) (q R K B e h)

theorem exists_near (r : ℕ) [NeZero r] : ∃ M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] [Derives (space r) (lines r) ((sumMap r).coind R)] (B),
    Near M B ((derive (space r) (lines r) ((sumMap r).coind R)).obj (((sumMap r).push R).obj B)) := by
  refine ((good_matched (r := r) ∅ 1).1.near 0 0).exists.imp fun M h R _ _ _ B => ?_
  obtain ⟨K, rfl⟩ := B.exists_Q
  have e := asIso (((lines r).Q R).map (((lines r).toCech R).app K))
  exact .retract (((sumMap r).push R ⋙ derive _ _ _).mapIso e ≪≫ (derive _ _ _).mapIso (((sumMap r).localisationCompPushIso R).app _) ≪≫
    (deriveQ (space r) (lines r) ((sumMap r).coind R)).app _ ≪≫
    ((lines r).Q R).mapIso (isoOfTerms (wholeMap r R) (((lines r).cech R).obj K) fun _ => inferInstance).symm).retract (h R _ _ e (charted_cech K))

end RamanujanBound.Symmetric
