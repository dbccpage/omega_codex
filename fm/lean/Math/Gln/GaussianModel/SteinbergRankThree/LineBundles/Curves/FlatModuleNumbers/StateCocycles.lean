import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.QuotientCocycle
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.DirectImage
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open CategoryTheory NefGradedModule Finset
universe u
variable {M M' : Weights} {R : Type u} [Ring R] [Length R] {e : ℕ} {T : NefGradedModule M R} {δ : M.Vert} {a b : M.nef} {C C' : Coefficients}

def Size.of (ρ : State M R e) : Size M R where
  toRank := ρ.toRank
  half {P d} p z x := by
    refine le_trans (congrArg ρ.rk ?_).le (ρ.le_rk_add (K := fun _ => P) (d := fun _ => d) ⟨M.one_mem, fun _ => p, fun _ => z, fun _ a => ?_⟩)
    · ext; simp
    · exact (x a).left (Submodule.map_le_iff_le_comap.2 fun _ => by simp)
  add p q n i x s := (ρ.shortExact p q n i x s).2.2

def comapFunctor (f : M'.Hom M) : NefGradedModule M R ⥤ NefGradedModule M' R := { obj P := P.comap f, map u := u.comap f }

instance (f : M'.Hom M) : (comapFunctor (R := R) f).Additive where

def Size.comap (σ : Size M' R) (f : M'.Hom M) : Size M R where
  toRank := σ.toRank.comap (comapFunctor f) fun p => Good.comap p f
  half p z x := σ.half (p.comap f) (congrArg (Hom.comap · f) z) fun _ => x _
  add {_ _ _ u v} p q n i x s :=
    σ.add (u := u.comap f) (v := v.comap f) (p.comap f) (q.comap f) (n.comap f) (fun _ => i _) (fun _ => x _) fun _ => s _

theorem size_quot (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (w : b - a = M.wt δ) : ρ.size (T.quot a b) = (Size.of ρ).lengths T δ a :=
  ((stands_quot t p w).eq (.of ρ)).symm

theorem step_next (F : Factor M C) (ρ : State M R e) (t : T.Flat) : Step F ((Size.of ρ).lengths T) ((Size.of (F.next ρ)).lengths T) :=
  Size.step _ t _ fun p _ _ => F.pairs ρ p

theorem step_comap (f : M'.Hom M) (ρ : State M' R e) (t : T.Flat) {F' : Factor M' C} {F : Factor M C}
    (bump : ∀ U, MeasurableSet U → F.bump U = f.ψ (F'.bump U)) (h : ∀ p, pt F p = f.φ (pt F' p)) :
    Step F (((Size.of ρ).comap f).lengths T) (((Size.of (F'.next ρ)).comap f).lengths T) := Size.step _ t _ fun {P} p U j m c s => by
  have k (t) : central (fun a => ((Size.of ρ).comap f).size (P.shift a)) F.base (F.curve t) =
      central (fun a => ρ.size ((P.comap f).shift a)) F'.base (F'.curve t) := by simp only [central_eq _ j, shift_comap, h]; rfl
  simp only [Factor.Pairs, k]
  exact F'.pairs ρ (p.comap f) m c (.comap (bump U m ▸ s))

theorem eq_of_quot {f g : M.Λ → ℝ} (h : f ∈ poly M) (k : g ∈ poly M) (δ) (e : ∀ a b : M.nef, b - a = M.wt δ → f a = g a) : f = g :=
  poly_ext h k <| (large_nef.and (large_add (M.wt δ))).mono fun _ m => e ⟨_, m.1⟩ ⟨_, m.2⟩ (by simp)

theorem top_eq {n} {B : _ →+ MultilinearMap ℤ (fun _ : Fin n => M.Λ) ℝ} (h : T.IsTop B) (t : T.Flat) (p : 0 ≤ δ) (μ : Fin n → M.Λ)
    (m : ∀ i, μ i ∈ M.nef) (a) : ∑ I, (-1) ^ (n - #I) * (Size.of (.start M R)).lengths T δ (a + ∑ i ∈ I, μ i) = B δ μ := by
  lift μ to Fin n → M.nef using m
  have := eq_of_quot (g := fun _ => B δ (μ ·)) (sum_mem fun I (_ : I ∈ univ) => Submodule.smul_mem _ ((-1 : ℝ) ^ (n - #I))
    (poly_move (((Size.of (.start M R)).cocycle t).poly p) (∑ i ∈ I, μ i : M.nef))) (mem_poly.2 fun _ => ⟨1, by simp⟩) δ fun a b w => ?_
  · simpa using congrFun this a
  rw [h.eq p w, Finset.sum_apply]
  refine sum_congr rfl fun I _ => congrArg (_ * ·) (((stands_quot t p w).shift ..).trans ((State.start_rk _).trans ?_))
  rw [id_app, LinearMap.range_id]; exact congrArg (fun c => ((T.quot a b).length c).toReal) (add_zero _)

theorem append_mem (F : Factor M C) (t) {n} {μ : Fin n → M.Λ} (h : ∀ i, μ i ∈ M.nef) : ∀ i, Fin.append (F.curve t) μ i ∈ M.nef :=
  Fin.addCases (fun i => by simpa using cone_le F (F.curve_mem t i)) (by simpa)

theorem op_op {B : _ →+ MultilinearMap ℤ (fun _ : Fin (3 + 3) => M.Λ) ℝ} (h : T.IsTop B) (t : T.Flat) (F : Factor M C) (F' : Factor M C') (δ)
    (p : 0 ≤ δ) (v v' a) : op F' v' (op F v ((Size.of (.start M R)).lengths T δ)) a =
      ∑ t, ∑ t', v t * v' t' * B δ (Fin.append (F.curve t) (F'.curve t')) := by
  have k (s s') := top_eq h t p (fun i => (2 : ℤ) • Fin.append (F.curve s) (F'.curve s') i)
    (by simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, ofNat_zsmul]
        exact ⟨fun _ => nsmul_mem (cone_le F (F.curve_mem ..)) 2, fun _ => nsmul_mem (cone_le F' (F'.curve_mem ..)) 2⟩)
    (a + pt F (s, ∅) + pt F' (s', ∅))
  generalize Size.lengths _ T δ = g at k
  simp only [op_apply, mul_sum]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun s' _ => ?_
  specialize k s s'
  rw [MultilinearMap.map_smul_univ, prod_const, zsmul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp),
    ← (sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr).sum_comp, Fintype.sum_prod_type_right] at k
  simp only [← k, mul_sum]
  refine sum_congr rfl fun J _ => sum_congr rfl fun I _ => ?_
  rw [show (sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr) (I, J) = (I.disjSum J).map finSumFinEquiv.toEmbedding from rfl, card_map,
    card_disjSum, ← tsub_add_tsub_comm (card_finset_fin_le I) (card_finset_fin_le J), sum_map, sum_disjSum]
  simp only [Equiv.coe_toEmbedding, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right, pt, sg, ofNat_zsmul,
    sum_empty, ← smul_sum, smul_zero, add_zero, pow_add, card_univ, Fintype.card_fin]
  push_cast; abel_nf; ring

end SteinbergRankThree.Bundles.Curves.Numbers
