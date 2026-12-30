import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.MatchingRelation
import Gln.GaussianModel.SteinbergForms.Minors.Main

noncomputable section
namespace SteinbergForms.Definite.Count
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter MeasureTheory Minors SteinbergForms.Variety Minors.Modules

variable {r R : ℕ}

theorem Acts.det_eq_zero {c : Equiv.Perm (Fin r) → ℝ} (acts : Acts R c) {A : Matrix (Fin R) (Fin R) ℝ}
    (h : ∀ a b : Fin r → Fin R, ∑ π, c π * ∏ i, A (a i) (b (π i)) = 0) : A.det = 0 := by
  obtain ⟨a, b, z⟩ := acts
  contrapose z
  have : ∑ π, c π * ∏ i, (A⁻¹ * A) (a i) (b (π i)) = 0 := by
    simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm (c _)]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, h]
  simp only [A.nonsing_inv_mul (Ne.isUnit z), Matrix.one_apply, Fintype.prod_boole, funext_iff, Function.comp_apply] at this ⊢
  convert this

open Ground in
theorem Acts.flatRankLe {Ω N K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor N] [Complete N] [IsRich N] [Tensor K] [Complete K] [IsRich K] {G : DimGroup}
    {P : Type} [MulAction G P] {S : SteinbergForms.Variety Ω G P} [S.Smooth] {F : S.Ground} {e : G → ℝ} {c : Equiv.Perm (Fin (r + 1)) → ℝ} {j : PartialFieldEmb F.const K} {i : SitedFieldEmbedding K N}
    (acts : Acts (R + 1) c) (h : F.ObeysOver e (crossing c) (i.compPartialFieldEmb j)) (int : Integrable e) : Cyc.FlatRankLe j e R := by
  refine fun _ _ _ _ k flat y z v p q => acts.det_eq_zero fun a b => ?_
  have R := Classical.arbitrary (F.Over (k.compPartialFieldEmb j))
  have bundle : ∀ n, (Sum.elim (y ∘ a) (z ∘ b) n).IsBundle (k.compPartialFieldEmb j) v := Sum.rec (p <| a ·) (q <| b ·)
  choose U count lies using fun k => (R.sheaf (Sum.elim (y ∘ a) (z ∘ b) k)).exists_liesOn
  obtain ⟨s, apart, -⟩ := exists_copies (Fin (r + 1) ⊕ Fin (r + 1)) Set.countable_empty (Set.countable_iUnion count) Set.countable_empty (by simp)
  refine .trans (Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun k _ => ?_))
    (sum_prod_eq_zero apart.pairwise (fun k => ((lies k).mono (Set.subset_iUnion U k)).move (s k)) (fun k => ((bundle k).sheaf R).move _) r.succ_pos
      Function.injective_id fun _ _ t b => h.flat int flat b fun n => ⟨_, F.move_mem (Cyc.mem _) _, (R.hom.frame_move (Cyc.mem _) _).trans (t.frame n).symm⟩)
  rw [Cyc.gram, Matrix.of_apply, (p _).pair_eq_integral (q _) R, ← Cyc.sheaf_move, ← Cyc.sheaf_move]
  refine .trans (integral_congr_ae (.of_forall fun g => congrArg _ ?_)) (Cyc.sheaf_pair R).symm
  rw [Cyc.poly_move, ← Cyc.poly_comm (y := Cyc.move ..), Cyc.poly_move, Cyc.poly_comm]; rfl

variable [Datum] {e : LeafGroup → ℝ} {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : Model 𝔰} {𝔊 : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} (τ : Model.IsLimitOfLamination 𝓜 𝔊 X)

theorem exists_obeysOver (apt : IsApt C X) {c : Equiv.Perm (Fin r) → ℝ} (h : Integrable e) (rel : Relates e c) (T : Legs.Tower C.N) :
    ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding T.K N),
      𝓜.v.toGround.ObeysOver (e ∘ realFactor.extend τ.α) (crossing c) (i.compPartialFieldEmb (Descent.atLegs 𝓜 T.legs)) := by
  obtain ⟨𝔊', ⟨j⟩, ⟨k⟩⟩ := apt.joinable T.absolute
  have int := integrable_twist τ h
  have aut (s) : (𝔰.functions.scaling (𝔰.Fr s)).aut = .refl _ := DFunLike.ext _ _ (𝔰.functions.aut_Fr s)
  obtain ⟨i, eq⟩ := exists_tower_emb T (j := k.emb) (ξ := 𝔊'.leg C.N) ⟨𝔊'.keepsRanks_leg_farTests (j.keepsRanks apt.keeps),
    fun _ _ _ n => (𝔊'.leg_neutral _ n).trans (k.emb_base n).symm⟩ (Model.tendsto_leg τ.γ) ((tendsto_real_remote _).comp Model.tendsto_log)
  have adic := Absolute.Valued.adic_of_valued j.isScalingEmbedding₂
  refine ⟨_, _, _, _, i, (((apt.obeysOver τ adic h rel).limit int (hyperfilter ℕ) (fun n => 𝓜.sym (𝔰.Fr ![.log (n + 1), 0])) fun _ => aut _).limit int (hyperfilter ℕ)
    (fun n => 𝓜.sym (𝔰.Fr ![0, .log (n + 1)])) fun _ => aut _).congr fun {ι _ _} m => ?_⟩
  obtain ⟨A, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le m)
  have sym (φ) (A : E.Sub ι) : (𝓜.sym φ).emb (𝔰.const A) = 𝔰.const (𝔰.base φ.1.1 A) :=
    (𝓜.sym_emb φ (𝓜.const_eq.ge (𝔰.const.range_self A))).trans (𝔰.act_const ..)
  rw [SitedFieldEmbedding.compPartialFieldEmb_apply, Descent.atLegs_const, eq]
  refine congrArg (ulim (ι := ι) _) (funext fun b => congrArg (ulim (ι := ι) _) (funext fun a => ?_))
  simp only [PartialFieldEmb.comp_apply]
  have (B : (LegField C.N).Sub ι) : HasLim fun i : ℕ => 𝔊.leg C.N (Legs.germ B (τ.γ * C.Z.real (.log (i + 1)))) :=
    HasLim.of_imp (ι := ι) (K := fun _ => O.L) (fun i : ℕ => Legs.germ B (τ.γ * C.Z.real (.log (i + 1)))) fun _ _ => (𝔊.leg C.N).on (Legs.germ_mem ..)
  rw [sym, sym]
  refine (𝔰.const.transfer_apply ((j.emb.upow _).comp τ.const)).trans ?_
  rw [SitedFieldEmbedding.comp_apply, τ.reduces _ _ (fun _ => Legs.germ_mem ..) (Legs.tends_germ _ (Model.tendsto_leg _))]
  simp [𝔰.incl_base, show ∀ B : O.L.Sub ι, j.emb (𝔊.leg C.N B) = 𝔊'.leg C.N B from fun _ => j.map_hat _]

end SteinbergForms.Definite.Count
