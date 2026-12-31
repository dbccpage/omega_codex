import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.SumSurjectsOnQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.KernelLimit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc A' cell}
open Model.Over (IsTaut IsRegular)

variable {E : Y.Sheaf H} {V M : Y.Mod H} {k₀ k : Deg H → ℕ} {C₀ : Type} [OpField C₀]

theorem Mirrors.map {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} [Algebra ℚ C₀] (f : ∀ a, M.obj a →ₗ[C₀ᵐᵒᵖ] M'.obj a)
    (comm : ∀ {a b x}, x ∈ Y.all.deg H (b - a) → ∀ v, f b ((M.act a b x).hom v) = (M'.act a b x).hom (f a v)) {U V : Summit.Generic.Part M} {U' V' : Summit.Generic.Part M'}
    (low : ∀ a, U.row a = (U'.row a).comap (f a)) (high : ∀ a, (V.row a).map (f a) = V'.row a) {l η ω c} {Q : Summit.Strong.Rounded Y l η ω} (h : Mirrors Q c V U b) :
    Mirrors Q c V' U' b := fun α β _ _ p q x mem => (h p q x mem).trans <| congrArg _ <| Eq.symm <| by
  classical
  replace mem (i j) : x i j ∈ Y.all.deg H (q j + b - (p i + b)) := by simpa using mem i j
  have swap : Summit.Generic.matrix M' (p · + b) (q · + b) x ∘ₗ .piMap (fun r => f (p r + b)) = .piMap (fun r => f (q r + b)) ∘ₗ Summit.Generic.matrix M (p · + b) (q · + b) x :=
    LinearMap.ext fun v => funext fun r => by simp [Summit.Generic.matrix, comm (mem _ _)]
  have onto : (Submodule.pi .univ fun r => V'.row (p r + b)) = (Submodule.pi .univ fun r => V.row (p r + b)).map (.piMap fun r => f (p r + b)) :=
    SetLike.coe_injective (.trans (by simp only [← high]; rfl) (Set.piMap_image_univ_pi (fun r => f (p r + b)) fun r => V.row (p r + b)).symm)
  rw [Transport.Frame.gauge_eq, Transport.Frame.gauge_eq, Prime.rank_mod _ _ _ _ mem, Prime.rank_mod _ _ _ _ mem, onto, ← Submodule.map_comp, swap, Submodule.map_comp, Rk.map_left]
  simp only [low]; rfl

set_option maxHeartbeats 600000 in
theorem Mirrors.face {L : Flat fun _ => E.M} (L' : Flat fun _ => M) {g : E.M ⟶ M} {U : GradedSubmodules E.M} (big : X.IsBig H) (t : IsTaut E.M) (t' : IsTaut M)
    (onto : ∀ a, Function.Surjective (g.app a)) (ker : ∀ a, (g.app a).hom.ker = U.1 a) {J l η ω c} {Q : Summit.Strong.Rounded Y l η ω} (h : Mirrors Q c (part ⊤) (part (lift L J U)) b) :
    Mirrors (M := moved J L') Q c ⊤ ⊥ b := by
  have low (a) : (lift L J U).1 a = (Prime.Yoneda.across L L' g a).ker := (ker_across (L' := L') t t' (ker a)).antisymm' <| by
    rintro _ ⟨v, m, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    rw [Prime.Yoneda.across_lim]; exact (congrArg (L'.lim a) (funext fun q => LinearMap.mem_ker.1 ((ker a).ge (m q)))).trans (L'.lim a).map_zero
  have high (a) := (Submodule.map_top _).trans (LinearMap.range_eq_top.2 (mass_across (L := L) (L' := L') t t' (onto a)).1)
  refine Mirrors.map (M := moved J L) (M' := moved J L') (U := part (lift L J U)) (V := part ⊤) (U' := ⊥) (V' := ⊤) (Prime.Yoneda.across L L' g ·) (fun k v => ?_) low high h
  obtain ⟨s, sec, rfl⟩ := Tests.Filtration.exists_of k
  rw [moved_act _ L sec (add_sub_cancel ..), moved_act _ L' sec (add_sub_cancel ..)]
  exact Prime.Yoneda.across_act L L' g big t (show left Y J s ∈ _ from steady_mem (mover_mem J sec)) v

theorem solves_kernel {L₀ : Flat fun _ => V} {L : Flat fun _ => M} {l l'} {R₀ : N.Row L₀ (a + o) l} (R : N.Row L (a + o) l') {g : V ⟶ M} {Z} {π : Matrix _ _ (Op A.L)} (t : IsTaut V)
    (t' : IsTaut M) (mat : NearSectionPair.IsMatrix g R₀.1.1 R.1.1 Z) (val : π.map A.ι = (R.U.map (emb _ (Up F)) * Z * R₀.V.map (emb _ (Up F))).map N.Φ) (j : Op A'.L →+* Up Γ.E) {ε} (pos : 0 ≤ ε) :
    Solves Γ L j R₀ g (π *ᵥ · = 0) (fun _ => ⊥) ε := by
  refine ⟨_, R, Z, Fin l', inferInstance, 1, mat, fun v => ?_, _, _, .bot, ?_, .of_forall fun n => ?_⟩
  · have back : R.V.map (emb _ (Up F)) * (R.U.map (emb _ (Up F)) * Z) = Z := by rw [← Matrix.mul_assoc, ← Matrix.map_mul, R.inv]; exact mat.one_mul t t'
    have up : A.ι ∘ (π *ᵥ v) = (R.U.map (emb _ (Up F))).map N.Φ *ᵥ Z.map N.Φ *ᵥ (R₀.V.map (emb _ (Up F))).map N.Φ *ᵥ (A.ι ∘ v) :=
      (funext (A.ι.toRingHom.map_mulVec π v)).trans (by simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, ← val]; rfl)
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    refine (Function.comp_eq_zero_iff _ A.ι.injective (map_zero _)).symm.trans ⟨fun e => ?_, fun e => by rw [up, e, Matrix.mulVec_zero]⟩
    rw [← back, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← up, e, Matrix.mulVec_zero]
  · rw [show cutRow Γ R ((1 : Matrix (Fin l') _ _).map j) = ⊥ from eq_bot_iff.2 fun v m => funext fun r => by
      simpa [cutRows, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.one_apply] using! congrFun (show cutRows Γ R _ *ᵥ v = 0 from m) (.inl r.2)]
    exact and_self_iff.2 ((relLength_eq_zero_of_le le_rfl).trans_le pos)
  refine ⟨(relLength_eq_zero_of_le ?_).trans_le (by positivity), (relLength_eq_zero_of_le bot_le).trans_le (by positivity)⟩
  exact fun _ m => funext fun _ => m


end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
