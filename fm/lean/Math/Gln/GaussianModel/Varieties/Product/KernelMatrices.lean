import Gln.GaussianModel.Varieties.CycleClasses.GradedSubspaces
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Module Function Jets

variable {R T B C : Type} [OpField R] [Algebra Qbar R] [AddCommGroup T] [Module Qbar T] [Module R T] [IsScalarTower Qbar R T]
  [AddCommGroup B] [Module Qbar B] [AddCommGroup C] [Module Qbar C] {U : Submodule Qbar B} {s : T ⊗[Qbar] B}

variable (R T) in
abbrev onto (f : B →ₗ[Qbar] C) : T ⊗[Qbar] B →ₗ[R] T ⊗[Qbar] C := AlgebraTensorModule.lTensor R T f

def left (μ : Dual Qbar T) : T ⊗[Qbar] B →ₗ[Qbar] B := lift (LinearMap.lsmul Qbar B ∘ₗ μ)

@[simp] theorem left_tmul (μ : Dual Qbar T) (t) (b : B) : left μ (t ⊗ₜ b) = μ t • b := rfl

theorem left_over (μ) (f : B →ₗ[Qbar] C) (s) : left μ (onto R T f s) = f (left μ s) := s.inductionOn (by simp) (by simp +contextual)

theorem left_ext {s t : T ⊗[Qbar] B} (h : ∀ μ, left μ s = left μ t) : s = t := by
  classical
  have (s : T ⊗[Qbar] B) (i) : equivFinsuppOfBasisLeft (.ofVectorSpace Qbar T) s i = left ((Basis.ofVectorSpace Qbar T).coord i) s := s.inductionOn (by simp) (by simp +contextual)
  exact (equivFinsuppOfBasisLeft (.ofVectorSpace Qbar T)).injective (Finsupp.ext fun i => by rw [this, this, h])

variable (R T) in
def tens (U : Submodule Qbar B) : Submodule R (T ⊗[Qbar] B) := (onto R T U.subtype).range

theorem mem_tens : s ∈ tens R T U ↔ ∀ μ, left μ s ∈ U := by
  obtain ⟨π, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  exact ⟨by rintro ⟨s, rfl⟩ μ; rw [left_over]; exact Subtype.prop _, fun m => ⟨onto R T π s, left_ext fun μ => by rw [left_over, left_over]; exact congr(($h ⟨_, m μ⟩).1)⟩⟩

def tensEquiv (U : Submodule Qbar B) [FiniteDimensional Qbar U] : (Fin (finrank Qbar U) → T) ≃ₗ[R] tens R T U :=
  (AlgebraTensorModule.congr (.refl R T) (finBasis Qbar U).equivFun ≪≫ₗ
    ({ piScalarRight Qbar Qbar T (Fin (finrank Qbar U)) with map_smul' r z := funext fun _ => z.inductionOn (by simp [smul_comm r, smul_tmul']) (by simp +contextual) } : _ ≃ₗ[R] _)).symm ≪≫ₗ
    .ofInjective (onto R T U.subtype) (Flat.lTensor_preserves_injective_linearMap _ U.injective_subtype)

instance [FiniteDimensional Qbar U] [Module.Finite R T] : Module.Finite R (tens R T U) := .equiv (tensEquiv U)
instance [FiniteDimensional Qbar U] [Module.Projective R T] : Module.Projective R (tens R T U) := .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) ≪≫ₗ tensEquiv U)

theorem rdim_tens_eq_finrank_mul [FiniteDimensional Qbar U] [Module.Finite R T] : rdim R (tens R T U) = finrank Qbar U * rdim R T := by rw [← realModuleDim_congr (tensEquiv (R := R) (T := T) U)]; simp

def right (φ : Dual Qbar B) : R ⊗[Qbar] B →ₗ[R] R := (AlgebraTensorModule.rid Qbar R R).toLinearMap ∘ₗ onto R R φ

@[simp] theorem right_tmul (φ : Dual Qbar B) (r : R) (b) : right φ (r ⊗ₜ b) = φ b • r := rfl

theorem mem_baseChange {x : R ⊗[Qbar] B} : x ∈ U.baseChange R ↔ ∀ φ ∈ U.dualAnnihilator, right φ x = 0 := by
  have (μ : Dual Qbar R) (φ : Dual Qbar B) : μ (right φ x) = φ (left μ x) := x.inductionOn (by simp [mul_comm]) (by simp +contextual)
  simp only [← forall_dual_apply_eq_zero_iff Qbar (right _ x), this]
  exact (mem_tens (R := R) (U := U) (s := x)).trans ((forall_congr' fun _ => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).symm).trans (by tauto))

theorem exists_cut {U : Submodule R R} (h : U.FG) : ∃ f, ∀ r, r * f = 0 ↔ r ∈ U := by
  have := Module.Finite.iff_fg.2 h
  obtain ⟨Q, c⟩ := exists_complement U
  exact ⟨Q.projection U c.symm 1, fun r => by rw [← smul_eq_mul, ← map_smul]; simp⟩

variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S]

variable (X) in
def split : (X.prod X).A ≃ₗ[Qbar] X.A ⊗[Qbar] X.A := .refl ..

omit e in
theorem split_symm (x y) : (split X).symm (x ⊗ₜ y) = (X.fst X).ring x * (X.snd X).ring y := ((Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans (by simp; rfl)).symm

@[elab_as_elim] theorem split_induction {P : (X.prod X).A → Prop} (f) (tmul : ∀ x y, P ((split X).symm (x ⊗ₜ y))) (add : ∀ f g, P f → P g → P (f + g)) : P f :=
  TensorProduct.inductionOn (motive := P) f tmul add

@[simp] theorem evalSnd_split (φ : Dual Qbar X.A) (x y) : evalSnd φ ((split X).symm (x ⊗ₜ y)) = φ y • x := rfl

theorem evalSnd_mem (φ : Dual Qbar X.A) {a b f} (h : f ∈ (X.prod X).deg (a, b)) : evalSnd φ f ∈ X.deg a :=
  (Submodule.map₂_le (r := (X.deg a).comap (evalSnd φ))).2 (fun _ m _ _ => (X.deg a).smul_mem _ m) h

theorem mem_sup_maps {I J : Ideal X.A} {f} : f ∈ I.map (X.fst X).ring ⊔ J.map (X.snd X).ring ↔ ∀ φ : Dual Qbar X.A, (∀ y ∈ J, φ y = 0) → evalSnd φ f ∈ I := by
  have k := Algebra.TensorProduct.map_ker (Ideal.Quotient.mkₐ Qbar I) (Ideal.Quotient.mkₐ Qbar J) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
  rw [show RingHom.ker (Ideal.Quotient.mkₐ Qbar I) = I from Ideal.mk_ker, show RingHom.ker (Ideal.Quotient.mkₐ Qbar J) = J from Ideal.mk_ker] at k
  let π := TensorProduct.map (Ideal.Quotient.mkₐ Qbar I).toLinearMap (Ideal.Quotient.mkₐ Qbar J).toLinearMap
  have this (μ) (φ : Dual Qbar (X.A ⧸ J)) : φ (left μ (π (split X f))) = μ (Ideal.Quotient.mkₐ Qbar I (evalSnd (φ ∘ₗ (Ideal.Quotient.mkₐ Qbar J).toLinearMap) f)) :=
    split_induction f (by simp [π, mul_comm, -Ideal.Quotient.mkₐ_eq_mk]) (by simp +contextual)
  refine (SetLike.ext_iff.1 k f).symm.trans (show π (split X f) = 0 ↔ _ from ⟨fun z φ h => ?_, fun h => left_ext fun μ => eval_apply_injective Qbar (LinearMap.ext fun φ => ?_)⟩)
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((forall_dual_apply_eq_zero_iff Qbar _).1 fun μ => (this μ ((J.restrictScalars Qbar).liftQ φ h)).symm.trans (by simp [z]))
  · simp [this, Ideal.Quotient.eq_zero_iff_mem.2 (h (φ ∘ₗ (Ideal.Quotient.mkₐ Qbar J).toLinearMap) fun y m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m])]

theorem eq_zero_of_evalSnd {f : (X.prod X).A} (h : ∀ φ, evalSnd φ f = 0) : f = 0 := by simpa using (mem_sup_maps (I := ⊥) (J := ⊥)).2 fun φ _ => h φ

instance {Y : Variety Qbar} [Y.Projective] (g) : FiniteDimensional Qbar (Y.deg g) := Module.Finite.iff_fg.2 (Y.fg_deg g)

instance {Y : Variety Qbar} [Y.Projective] (g U) : FiniteDimensional Qbar ↥(Y.deg g ⊓ U) := Submodule.finiteDimensional_inf_left ..

def syzygies (V : Submodule R (T ⊗[Qbar] X.A)) (J : Ideal (X.prod X).A) (d : (X.prod X).G) : Submodule R (T ⊗[Qbar] (X.prod X).A) :=
  tens R T ((X.prod X).deg d ⊓ J.restrictScalars Qbar) ⊓ ⨅ φ, V.comap (onto R T (evalSnd φ))

theorem mem_syzygies {V : Submodule R (T ⊗[Qbar] X.A)} {J d s} : s ∈ syzygies V J d ↔ (∀ μ, left μ s ∈ (X.prod X).deg d ∧ left μ s ∈ J) ∧ ∀ φ, onto R T (evalSnd φ) s ∈ V :=
  mem_tens.and (Submodule.mem_iInf _)

def finitePart {F : Type} (s : Finset S.Spot) (f : Option S.Spot → F) : Problem S F Unit := .range fun p : s.insertNone => (p.1.elim .zero (·.dual 1), fun _ => f p)

variable [Module.Finite R T]

theorem rdim_syzygies_le [X.Projective] (V : Submodule R (T ⊗[Qbar] X.A)) {J J'} (l : J ≤ J') (d) : rdim R (syzygies V J' d) - rdim R (syzygies V J d) ≤
    (finrank Qbar ↥((X.prod X).deg d ⊓ J'.restrictScalars Qbar) - finrank Qbar ↥((X.prod X).deg d ⊓ J.restrictScalars Qbar)) * rdim R T := by
  have k : tens R T ((X.prod X).deg d ⊓ J.restrictScalars Qbar) ≤ tens R T ((X.prod X).deg d ⊓ J'.restrictScalars Qbar) := fun _ m => mem_tens.2 fun μ => (mem_tens.1 m μ).imp_right (l ·)
  rw [sub_mul, ← rdim_tens_eq_finrank_mul, ← rdim_tens_eq_finrank_mul, ← Marked.excess_of_ge₃ k]
  refine .trans ?_ (Marked.excess_mono₄ (A' := syzygies V J' d) inf_le_left le_rfl)
  rw [Marked.exc, show syzygies V J' d ⊓ _ = syzygies V J d by rw [syzygies, inf_right_comm, inf_of_le_right k]; rfl]

theorem exists_problem [Module.Projective R T] {a : X.G} (small : finrank Qbar (X.deg a) * rdim R T ≤ 1) {V : Submodule R (T ⊗[Qbar] X.A)} (fg : V.FG)
    (le : V ≤ tens R T (X.deg a)) {u : S.ι → ℕ} (pos : ∀ i, 0 < u i) : ∃ (ι : T ⊗[Qbar] (X.prod X).A →ₗ[R] R ⊗[Qbar] S.Ring) (f : Option S.Spot → R),
      (∀ y s, ι (onto R T (.mulLeft Qbar ((X.snd X).ring (e.reduce y))) s) = ι s * 1 ⊗ₜ S.reduce y) ∧ (∀ b, ∀ s ∈ syzygies V ⊤ (a, b), ι s = 0 → s = 0) ∧
        ∀ s b, (finitePart s f).sol u b = (syzygies V (⨅ p ∈ s, pairIdeal X 1 u p) (a, e.degree b)).map (.pi fun _ => ι) := by
  obtain ⟨κ, inj⟩ : ∃ κ : T ⊗[Qbar] X.A →ₗ[R] R, Set.InjOn κ (tens R T (X.deg a)) := by
    obtain ⟨κ, h⟩ := exists_injective_of_realDim_le (R := R) (M := tens R T (X.deg a)) (N := R) (by simpa [rdim_tens_eq_finrank_mul])
    obtain ⟨π, k⟩ := (X.deg a).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    have this (s) : onto R T π (onto R T (X.deg a).subtype s) = s := left_ext fun μ => by rw [left_over, left_over]; exact congr($k _)
    refine ⟨κ ∘ₗ (onto R T (X.deg a).subtype).rangeRestrict ∘ₗ onto R T π, ?_⟩
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ q
    simp only [LinearMap.comp_apply, this] at q; exact congrArg Subtype.val (h q)
  obtain ⟨i, hi⟩ := Class.exists_ringEquiv X
  obtain ⟨ι, hι⟩ : ∃ ι : T ⊗[Qbar] (X.prod X).A →ₗ[R] R ⊗[Qbar] S.Ring, ∀ t x y, ι (t ⊗ₜ (split X).symm (x ⊗ₜ y)) = κ (t ⊗ₜ x) ⊗ₜ i y :=
    ⟨AlgebraTensorModule.map κ i.toLinearMap ∘ₗ (AlgebraTensorModule.assoc Qbar Qbar R ..).symm.toLinearMap ∘ₗ onto R T (split X).toLinearMap, fun _ _ _ => rfl⟩
  have con (φ s) : right φ (ι s) = κ (onto R T (evalSnd (φ ∘ₗ i.toLinearMap)) s) :=
    s.inductionOn (fun t f => split_induction f (by simp [hι]) (by simp +contextual [tmul_add])) (by simp +contextual)
  have deg (b y) : i y ∈ S.sections b ↔ y ∈ X.deg (e.degree b) := by simp [e.deg_eq, ← hi]
  have dual {P : Dual Qbar X.A → Prop} : (∀ φ, P φ) ↔ ∀ φ : Dual Qbar S.Ring, P (φ ∘ₗ i.toLinearMap) := i.toLinearEquiv.dualMap.surjective.forall
  let W (p : Option S.Spot) := p.elim V fun p => tens R T (X.deg a ⊓ ((p.mark.ideal u).map e.reduce).restrictScalars Qbar)
  choose f hf using fun p => exists_cut (.map κ (show (W p).FG from p.rec fg fun _ => Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite R (tens ..)))))
  have cond (p) (x : R ⊗[Qbar] S.Ring) (U : Submodule Qbar S.Ring) : x * f p ⊗ₜ 1 ∈ U.baseChange R ↔ ∀ φ ∈ U.dualAnnihilator, right φ x ∈ (W p).map κ := by
    have this (φ) : right φ (x * f p ⊗ₜ 1) = right φ x * f p := x.inductionOn (by simp) (by simp +contextual [add_mul])
    simp only [mem_baseChange, this, hf]
  have spot (p : S.Spot) {b s} (m : ∀ μ, left μ s ∈ (X.prod X).deg (a, b)) :
      ι s * f p ⊗ₜ 1 ∈ ((((p.dual 1).ideal u).map S.reduce).restrictScalars Qbar).baseChange R ↔ ∀ μ, left μ s ∈ pairIdeal X 1 u p := by
    simp only [cond, pairIdeal, mem_sup_maps]
    rw [forall_comm, dual]
    refine forall_congr' fun φ => .trans (.imp ?_ ?_) imp_forall_iff
    · rw [Submodule.mem_dualAnnihilator, show S.reduce = i.toAlgHom.comp e.reduce from AlgHom.ext (hi · |>.symm), ← Ideal.map_mapₐ]
      simp [Ideal.mem_map_iff_of_surjective i.toAlgHom i.surjective]
    rw [con]
    refine (inj.mem_image_iff (s₁ := tens R T (X.deg a ⊓ ((p.mark.ideal u).map e.reduce).restrictScalars Qbar)) (by exact fun _ h => mem_tens.2 fun μ => (mem_tens.1 h μ).1) (mem_tens.2 ?_)).trans (mem_tens.trans ?_) <;> simp only [left_over]
    exacts [fun μ => evalSnd_mem _ (m μ), forall_congr' fun μ => and_iff_right (evalSnd_mem _ (m μ))]
  refine ⟨ι, f, fun y s => ?_, fun b s m z => left_ext fun μ => (eq_zero_of_evalSnd (dual.2 fun φ => ?_)).trans (map_zero _).symm, fun t b => Submodule.ext fun x => ?_⟩
  · have this (x z) : (X.snd X).ring (e.reduce y) * (split X).symm (x ⊗ₜ z) = (split X).symm (x ⊗ₜ (z * e.reduce y)) := by simp only [split_symm, map_mul]; ring
    exact s.inductionOn (fun t f => split_induction f (fun x z => by rw [AlgebraTensorModule.lTensor_tmul, LinearMap.mulLeft_apply, this]; simp [hι, hi]) (by simp +contextual [tmul_add, add_mul, mul_add])) (by simp +contextual [add_mul])
  · rw [← left_over (R := R), inj (le ((mem_syzygies.1 m).2 _)) (zero_mem _) (by rw [← con, z, map_zero, map_zero]), map_zero]
  simp only [Problem.mem_sol, finitePart, Set.forall_mem_range, Subtype.forall, Finset.forall_mem_insertNone, Fintype.sum_unique, Unique.forall_iff, Option.elim,
    Blocks.Mark.map_zero pos, Submodule.mem_map, mem_syzygies, Ideal.mem_iInf, cond none, Submodule.restrictScalars_bot, Submodule.dualAnnihilator_bot]
  refine ⟨fun ⟨⟨y, d⟩, h, k⟩ => ?_, ?_⟩
  · let β := finBasis Qbar (S.sections b)
    choose v mv hv using fun q => h (Subspace.dualLift _ (β.coord q)) trivial
    let put (q) := (split X).symm.toLinearMap ∘ₗ (TensorProduct.mk Qbar X.A X.A).flip (i.symm (β q))
    have A (q v) : ι (onto R T (put q) v) = κ v ⊗ₜ (β q).1 := v.inductionOn (by simp [put, hι]) (by simp +contextual [add_tmul])
    have B (q φ v) : onto R T (evalSnd φ) (onto R T (put q) v) = φ (i.symm (β q)) • v := v.inductionOn (by simp [put]) (by simp +contextual)
    have m (μ) : left μ (∑ q, onto R T (put q) (v q)) ∈ (X.prod X).deg (a, e.degree b) := by
      simp only [map_sum, left_over]
      exact sum_mem fun q _ => Submodule.apply_mem_map₂ (TensorProduct.mk ..) (mem_tens.1 (le (mv q)) μ) ((deg ..).1 (by rw [i.apply_symm_apply]; exact (β q).2))
    have eq : ι (∑ q, onto R T (put q) (v q)) = x default := by
      simp only [map_sum, A, hv, ← d]
      refine y.inductionOn (fun r y => ?_) (by simp +contextual [add_tmul, Finset.sum_add_distrib])
      conv_rhs => rw [← β.sum_repr y]
      simp [tmul_sum, smul_tmul', -Basis.sum_repr]
    exact ⟨_, ⟨fun μ => ⟨m μ, fun p h => (spot p m).1 (eq ▸ k p h) μ⟩, fun φ => by simp only [map_sum, B]; exact sum_mem fun q _ => V.smul_of_tower_mem _ (mv q)⟩, funext fun _ => eq⟩
  rintro ⟨s, ⟨m, h⟩, rfl⟩
  refine ⟨?_, fun φ _ => ⟨_, h _, (con ..).symm⟩, fun p k => (spot p (m · |>.1)).2 fun μ => (m μ).2 p k⟩
  obtain ⟨s, rfl⟩ := (mem_tens (R := R)).2 (m · |>.1)
  refine s.inductionOn (fun t f => ?_) fun _ _ a b => by simpa using add_mem a b
  exact (Submodule.map₂_le (r := (((S.sections b).baseChange R).comap ι |>.restrictScalars Qbar).comap (TensorProduct.mk Qbar T _ t))).2
    (fun x _ y m => Set.mem_of_eq_of_mem (s := (S.sections b).baseChange R) (hι t x y) (Submodule.tmul_mem_baseChange_of_mem _ ((deg ..).2 m))) f.2

end GaussianVarieties.Product
