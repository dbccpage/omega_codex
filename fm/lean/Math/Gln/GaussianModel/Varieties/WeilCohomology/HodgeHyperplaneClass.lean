import Gln.GaussianModel.Varieties.WeilCohomology.ActionCommutesWithPullback
import Gln.GaussianModel.Varieties.WeilCohomology.SubvarietyClass
import Gln.GaussianModel.Varieties.Fibre.Defs

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound Finset CategoryTheory MonoidalCategory CartesianMonoidalCategory Super Theory.Curve

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {V W : Obj} (X : Factor) {Y : Factor} {m : ℕ}

theorem isPower_proj : IsPower (Fibre.proj X (m := m)) := fun W => by
  have d (f : W ⟶ Fibre.power X m) (k) := congrArg f.map.deg ((Fibre.isBlock_proj X k).deg ())
  have v (f : W ⟶ Fibre.power X m) (k j) := congrArg f.map.ring ((Fibre.isBlock_proj X k).val () j j rfl)
  refine ⟨fun f g e => Hom.ext ((Fibre.power X m).e.hom_ext (fun j => (v f j.1 j.2).symm.trans (congr(form ($e j.1) j.2).trans (v ..)))
    fun k => (d f k).symm.trans (congr(degree ($e k)).trans (d ..))), fun g => ?_⟩
  let s (k) : W.var.System X.Var := ⟨_, _, form_mem (g k), (g k).map.irr_le.trans <| Ideal.radical_le_radical_iff.2 <|
    (Ideal.map_mono ((obj X).e.system ()).irr_le).trans <| (Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp]; rfl)⟩
  have z (k f) (m : f ∈ X.eqs) : MvPolynomial.aeval (s k).val f = 0 :=
    (map_aeval_int (g k).map.ring ((obj X).e.system ()).val f).symm.trans ((congrArg _ ((obj X).e.aeval_system () f m)).trans (map_zero _))
  choose C h using fun k => (g k).moderate.out
  have : ((Fibre.power X m).e.lift s z).Moderate := ⟨∑ k, C k, fun n p x => by
    convert sum_mem fun k (_ : k ∈ univ) => h k n p x
    rw [sum_sub_distrib, sum_smul]
    exact congrArg _ (((Fibre.power X m).e.lift_degree s z _).trans (sum_congr rfl fun k _ => (map_zsmul ..).symm.trans (congrArg (g k).map.deg (funext fun _ => mul_one (n : ℤ)))))⟩
  let f : W ⟶ Fibre.power X m := ⟨(Fibre.power X m).e.lift s z⟩
  exact ⟨f, funext fun k => Hom.ext <| (obj X).e.hom_ext (fun j => (v f k j.2).trans (((Fibre.power X m).e.lift_reduce s z _).trans (MvPolynomial.aeval_X ..)))
    fun _ => (d f k).trans (((Fibre.power X m).e.lift_degree s z _).trans (by simp [Pi.single_apply]; rfl))⟩

variable {X} in
theorem immanant_iff {T : Theory ℝ Obj} (K : T.Curve E) (φ) (c : Equiv.Perm (Fin m) → ℝ) :
    (∀ W (x y : _ → (W ⟶ obj X)), immanant (K.real φ) c x y = 0) ↔ Fibre.perms T φ c = 0 := by
  refine ⟨fun h => K.real_injective (.trans (by simp [Fibre.perms, immanant]) ((h _ (fst .. ≫ Fibre.proj X ·) (snd .. ≫ Fibre.proj X ·)).trans (map_zero _).symm)), fun h W x y => ?_⟩
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro ((isPower_proj X W).2 x) ((isPower_proj X W).2 y)
  simpa [Fibre.perms, immanant] using congr(K.real (T.pull (lift x y) $h))

abbrev ω : Λ (obj X).var γ := Λ.ω _ γ ()

theorem lim_ω : γ.LimCl (fun i => (γ.n i : ℝ) • ClassSpace.logLine (degree (𝟙 (obj X)))) (ω γ X) := by
  have := γ.limCl_logLine (X := (obj X).var) (g := fun i => γ.n i • Pi.single () 1) (a := 1) (by simp [Blocks.units, (γ.pos _).ne'])
  simp only [map_nsmul, ClassSpace.logLine_nsmul, Fintype.sum_unique, Pi.one_apply, one_smul] at this
  exact this

theorem pull_ω {g : obj Y ⟶ obj X} (d : degree g = degree (𝟙 _)) : Λ.pull g.map (ω γ X) = ω γ Y := ((lim_ω γ X).pull _).unique (lim_ω γ Y) fun _ => by
  rw [map_smul, ClassSpace.pull_logLine, map_degree, Category.comp_id, d]

theorem chi_line (a : ℝ) (x : Λ (obj X).var γ) :
    Λ.chi (Λ.line _ γ (fun _ => a) * x) = ∑ k ∈ range (X.d + 1), (a : ℂ) ^ k / k.factorial * (toH γ x * toH γ (ω γ X) ^ k).chi := by
  have (k : ℕ) : (toH γ x * toH γ (ω γ X) ^ k).chi = Λ.chi (x * ω γ X ^ k) := by rw [← map_pow, ← map_mul, chi_toH]
  simp only [this]
  simp [Λ.line, Blocks.dim, mul_sum, smul_pow, mul_comm _ x, div_eq_inv_mul, mul_assoc]

def HyperplaneClassStatement : Prop := ∀ (X : Factor) (i : ℕ) {m : ℕ} (c : Equiv.Perm (Fin m) → ℝ), Fibre.perms (scaled γ) (Λ.mult (ω γ X ^ i)) c = 0 →
  Fibre.perms (X := X) (ordinary R) (CorrespondenceSpace.mult (ClassSpace.logLine (degree (𝟙 (obj X))) ^ i)) c = 0

variable {γ}

theorem HyperplaneClassStatement.hodge (G : HyperplaneClassStatement γ) : (super γ).Hodge ((scaledCurve γ).real (X := obj X) (ω γ X)) X.d := by
  have p : (obj X).var.PureDim X.d := dim_obj ▸ (obj X).pure
  have a : (obj X).var.Ample (degree (𝟙 _)) := ((obj X).e.polarises (u := 1) fun _ => one_pos).ample
  let w : (ordinary R).A (obj X) := ClassSpace.logLine (degree (𝟙 _))
  refine (toSuper γ).hodge (ω₀ := (ordinaryCurve R).real w) (r := (γ.n ·)) ((normal_ordinary R).super _) ((ordinaryCurve R).hodge (GaussianCohomology.Weil.logLine_pow p _)
    (fun _ _ => hodge_even p a) fun _ _ => hodge_odd (Cubic.isOrigin R weierstrass) p a) (by simp [γ.pos])
    ⟨_, _, _, _, lim_ω γ X, .zero, funext fun i => map_smul (ordinaryCurve R).real (γ.n i : ℝ) w, rfl⟩ fun i m _ c h => ?_
  rw [mult_real, immanant_iff]
  replace h := (immanant_iff ..).1 ((scaledCurve γ).mult_real (X := obj X) (ω γ X) i ▸ h)
  refine (congrArg (Fibre.perms _ · c) ((CorrespondenceSpace.comp_mult ..).symm.trans (CorrespondenceSpace.Δ_comp _))).trans (G X i c (.trans (congrArg (Fibre.perms _ · c) ?_) h))
  exact (push_graph γ (𝟙 (obj X)) _).trans (by rw [Category.comp_id, lift_fst_snd, Theory.pull_id]; rfl)

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {σ : Qbar ≃+* Qbar} {t : ℝ} {φ : F →ₒ[Qbar] F} (h : γ.IsSymmetry σ t φ) (c : ∀ x, φ (γ.const x) = γ.const x)

@[simp] theorem onH_toH (x : Λ W.var γ) : (symmetry h c).onH (toH γ x) = toH γ (move h x) := (Symmetry.onH_of ..).trans (congrArg H.of (complexifiedAct_real h x))

include c in
theorem move_ω (s : Function.Surjective (move (X := (obj X).var) h)) : move h (ω γ X) = t • ω γ X := by
  obtain z | p := (obj X).S.dim.eq_zero_or_pos
  · simp [(lim_ω γ X).unique .zero (by simp [Motive.logLine_dim_zero (z ▸ (obj X).e.smooth.2)])]
  refine sub_eq_zero.1 (Λ.eq_zero_of_dot (s.forall.2 fun x => ?_))
  rw [Λ.dot_def, sub_mul, ← move_mul (X := obj X) h c, map_sub, chi_move (X := obj X) h, sub_eq_zero]
  simpa [Blocks.units] using (chi_pow_move h x p).symm

variable {X}

theorem onH_pull (f : Statement.Morphism X Y) (y) : (symmetry h c).onH (pull γ f y) = pull γ f ((symmetry h c).onH y) := by
  have s (P : Factor) : Rational (seg P Y) := fun σ v w e _ => cell.surjective.forall.2 fun (i, j) => (value_seg P Y (𝟙 _) w i j).trans <|
    congr($((isBlock_fst _ _).rational σ v w e () i) * $((isBlock_snd _ _).rational σ v w e () j)).trans ((map_mul σ ..).symm.trans (congrArg σ (value_seg P Y (𝟙 _) v i j).symm))
  have m : Rational (matrix f) := fun σ v w e _ k => have ⟨p, h⟩ := value_matrix f k
    (h w).trans ((congrArg (MvPolynomial.aeval · p) (funext (e ()))).trans ((MvPolynomial.comp_aeval_apply _ σ.toRingHom.toRatAlgHom p).symm.trans (congrArg σ (h v).symm)))
  rw [pull_apply, pull_apply, m.onH]
  exact congrArg _ (seg_injective γ (by rw [← (s _).onH, seg_pullRight, seg_pullRight, (isBlock_snd _ _).rational.onH]))

end GaussianVarieties.Weil
