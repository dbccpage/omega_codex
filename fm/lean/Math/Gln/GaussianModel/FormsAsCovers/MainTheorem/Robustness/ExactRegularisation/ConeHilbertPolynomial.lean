import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.MatrixCone
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent GenericFibreTheory.Rational Transport Ranks
open FormsAsCovers.Rate (Moves Swap)
open FormsAsCovers.Rate.Fast (Models exists_models)
open Language.Thick (coh len_coh)
open FormsAsCovers.Shear (tw sec)
open Hall.Angles.Regular (pow)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {K : GradedComplex 𝒜 R} {X Y : 𝔸.Mod R} {a b g h : G} {s : B} {μ : 𝔸.Mod R → ℝ} {n m : ℕ} {M : Moves 𝒜 .univ}

theorem HasCopies.size_le (c : HasCopies X Y n) (m : IsSize μ) : μ Y ≤ n * μ X := by
  obtain ⟨⟨_, _, s, c⟩, _, _, t, d⟩ := And.intro c ((HasCopies.self (O := X)).pow n)
  rw [m.iso (s.iso t (Fintype.equivOfCardEq (by simp [c, d])))]; clear * - m
  induction n with
  | zero => simpa using! m.zero.le
  | succ n ih => exact (m.le_add (IsTri.biprod (Hall.Angles.Regular.pow X n) X).isExt).trans (by push_cast; linarith)

theorem apply_le {x : Arrow _} (p : HasCopies (line 𝒜 0) x.left m) (q : HasCopies (line 𝒜 g) x.right n) (size : IsSize μ) (X) :
    μ (Ordinary.apply [x] X) ≤ m * μ ((tw _ _ 0).obj X) + n * μ ((tw _ _ g).obj X) :=
  have k {g A n} : HasCopies (line 𝒜 g) A n → HasCopies ((tw _ _ g).obj X) (((onMod 𝔸 R).obj A).obj X) n :=
    fun ⟨_, _, s, c⟩ => ⟨_, _, (s.map (onMod 𝔸 R ⋙ (evaluation _ _).obj X)).left ((onModIso 𝔸 R ⟨g⟩).app X), c⟩
  (size.le₃ (ext_cone _)).trans (add_le_add ((k p).size_le size) ((k q).size_le size))

theorem Factor.on_le (f : Factor M) (size : IsSize μ) (X) : μ (f.on X) ≤ f.a * μ ((M.on 0).obj X) + f.b * μ ((M.on f.g).obj X) := by
  simpa using (size.le₃ (f.isExt X)).trans (add_le_add ((HasCopies.self.pow _).size_le size) ((HasCopies.self.pow _).size_le size))

theorem Factor.chi_on (f : Factor M) (X : 𝔸.Mod R) (a) : (f.on X).obj.chi a = f.b * X.obj.chi (a + f.g) - f.a * X.obj.chi a := by
  have add : TriAdditive fun X : 𝔸.Mod R => X.obj.chi a := chi_additive _ _ a
  have e g : ((M.on g).obj X).obj.chi a = X.obj.chi (a + g) := by simp only [Large.chi, M.homologyLength_on_obj]
  have := add (f.isExt X)
  have k (X : 𝔸.Mod R) n : (pow X n).obj.chi a = n * X.obj.chi a := by
    induction n with
    | zero => simpa using! add.zero (isZero_zero _)
    | succ n ih => exact (add (IsTri.biprod (pow X n) X).isExt).trans (by push_cast; linarith)
  simp only [k, e, add_zero] at this; linarith

theorem size_on : size h ((M.on g).obj X) = size h ((tw _ _ g).obj X) := by
  simp only [size, len_coh, M.homologyLength_on_obj]; simp

theorem rank_models (m : Models 𝔸 K X) (j a b s) : rank ((coh j X).act a b s) = (erank ((K.homology j).act a b s)).toReal :=
  Language.Thick.rank_model m.1.some (m.2 _) (m.2 _) _ j

theorem Sites.conj (𝒮 : Sites 𝒜) (m : s ∈ 𝒜 g) : ∃ θ : 𝒮.constsˣ, θ.1.1 * s * θ⁻¹.1.1 = 𝒮.map s := (𝒮.even (fun _ : Unit => s) fun _ => ⟨g, m⟩).imp fun _ h => h ()

theorem Sites.rank_conj (𝒮 : Sites 𝒜) (N : GrMod 𝒜 (Spaces R)) (θ : 𝒮.constsˣ) (m : s ∈ 𝒜 (b - a)) : rank (N.act a b (θ.1.1 * s * θ⁻¹.1.1)) = rank (N.act a b s) := by
  have inv (θ : 𝒮.constsˣ) a : N.act a a θ.1.1 ≫ N.act a a θ⁻¹.1.1 = 𝟙 _ := by rw [N.act_comp (by simpa using 𝒮.zero _), ← Subring.coe_mul]; simp
  have iso (θ : 𝒮.constsˣ) a : IsIso (N.act a a θ.1.1) := ⟨_, inv θ a, inv θ⁻¹ a⟩
  rw [← N.act_comp (b := a) (by simpa using 𝒮.zero θ⁻¹.1), ← N.act_comp m, rank_epi_comp, rank_comp_mono]

theorem Sites.loss_on (𝒮 : Sites 𝒜) : loss h b s ((𝒮.on g).obj X) = loss h b s ((tw _ _ g).obj X) := by
  obtain ⟨s', mem, part⟩ : ∃ t ∈ 𝒜 b, ∀ (N : GrMod 𝒜 (Spaces R)) a, N.act a (a + b) s = N.act a (a + b) t := ⟨_, (DirectSum.decompose 𝒜 s b).2, fun N a => by
    induction s using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | @homogeneous i x =>
      obtain rfl | n := eq_or_ne i b
      exacts [by simp, by rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 n, map_zero, N.act_of_ne x.2 (by grind)]]⟩
  replace part (X : 𝔸.Mod R) : loss h b s X = loss h b s' X := by
    simp only [loss_eq_sum, ← (hasSum_lossAt ..).tsum_eq, part]
  rw [part, part]; rename' s' => s
  obtain ⟨K, m⟩ := exists_models X
  have k : Models 𝔸 _ ((𝒮.on g).obj X) :=
    ⟨m.1.map (model 𝔸 𝔸 (𝒮.res 𝔸 R g)).on, fun _ => ((𝒮.hom 𝔸).saturated_res_iff (K := (twistComplex 𝒜 R g).obj K)).2 (saturated_twist.2 (m.2 _))⟩
  have row (K : GradedComplex 𝒜 R) j a b s : erank ((K.homology j).act a b s) = erank (HomologicalComplex.homologyMap (((Language.Thick.actNat 𝒜 R a b s).mapHomologicalComplex _).app K) j) :=
    (congrArg erank (NatTrans.app_homology (Language.Thick.actNat 𝒜 R a b s) (K.sc j))).trans (by rw [imageLength_epi_comp, imageLength_comp_mono]; rfl)
  simp only [loss_eq_sum, lossAt_tw]
  refine sum_congr rfl fun n _ => (hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => ?_)
  generalize n • h = a
  obtain ⟨θ, e⟩ := 𝒮.conj mem
  simp only [isoError_eq, len_coh, 𝒮.homologyLength_on_obj]
  rw [← 𝒮.rank_conj (coh j X) θ (by simpa), e, rank_models m, rank_models k, row, row]
  have eq : ((Language.Thick.actNat 𝒜 R a (a + b) s).mapHomologicalComplex _).app (((𝒮.res 𝔸 R g).mapHomologicalComplex _).obj K) =
      ((Language.Thick.actNat 𝒜 R (a + g) (a + b + g) (𝒮.map s)).mapHomologicalComplex _).app K :=
    HomologicalComplex.hom_ext _ _ fun n => 𝒮.res_act (𝔸 := 𝔸) g (K.X n) (by simpa)
  rw [eq]

theorem map_zero_of (T : Operation 𝔸 R) {K L} {f : K ⟶ L} (z : (𝔸.Q R).map f = 0) : (𝔸.Q R).map (T.F.map f) = 0 := by
  have i := Localization.fac (W := GenericFibreTheory.Rational.weak 𝔸 R) (T.F ⋙ 𝔸.Q R) (fun _ _ => T.weak) (𝔸.Q R)
  refine (NatIso.naturality_1 i f).symm.trans (.trans ?_ ((NatIso.naturality_1 i 0).trans (Functor.map_zero ..)))
  exact _ ≫= congrArg (Localization.lift _ _ (𝔸.Q R)).map (z.trans ((𝔸.Q R).map_zero K L).symm) =≫ _

theorem sec_iff (y : Axes.Form 𝒜) {X : 𝔸.Mod R} {K} (i : X.obj ≅ (𝔸.Q R).obj K) : sec y.cen y.g X = 0 ↔ (𝔸.Q R).map (((toTwistF _ _ y.cen y.g).mapHomologicalComplex _).app K) = 0 := by
  have e : (sec y.cen y.g X).hom ≫ _ = _ := Axes.Model.id.strict (.twist y.g) ((toTwistF _ _ y.cen y.g).mapHomologicalComplex _) i
  exact ⟨fun z => zero_of_epi_comp (Axes.Model.id.on i).hom (e.symm.trans ((congrArg (·.hom) z =≫ _).trans zero_comp)),
    fun z => ObjectProperty.hom_ext _ (zero_of_comp_mono ((Axes.Model.twist y.g).on i).hom (e.trans ((_ ≫= z).trans comp_zero)))⟩

theorem Factor.sec_on (f : Factor M) (y : Axes.Form 𝒜) (z : sec y.cen y.g X = 0) : sec y.cen y.g (f.on X) = 0 := by
  have k b N : (toTwistF _ _ y.cen y.g).app ((M.res 𝔸 R b).obj N) ≫ (M.swap b y.g).hom.app N = (M.res 𝔸 R b).map ((toTwistF _ _ y.cen y.g).app N) := GrMod.hom_ext fun c =>
    (M.res_act b N (by simpa using y.mem) =≫ _).trans ((act_comp_one N (add_right_comm c y.g b) _).trans (congrArg _ (M.fix y.cen)))
  have e := Swap.natural (τ := f.nat 𝔸 R) (H := 𝟭 _) ⟨.refl _, .refl _, fun _ => rfl⟩ (f.swap 𝔸 R y.g) (toTwistF _ _ y.cen y.g)
    (fun N => congrArg (powers _).map (k 0 N)) (fun N => congrArg (powers _).map (k f.g N)) X.obj.cx
  rw [sec_iff y (f.iso X.obj.complexIso), (Iso.eq_comp_inv _).2 e, Functor.map_comp, Functor.map_comp]
  exact ((_ ≫= map_zero_of (.cone 𝔸 (f.nat 𝔸 R)) ((sec_iff y X.obj.complexIso).1 z)) =≫ _).trans (by simp)

theorem exists_inverse (n : ℕ) (s : Step ℝ) (pos : 0 ≤ s.g) (ne : s.a ≠ s.b) : ∃ (I : Type) (_ : Fintype I) (c t : I → ℝ), (∀ i, t i ∈ Set.Icc 0 (n * s.g)) ∧
    (∀ i, ∃ k : ℕ, k • s.g = t i) ∧
    ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (h : G) (χ : G → ℝ), (fwdDiff (s.g • h))^[n] χ = 0 → ∀ a, χ a = ∑ i, c i * (s.b * χ (a + t i • h + s.g • h) - s.a * χ (a + t i • h)) := by
  induction n with
  | zero => exact ⟨Empty, inferInstance, 0, 0, nofun, nofun, fun _ _ z a => by simpa using congrFun z a⟩
  | succ n ih =>
    obtain ⟨I, _, c, t, m, q, ih⟩ := ih
    obtain ⟨k, inv⟩ : ∃ k : ℝ, k * (s.b - s.a) = 1 := ⟨_, inv_mul_cancel₀ (sub_ne_zero.2 (mod_cast ne.symm))⟩
    refine ⟨Option (I ⊕ I), inferInstance, (Option.elim · k (Sum.elim (k * s.b * c ·) (-k * s.b * c ·))), (Option.elim · 0 (Sum.elim t (t · + s.g))), ?_, ?_, fun h χ z a => ?_⟩
    · rintro (_ | i | i)
      exacts [⟨le_rfl, by dsimp; positivity⟩, ⟨(m i).1, by simp; linarith [(m i).2]⟩, ⟨add_nonneg (m i).1 pos, by simp; linarith [(m i).2]⟩]
    · rintro (_ | i | i)
      exacts [⟨0, zero_smul ..⟩, q i, let ⟨k, e⟩ := q i; ⟨k + 1, by rw [succ_nsmul, e]; rfl⟩]
    have e := congrArg (-k * s.b * ·) (ih h _ z a)
    rw [Fintype.sum_option, Fintype.sum_sum_type, ← sum_add_distrib]
    refine .trans ?_ (congrArg (_ + ·) (e.trans ((mul_sum ..).trans (sum_congr rfl fun i _ => ?_))))
    · simp [fwdDiff]; linear_combination -χ a * inv
    · simp [fwdDiff, add_smul, add_assoc]; ring

end FormsAsCovers.Summit.Robustness.Exact
