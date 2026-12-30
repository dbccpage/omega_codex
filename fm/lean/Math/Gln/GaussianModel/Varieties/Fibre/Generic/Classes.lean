import Gln.GaussianModel.Varieties.Fibre.Generic.UnipotentJetClass
import Gln.GaussianModel.Varieties.Fibre.Generic.IntersectionNumber
import Gln.GaussianModel.Varieties.Fibre.Generic.Subbundle

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function Jets Contract Module TensorProduct Matrix
open GaussianVarieties.Class (toRing)

variable {A F R α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α]
  {S : Blocks} {X : Variety A} {Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y S] [Base X] {E : Ord X} {M : X.Mod} {s u : S.ι → ℕ} {a b c d : ℕ}

theorem Models.smul_mem (h : E.Models a u M) (l : a ≤ b) {f} (m : f ∈ E.deg u b) {x} (k : x ∈ X.deg (c • e.unit u)) : x • f ∈ E.deg u (c + b : ℕ) := by
  obtain ⟨⟨b, rfl⟩, ν, h⟩ := And.intro (Nat.exists_eq_add_of_le' l) h
  obtain ⟨m, o, rfl⟩ := (h.image b).le m
  exact add_assoc c b a ▸ (h.image _).ge ⟨_, M.smul_mem' k o (add_smul ..).symm, map_smul ..⟩

variable (R Y a u E) in
def ordAt : ClassSpace Y R := ordSpan R {v | ∃ b ≥ a, v ∈ sections Y u b (E.set u)}

theorem lift_eq (h : E.Models a u M) (pos : ∀ k, 0 < u k) : lift R Y M = ClassSpace.twist (a • e'.unit u) (ordAt R Y E u a) :=
  h.choose_spec.lift_eq (c := a) pos (fun _ => id) fun b l _ ⟨f, m, k⟩ j =>
    Submodule.subset_span ⟨a + b, le_self_add, _, Models.smul_mem h l m (X.pow_mem ((e.axes u).mem j) a), k ▸ funext fun _ => by simp⟩

theorem mem_span_of_slices {ι : Type} [Fintype ι] {T : Set (ι → Y.A)} {v : ι → R ⊗[Qbar] S.Ring} (h : ∀ l, (fun i => (toRing Y).symm (Marked.slice l (v i))) ∈ Submodule.span Qbar T) :
    v ∈ Submodule.span R ((fun f i => (1 : R) ⊗ₜ toRing Y (f i)) '' T) := by
  classical
  let φ := LinearEquiv.lTensor R (.piCongrRight fun _ : ι => (toRing Y).toLinearEquiv) ≪≫ₗ piRight Qbar Qbar R _
  obtain ⟨v, rfl⟩ := φ.surjective v
  have k (v : R ⊗[Qbar] (ι → Y.A)) (l i) : Marked.slice l v i = (toRing Y).symm (Marked.slice l (φ v i)) := by
    induction v with
    | tmul => simp [φ]
    | add _ _ a b => simp only [map_add, Pi.add_apply, a, b]
  obtain ⟨w, rfl⟩ : v ∈ (Submodule.span Qbar T).baseChange R := Marked.mem_baseChange.2 fun l => Set.mem_of_eq_of_mem (funext (k v l)) (h l)
  refine w.inductionOn (fun r t => Set.mem_of_eq_of_mem (funext fun _ => tmul_eq_smul_one_tmul r _) <| Submodule.smul_mem _ r <| Submodule.span_le_restrictScalars Qbar R _ <|
    Submodule.apply_mem_span_image_of_mem_span (φ.toLinearMap ∘ₗ mk Qbar R _ 1) t.2) fun _ _ a b => by rw [map_add, map_add]; exact add_mem a b

theorem rdim_span_tmul_eq_finrank {ι : Type} [Fintype ι] (T : Set (ι → Y.A)) {g} (h : ∀ v ∈ T, ∀ i, v i ∈ Y.deg g) :
    rdim R (Submodule.span R ((fun f i => (1 : R) ⊗ₜ[Qbar] toRing Y (f i)) '' T)) = finrank Qbar (Submodule.span Qbar T) := by
  classical
  let φ := LinearMap.pi fun i : ι => ((toRing Y).toLinearMap ∘ₗ .proj i).baseChange R
  have : Module.Finite Qbar (Submodule.span Qbar T) := .of_fg ((Submodule.fg_pi fun _ => Y.fg_deg g).of_le (Submodule.span_le.2 fun v m i _ => h v m i))
  have : Injective φ := by
    convert (LinearEquiv.lTensor R (.piCongrRight fun _ : ι => (toRing Y).toLinearEquiv) ≪≫ₗ piRight Qbar Qbar R _).injective using 1
    exact funext fun v => v.inductionOn (fun _ _ => rfl) fun _ _ a b => by rw [map_add, map_add, a, b]
  have k {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (h : Injective f) (U) := realModuleDim_congr (Submodule.equivMapOfInjective f h U)
  rw [← rdim_baseChange_eq_finrank (R := R), k (M := R ⊗[Qbar] (ι → Y.A)) (N := ι → R ⊗[Qbar] S.Ring) φ this (.baseChange ..), Submodule.baseChange_span, Submodule.map_span, Set.image_image]; rfl

theorem image_sections : (fun f i => (1 : R) ⊗ₜ[Qbar] S.reduce (.map (algebraMap A Qbar) (f i))) '' {f : _ → S.Poly A | e.reduce ∘ f ∈ E.deg u b} =
    (fun f i => 1 ⊗ₜ toRing Y (f i)) '' sections Y u b (E.set u) := by
  conv_rhs => rw [sections, ← e.surjective.comp_left.image_preimage {f ∈ E.set u | _}, Set.image_image, Set.image_image]
  exact Set.image_congr' (by simp)

variable (R Y) in
theorem exists_retract (h : E.Models a u M) (room : Roomy X a) (pos : ∀ k, 0 < u k) (k : E.Summand u c) (l : a ≤ c) : ∃ ρ, Retract _ Y u c ρ ∧
    ordSpan R (.range (stack ρ)) = ordAt R Y E u a ∧ ∀ b ≥ c, ∀ v : Word X u E.word → _, (∀ i, v i ∈ (S.sections (b • intCastVector₂ u)).baseChange R) →
      (v ∈ Submodule.span R ((fun f i => (1 : R) ⊗ₜ toRing Y (f i)) '' sections Y u b (E.set u)) ↔
        ∀ j q, ∑ p, v p * 1 ⊗ₜ toRing Y (ρ j p q) = v q * 1 ⊗ₜ toRing Y ((e'.axes u).val j ^ c)) := by
  obtain ⟨ρ, row, fix⟩ : ∃ ρ : _ → Matrix _ _ Y.A, (∀ j p, ρ j p ∈ sections Y u c (E.set u)) ∧ ∀ j, ∀ b ≥ c, ∀ v ∈ sections Y u b (E.set u), v ᵥ* ρ j = (e'.axes u).val j ^ c • v := by
    choose ρ row fix using k
    exact ⟨fun j => (ρ j).map (e.change e').ring, fun j p => ⟨_, row j p, rfl⟩, fun j b l _ ⟨f, m, o⟩ => o ▸ funext fun q => by simp [← RingHom.map_vecMul, fix j b l f m]⟩
  refine ⟨ρ, ⟨fun j p => sections_mem (row j p), fun i j => funext fun p => fix j c le_rfl _ (row i p)⟩, ?_, fun b o v m => ⟨fun k j q => ?_, fun k => mem_span_of_slices fun φ => ?_⟩⟩
  · simpa using congr(ClassSpace.twist (-(a • e'.unit u)) $((h.choose_spec.lift_eq (R := R) (T := .range (stack ρ)) (c := c) pos (Set.forall_mem_range.2 fun _ => ⟨c, l, row ..⟩) fun b l v m j => by
      rw [← fix j b l v m, vecMul_eq_sum]; exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, p), rfl⟩)).symm.trans (lift_eq h pos)))
  · clear m
    induction k using Submodule.span_induction with
    | mem _ k => obtain ⟨f, m, rfl⟩ := k; simpa [vecMul, dotProduct, tmul_sum, mul_comm] using congr((1 : R) ⊗ₜ[Qbar] toRing Y ($(fix j b o f m) q))
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, a]
  refine h.choose_spec.saturated (w := u) (room.line pos) (l.trans o) l (fun p => ?_) fun j => ⟨c, Set.mem_of_eq_of_mem (funext fun q => ?_)
    (sum_mem fun p (_ : p ∈ Finset.univ) => Submodule.smul_mem _ ((toRing Y).symm (Marked.slice φ (v p))) (Submodule.subset_span (row j p)))⟩
  · exact map_nsmul e'.degree b (intCastVector₂ u) ▸ (Submodule.mem_map_equiv (e := (toRing Y).toLinearEquiv) _).1 ((Class.map_toRing _).ge (Marked.mem_baseChange.1 (m p) φ))
  · simpa [Marked.slice_mul, mul_comm] using congr((toRing Y).symm (Marked.slice φ $((k j q).symm)))

variable [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {y : Λ Y γ}

variable (E γ s a y) in
structure Has : Prop where
  models : ∀ n > 0, ∃ M, E.Models a (n • s) M
  lim : γ.LimCl (fun i => (volume γ s i ^ E.word.length)⁻¹ • ordAt R Y E (s * S.units (γ.n i)) a) y

variable (Y s γ) in
theorem beam_add_eq_mul (a b) : unitLineBundle Y s γ (a + b) = unitLineBundle Y s γ a * unitLineBundle Y s γ b :=
  (limCl_twist_beam Y s γ _).unique ((limCl_twist_beam Y s γ a).mul (limCl_twist_beam Y s γ b)) fun _ => by rw [← ClassSpace.twist_eq_mul, ClassSpace.twist_twist, add_smul]

omit [IsHard (lin R)] [AlgClosed R] in
theorem nilpotent_twist (g : Y.G) : IsNilpotent (1 - ClassSpace.twist g 1 : ClassSpace Y R) :=
  have (n : ℕ) : (1 - ClassSpace.twist g 1 : ClassSpace Y R) ^ n = ((1 - ClassSpace.twist g) ^ n : ClassSpace Y R →L[ℝ] _) 1 := by induction n <;> simp [pow_succ', sub_mul, ClassSpace.twist_mul, *]
  ⟨_, (this _).trans congr($(ClassSpace.one_sub_twist_pow (R := R) _ Y.dim.lt_add_one) 1)⟩

variable (Y s γ) in
theorem isNilpotent_beam_sub_one (d) : IsNilpotent (unitLineBundle Y s γ d - 1) :=
  neg_sub 1 (unitLineBundle Y s γ d) ▸ .neg (isNilpotent_of_lim (Germs.LimCl.one.sub (limCl_twist_beam Y s γ d)) fun _ => nilpotent_twist _)

theorem units_eq (mov : ∀ k, S.moving k) (n : ℕ) : s * S.units n = n • s := funext fun k => by simp [Blocks.units, mov, mul_comm]

variable (mov : ∀ k, S.moving k) (pos : ∀ k, 0 < s k)
include mov pos

theorem has_of_lift (h : ∀ n > 0, ∃ M, E.Models a (n • s) M) {x : ℕ → ClassSpace Y R} (lim : γ.LimCl x y)
    (k : ∀ i, ∃ M, E.Models a (γ.n i • s) M ∧ (volume γ s i ^ E.word.length)⁻¹ • lift R Y M = ClassSpace.twist (a • e'.unit (γ.n i • s)) (x i)) : Has E s a γ y :=
  ⟨h, lim.congr fun i => by
    obtain ⟨M, m, k⟩ := k i
    rw [lift_eq m fun k => mul_pos (γ.pos i) (pos k)] at k
    rw [units_eq mov]; simpa using congr(ClassSpace.twist (-(a • e'.unit (γ.n i • s))) $k.symm)⟩

theorem has_unit (room : Roomy X a) : Has (.unit X) s a γ (1 : Λ Y γ) :=
  have k (n) (p : 0 < n) := room.unit (u := n • s) fun k => mul_pos p (pos k)
  has_of_lift mov pos (⟨_, k · ·⟩) .one fun i => ⟨_, k _ (γ.pos i), by simp [lift_twist, lift_O, Ord.unit]⟩

theorem Has.hilbert (h : Has E s a γ y) (l : a ≤ d) : E.hilbert (γ.filter.map γ.n) s d = Λ.chi (unitLineBundle Y s γ d * y) / S.vol (s ·) :=
  tendsto_nhds_unique ((tendsto_hilbert (𝒩 := γ.filter.map γ.n) (eventually_map.2 (.of_forall γ.pos)) pos E d).comp tendsto_map)
    ((((limCl_twist_beam Y s γ d).mul h.lim).chi.div_const _).congr fun i => by
      obtain ⟨⟨d, rfl⟩, M, ν, m⟩ := And.intro (Nat.exists_eq_add_of_le' l) (h.models _ (γ.pos i))
      have c : d • e.unit (γ.n i • s) ∈ e.cone := e.smul_mem_cone ..
      have := m.nice.finite; have := (m.nice.free c).2
      have k := chi_lift (R := R) (Y := Y) (m.nice.at c)
      rw [lift_eq ⟨ν, m⟩ fun k => mul_pos (γ.pos i) (pos k), map_nsmul, e.change_unit, ClassSpace.twist_twist, ← add_smul,
        (Submodule.equivMapOfInjective (ν.hom.restrictScalars A) m.inj _).finrank_eq, ← Submodule.span_eq (.map ..)] at k
      rw [mul_smul_comm, map_smul, ← ClassSpace.twist_eq_mul, div_div, mul_comm (S.volAt _), ← volume_eq, volume, units_eq mov, k, Function.comp_apply, Ord.deg, m.image]
      exact (congrArg (· / _) (inv_mul_eq_div ..)).trans (div_div ..))

theorem Has.omega (h : Has E s a γ y) (room : Roomy X a) (l : 2 * a ≤ d) :
    Has (E.omega d) s a γ (E.hilbert (γ.filter.map γ.n) s d • 1 - unitLineBundle Y s γ d * (y * jetClass Y γ s)) := by
  classical
  refine has_of_lift mov pos (fun n p => (room.omega (fun k => mul_pos p (pos k)) (h.models n p).choose_spec l).imp fun _ => And.left)
    ((Germs.LimCl.one.smul ((tendsto_hilbert (𝒩 := γ.filter.map γ.n) (eventually_map.2 (.of_forall γ.pos)) pos E d).comp tendsto_map)).sub
      ((limCl_twist_beam Y s γ d).mul (h.lim.mul (lim_jetClass Y γ s)))) fun i => ?_
  have p (k) : 0 < (γ.n i • s) k := mul_pos (γ.pos i) (pos k)
  obtain ⟨M, m⟩ := h.models _ (γ.pos i)
  obtain ⟨K, k, -, -, -, ι, π, q⟩ := room.omega p m l
  refine ⟨K, k, ?_⟩
  rw [eq_sub_of_add_eq (lift_add q.zero q.out .of_finite).symm, room.lift_jet p (by omega) m.choose_spec.nice, lift_eq m p, lift, ClassSpace.ord_congr (Map.pullPi ..), ord_pi, ← lift,
    lift_twist, lift_O, Nat.add_sub_cancel' (by omega), map_nsmul, e.change_unit, volume, units_eq mov]
  simp [ClassSpace.twist_mul, smul_sub, smul_smul, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, add_comm, pow_succ, div_eq_inv_mul]

theorem Has.exists_subbundle (h : Has E s a γ y) (room : Roomy X a) (k : ∀ n > 0, E.Summand (n • s) c) (l : a ≤ c) : ∃ B : Subbundle Y s c, B.Has γ y ∧
    ∀ {α : Type} [Fintype α] (W : Problem S F α), ∀ b ≥ c, E.generic s γ W b = B.dim γ (spot s b) (stretch (s ·) W) / S.vol (s ·) := by
  classical
  have (u : S.ι → ℕ) (o : ∃ n > 0, s * u = n • s) := exists_retract R Y (E := E) (u := s * u) (c := c) (Exists.choose_spec (o.elim fun n o => o.2.symm ▸ h.models n o.1 : ∃ M, E.Models a (s * u) M))
    room (o.elim fun n o => o.2.symm ▸ fun k => mul_pos o.1 (pos k)) (o.elim fun n o => o.2.symm ▸ k n o.1) l
  choose! ρ r ord iff using this
  obtain ⟨C, _, card⟩ := exists_card_word X E.word
  let B : Subbundle Y s c := ⟨_, ρ, fun u => if ∀ k, 0 < (s * u) k then (S.vol ((s * u) ·) ^ E.word.length)⁻¹ else 0, fun u => by unfold Blocks.vol; positivity,
    ⟨⌈C⌉₊, fun u => by
      split_ifs with p
      exacts [((inv_mul_le_iff₀' (pow_pos (vol_pos p) _)).2 (card _ p)).trans (Nat.le_ceil C), by simp]⟩, fun p => r _ ⟨_, p, units_eq mov _⟩⟩
  have w (i) : B.w (S.units (γ.n i)) = (volume γ s i ^ E.word.length)⁻¹ := ite_eq_left fun k => mul_pos (pos k) (S.units_pos (γ.pos i) k)
  refine ⟨B, h.lim.congr fun i => congr($(w i) • $(ord _ ⟨_, γ.pos i, units_eq mov _⟩)).symm, fun {α} _ W b big => ?_⟩
  have {f g} (h : ∀ (P : Problem S R α) i, f P (S.units (γ.n i)) = g P (S.units (γ.n i))) : γ.limit f W = γ.limit g W := by simp only [Germs.limit, h]
  rw [Subbundle.dim, ← limit_stretch ((B.exists_tame _).choose_spec α)]
  refine congrArg (· / S.vol (s ·)) (this fun P i => ?_)
  refine (div_eq_inv_mul ..).trans (congrArg₂ (· * ·) (w i).symm (realModuleDim_congr (.ofEq _ _ ?_)))
  rw [sol_stretch (v := s * S.units (γ.n i)) fun _ => (Nat.cast_mul ..).symm, ceil_spot]
  refine Submodule.ext fun v => and_congr_right fun m => (Submodule.mem_iInf _).trans <| .trans (forall_congr' fun p => .trans (.of_eq (congrArg (_ ∈ Submodule.span R ·) ?_))
    (iff _ ⟨_, γ.pos i, units_eq mov _⟩ b big (v · p) fun q => (Problem.mem_sol.1 (m q trivial)).1 p)) ?_
  · exact image_sections
  · simp only [SetLike.mem_coe, kept, Submodule.mem_iInf, LinearMap.mem_eqLocus, times_scalar, funext_iff, times_apply]; exact ⟨fun h _ _ _ => h .., fun h _ _ _ => h ..⟩

theorem Has.generic (h : Has E s a γ y) (room : Roomy X a) (k : ∀ n > 0, E.Summand (n • s) c) (l : a ≤ c) {W : Problem S F α} (cyc : γ.IsCycle (stretch (s ·) W))
    (reg : ∀ b ≥ d, γ.defectAt s W b = 0) (big : d + (S.width + 2) * (c + 2) ≤ b) :
    E.generic s γ W b = Λ.chi (unitLineBundle Y s γ b * y * γ.cl Y (stretch (s ·) W)) / S.vol (s ·) := by
  obtain ⟨B, has, eq⟩ := h.exists_subbundle mov pos room k l
  rw [eq W b (by nlinarith), has.dim_eq pos cyc reg big]

end GaussianVarieties.Fibre.Generic
