import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.PrincipleBLemmas

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix
open SiegelFamily (sym siegel)

namespace PrincipleBLemmas
variable {g : ℕ}

theorem sharp_tors (hLef : LefschetzLevelFourInjective) {τ : sym g} (hτ : τ ∈ siegel g) : Sharp (tors τ) := by
  intro a b
  refine (hLef g τ hτ _ _).trans (forall_congr' fun i => exists_congr fun k => ?_)
  rw [← Rat.cast_inj (α := ℝ)]
  simp [vec]

theorem finiteIndex_of_finite {G X : Type} [Group G] (H : Subgroup G) (f : G → X) (hf : (Set.range f).Finite)
    (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.FiniteIndex := by
  have := hf.to_subtype
  have : Finite (G ⧸ H) := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out, _, rfl⟩ : Set.range f)) fun q q' e => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (h _ _ (congrArg Subtype.val e))
  exact Subgroup.finiteIndex_of_finite_quotient

noncomputable def comm (D : Datum g) (S : Set (Mx g ℚ_[2])) : Subgroup D.Γ :=
  (Subgroup.comap (((Int.castRingHom ℚ_[2]).mapMatrix.toMonoidHom.comp ((Submonoid.subtype _).comp D.Γ.subtype)).toHomUnits)
    { carrier := {u | ∀ m ∈ S, Commute u.1 m}
      one_mem' := fun _ _ => .one_left _
      mul_mem' := fun a b m hm => (a m hm).mul_left (b m hm)
      inv_mem' := fun a m hm => (a m hm).units_inv_left })

theorem mem_comm {D : Datum g} {S : Set (Mx g ℚ_[2])} {γ : D.Γ} : γ ∈ comm D S ↔ ∀ m ∈ S, Commute (intMat ℚ_[2] γ.1.1) m := Iff.rfl

variable {D : Datum g} (F : Fld D) (Ω : Type) [Field Ω] [Algebra F.L Ω] [Algebra ℂ Ω] [IsScalarTower ℂ F.L Ω]

noncomputable def gens : Finset Ω := F.s.map ⟨algebraMap F.L Ω, (algebraMap F.L Ω).injective⟩

omit [Algebra ℂ Ω] [IsScalarTower ℂ F.L Ω] in
theorem mem_gens {x : Ω} : x ∈ (gens F Ω : Set Ω) ↔ ∃ a ∈ F.s, algebraMap F.L Ω a = x := Finset.mem_map

def pts (a : DyadicVector g) (c : Fin g → Fin 4) : Ω := algebraMap F.L Ω (F.Q a c)

theorem exists_base : ∃ f : Algebra.adjoin ℂ (F.s : Set F.L) →+* Algebra.adjoin ℂ (gens F Ω : Set Ω),
    ∀ a, (f a : Ω) = algebraMap F.L Ω a := by
  have le : Algebra.adjoin ℂ (F.s : Set F.L) ≤ (Algebra.adjoin ℂ (gens F Ω : Set Ω)).comap (IsScalarTower.toAlgHom ℂ F.L Ω) :=
    Algebra.adjoin_le fun a ha => Algebra.subset_adjoin ((mem_gens F Ω).2 ⟨a, ha, rfl⟩)
  exact ⟨(algebraMap F.L Ω).restrict _ _ fun a ha => le ha, fun _ => rfl⟩

theorem integral {x : F.L} (hx : x ∈ F.R) : algebraMap F.L Ω x ∈ intCl ℂ (gens F Ω) := by
  obtain ⟨f, hf⟩ := exists_base F Ω
  exact (F.integral x hx).map_of_comp_eq f (algebraMap F.L Ω) (RingHom.ext hf)

theorem special [IsAlgClosed Ω] (hSpec : StSpec) : ∃ (φ : intCl ℂ (gens F Ω) →ₐ[ℂ] ℂ) (k : ℂ), k ≠ 0 ∧
    ∀ a c, φ ⟨pts F Ω a c, integral F Ω (F.Q a c).2⟩ = k * tors D.τ₀ a c := by
  obtain ⟨ev, k, hk, h⟩ := F.special
  let e := F.R.equivMapOfInjective (IsScalarTower.toAlgHom ℂ F.L Ω) (algebraMap F.L Ω).injective
  obtain ⟨φ, hφ⟩ := (hSpec ℂ Ω (gens F Ω)).2.1 (F.R.map (IsScalarTower.toAlgHom ℂ F.L Ω))
    (by rintro _ ⟨x, hx, rfl⟩; exact integral F Ω hx) (ev.comp e.symm) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := (mem_gens F Ω).1 hx
      exact ⟨a, F.sub a ha, rfl⟩
  refine ⟨φ, k, hk, fun a c => ?_⟩
  exact (DFunLike.congr_fun hφ (e (F.Q a c))).trans ((congrArg ev (e.symm_apply_apply _)).trans (h a c))

variable {F Ω} in
theorem acts_special (hLef : LefschetzLevelFourInjective) {φ : intCl ℂ (gens F Ω) →ₐ[ℂ] ℂ} {k : ℂ} (hk : k ≠ 0)
    (hφ : ∀ a c, φ ⟨pts F Ω a c, integral F Ω (F.Q a c).2⟩ = k * tors D.τ₀ a c) {σ : RingAut ℂ} {σ' : RingAut Ω} (h : Lifts φ σ σ')
    {u} (hu : Acts (pts F Ω) σ' u) : Acts (tors D.τ₀) σ u := by
  intro a b hab
  have s (a) : Same (tors D.τ₀ a) (tors D.τ₀ a) := (sharp_tors hLef D.mem a a).2 fun _ => ⟨0, by simp⟩
  have hk' : σ k ≠ 0 := by simpa using hk
  choose y h1 h2 using fun c => h.comm ⟨pts F Ω a c, integral F Ω (F.Q a c).2⟩
  refine (smul_iff hk' hk).1 (of_cross (smul_ne_zero hk' ((map_iff σ).2 (s a)).1) (smul_ne_zero hk (s b).1) fun i j => ?_)
  have e : y i * ⟨pts F Ω b j, integral F Ω (F.Q b j).2⟩ = y j * ⟨pts F Ω b i, integral F Ω (F.Q b i).2⟩ := by
    apply Subtype.ext
    show (y i).1 * pts F Ω b j = (y j).1 * pts F Ω b i
    rw [h1, h1]
    exact cross (hu a b hab) i j
  have := congrArg φ e
  rw [map_mul, map_mul, h2, h2, hφ, hφ, hφ, hφ, map_mul, map_mul] at this
  exact this

variable [IsAlgClosure F.L Ω]

theorem algebraic (x : Ω) : IsAlgebraic (Algebra.adjoin ℂ (gens F Ω : Set Ω)) x := by
  obtain ⟨f, hf⟩ := exists_base F Ω
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (F.s : Set F.L)) F.L := ⟨fld_algebraic F⟩
  have := Algebra.IsAlgebraic.trans (Algebra.adjoin ℂ (F.s : Set F.L)) F.L Ω
  refine (this.isAlgebraic x).ringHom_of_comp_eq f (RingHom.id Ω) (fun a b e => Subtype.ext ((algebraMap F.L Ω).injective ?_))
    (RingHom.ext hf)
  rw [← hf, ← hf, e]

theorem general (hIso : StIso) (hLef : LefschetzLevelFourInjective) (hN : Normal) :
    Sharp (pts F Ω) ∧ ∃ c : Finset Ω, ∀ σ ∈ fix (c : Set Ω), ∃ u, Acts (pts F Ω) σ u := by
  have := IsAlgClosure.isAlgClosed F.L (K := Ω)
  obtain ⟨τ, hτ, ev, k, hk, h, inj⟩ := F.general
  let S := Subring.closure (Set.range (Function.uncurry F.Q))
  have : Countable S := by
    have e : S = (MvPolynomial.eval₂Hom (Int.castRingHom F.R) (Function.uncurry F.Q)).range := by
      refine le_antisymm (Subring.closure_le.2 ?_) ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨MvPolynomial.X x, MvPolynomial.eval₂Hom_X' _ _ _⟩
      · rintro _ ⟨p, rfl⟩
        induction p using MvPolynomial.induction_on with
        | C a => rw [MvPolynomial.eval₂Hom_C]; exact intCast_mem S a
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p x hp => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact mul_mem hp (Subring.subset_closure ⟨x, rfl⟩)
    rw [e]
    exact (RingHom.rangeRestrict_surjective _).countable
  obtain ⟨Φ, hΦ⟩ := hIso.1 Ω (gens F Ω) S ((algebraMap F.L Ω).comp (F.R.val.toRingHom.comp S.subtype)) (ev.toRingHom.comp S.subtype)
    (algebraic F Ω) ((algebraMap F.L Ω).injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    fun a b e => Subtype.ext (inj a.2 b.2 e)
  have e (a) : Φ ∘ pts F Ω a = k • tors τ a := funext fun c =>
    (hΦ ⟨F.Q a c, Subring.subset_closure ⟨(a, c), rfl⟩⟩).trans (h a c)
  refine ⟨fun a b => ?_, ?_⟩
  · rw [← map_iff Φ, e, e, smul_iff hk hk]
    exact sharp_tors hLef hτ a b
  · obtain ⟨c, hc⟩ := hN g τ hτ
    refine ⟨c.map Φ.symm.toEquiv.toEmbedding, fun σ hσ => ?_⟩
    obtain ⟨u, hu⟩ := hc (Φ.symm.trans (σ.trans Φ)) ((mem_fixingSubgroup_iff _).2 fun y hy => by
      have : σ (Φ.symm y) = Φ.symm y := (mem_fixingSubgroup_iff _).1 hσ _ (Finset.mem_map.2 ⟨y, hy, rfl⟩)
      show Φ (σ (Φ.symm y)) = y
      rw [this, Φ.apply_symm_apply])
    refine ⟨u, fun a b hab => ?_⟩
    have e' : Φ ∘ σ ∘ pts F Ω a = Φ (σ (Φ.symm k)) • ((Φ.symm.trans (σ.trans Φ)) ∘ tors τ a) := funext fun c => by
      have : pts F Ω a c = Φ.symm (k * tors τ a c) := Φ.eq_symm_apply.2 (congrFun (e a) c)
      simp [this]
    rw [← map_iff Φ, e, e', smul_iff (by simpa using hk) hk]
    exact hu a b hab

variable {F Ω} in
theorem normalises (hPinnedActionLeadingPart : StActs) (hLimit : StLimit) (hs : Sharp (pts F Ω)) {σ : RingAut ℂ} {σ' : RingAut Ω}
    (h2 : ∀ x, σ' (algebraMap ℂ Ω x) = algebraMap ℂ Ω (σ x)) {u} (hu : Acts (pts F Ω) σ' u) :
    (comm D ((fun f => up u⁻¹ * rat ℚ_[2] f * up u) '' D.𝒜)).FiniteIndex := by
  classical
  obtain ⟨⟨G, ρ, hρ⟩, a2, a3⟩ := hPinnedActionLeadingPart g Ω _ _ hs
  obtain ⟨t, ht⟩ := hLimit g D F
  have s (a) : Same (pts F Ω a) (pts F Ω a) := (hs a a).2 fun _ => ⟨0, by simp⟩
  choose ε hε using fun γ : D.Γ => show ∃ ε : RingAut Ω, ∀ x, ε (algebraMap F.L Ω x) = algebraMap F.L Ω (F.act γ x) from
    ⟨IsAlgClosure.equivOfEquiv Ω Ω (F.act γ).toRingEquiv, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _⟩
  have const {γ} {ε : RingAut Ω} (hε : ∀ x, ε (algebraMap F.L Ω x) = algebraMap F.L Ω (F.act γ x)) (c : ℂ) :
      ε (algebraMap ℂ Ω c) = algebraMap ℂ Ω c := by
    rw [IsScalarTower.algebraMap_apply ℂ F.L Ω, hε, AlgEquiv.commutes]
  have key (γ : D.Γ) (ε : RingAut Ω) (hε : ∀ x, ε (algebraMap F.L Ω x) = algebraMap F.L Ω (F.act γ x))
      (hf : ∀ x ∈ t, ε (σ'.symm (algebraMap F.L Ω x)) = σ'.symm (algebraMap F.L Ω x)) :
      γ ∈ comm D ((fun f => up u⁻¹ * rat ℚ_[2] f * up u) '' D.𝒜) := by
    obtain ⟨v, hv, ev⟩ := a2 ε γ.1 fun j a => by
      have : ε ∘ pts F Ω (j, a) = pts F Ω (j, γ.1.1 *ᵥ a) := funext fun c => (hε _).trans (congrArg _ (F.move γ j a c))
      rw [this]; exact s _
    have hδ : Acts (pts F Ω) (σ' * ε * σ'⁻¹) (u * v * u⁻¹) := by
      obtain ⟨m, rfl⟩ := (hρ _ _).1 hu
      obtain ⟨m', rfl⟩ := (hρ _ _).1 hv
      refine (hρ _ _).2 ⟨mul_mem (mul_mem m m') (inv_mem m), ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; rfl
    have lim := ht Ω ((σ' * ε * σ'⁻¹ : RingAut Ω).toRingHom.comp (algebraMap F.L Ω)) (fun z => by
      show σ' (ε (σ'.symm (algebraMap F.L Ω (algebraMap ℂ F.L z)))) = _
      rw [← IsScalarTower.algebraMap_apply, ← σ.apply_symm_apply z, ← h2, σ'.symm_apply_apply, const hε]) fun x hx => by
      show σ' (ε (σ'.symm (algebraMap F.L Ω x))) = _
      rw [hf x hx, σ'.apply_symm_apply]
    rw [mem_comm]
    rintro _ ⟨f, hf, rfl⟩
    have c := a3 _ _ f hδ fun j w => by
      obtain ⟨γ', h⟩ := lim ((w ×ˢ Finset.univ).image fun x => (F.Q (j, x.1) x.2 : F.L))
      refine ⟨γ'.1.1, γ'.2.2 f hf, fun a ha => ?_⟩
      have : (σ' * ε * σ'⁻¹ : RingAut Ω) ∘ pts F Ω (j, a) = pts F Ω (j, γ'.1.1 *ᵥ a) := funext fun c =>
        (h _ (Finset.mem_image.2 ⟨(a, c), by simpa using ha, rfl⟩)).trans (congrArg _ (F.move γ' j a c))
      rw [this]; exact s _
    have i : up u⁻¹ * up u = 1 := by rw [← up_mul, inv_mul_cancel, up_one]
    have := congrArg (fun m => up u⁻¹ * m * up u) c.eq
    simp only [up_mul] at this
    rw [← ev]
    show up v * (up u⁻¹ * rat ℚ_[2] f * up u) = up u⁻¹ * rat ℚ_[2] f * up u * up v
    simp only [← mul_assoc, i, one_mul] at this
    rw [mul_assoc _ (up u⁻¹) (up u), i, mul_one] at this
    simpa only [← mul_assoc] using this
  refine finiteIndex_of_finite _ (fun γ (x : t) => ε γ (σ'.symm (algebraMap F.L Ω x))) ?_ fun a b e => key _ ((ε a)⁻¹ * ε b) ?_ ?_
  · refine (Set.Finite.pi' fun x : t => finite_conj _ (algebraic F Ω (σ'.symm (algebraMap F.L Ω x)))).subset ?_
    rintro _ ⟨γ, rfl⟩ x
    refine ⟨(ε γ).toRingHom, const (hε γ), fun y hy => ?_, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_gens F Ω).1 hy
    exact (hε γ a).trans (congrArg _ (F.fixed γ a ha))
  · intro x
    show (ε a).symm (ε b _) = _
    rw [RingEquiv.symm_apply_eq, hε, hε, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
  · intro x hx
    show (ε a).symm (ε b _) = _
    rw [RingEquiv.symm_apply_eq]
    exact (congrFun e ⟨x, hx⟩).symm

end PrincipleBLemmas
open PrincipleBLemmas

theorem pb (hSys : StSys) (hFld : StFld) (hSpec : StSpec) (_ : StLarge) (hIso : StIso) (hPinnedActionLeadingPart : StActs) (hLimit : StLimit)
    (hLef : LefschetzLevelFourInjective) (hN : Normal) : DelignePrincipleBCompactBase := by
  intro g D
  obtain ⟨S⟩ := hSys g D
  obtain ⟨F⟩ := hFld g D S
  let Ω := AlgebraicClosure F.L
  obtain ⟨hs, c, hc⟩ := general F Ω hIso hLef hN
  obtain ⟨φ, k, hk, hφ⟩ := special F Ω hSpec
  obtain ⟨H, hH, h⟩ := (hSpec ℂ Ω (gens F Ω)).2.2 φ c (fix (c : Set Ω)) (fun x _ => algebraic F Ω x) (by simp)
  refine ⟨H, hH, fun σ hσ u hu => ?_⟩
  obtain ⟨σ', hσ', hl⟩ := h σ hσ
  obtain ⟨v, hv⟩ := hc σ' hσ'
  obtain ⟨G, ρ, hρ⟩ := (hPinnedActionLeadingPart g ℂ _ _ (sharp_tors hLef D.mem)).1
  obtain rfl : u = v := by
    obtain ⟨_, rfl⟩ := (hρ _ _).1 hu
    exact ((hρ _ _).1 (acts_special hLef hk hφ hl hv)).2
  exact ⟨_, normalises hPinnedActionLeadingPart hLimit hs hl.const hv, fun f hf γ hγ => mem_comm.1 hγ _ ⟨f, hf, rfl⟩⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
