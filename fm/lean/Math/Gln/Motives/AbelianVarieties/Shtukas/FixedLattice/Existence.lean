import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.FrobeniusWeightBound

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Filter Module Fibre Shtuka

variable {I : Index} {R M M' Q κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [Free R M] [Module.Finite R M]
  [AddCommGroup M'] [Module R M'] [Free R M'] [Module.Finite R M'] [AddCommGroup Q] [Module R Q] [Fintype κ]

theorem int_of_null {m : I → ℤ} (h : I.Moderate fun i => m i) (k : I.Null R fun i => (m i : R)) : ∀ᶠ i in I.𝒰, m i = 0 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨n, hn⟩ := I.exists_powSize R (le_max_right (a + 1) 0)
  filter_upwards [k n hn.modulus, hn.gt_of_sizeLE h (by simp)] with i ⟨y, e⟩ lt
  have := (Adic.toZMod_eq_zero (n i) (m i : R)).2 ⟨y, e.symm⟩
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  exact Int.eq_zero_of_abs_lt_dvd this (by exact_mod_cast lt)

theorem not_null {m : I → ℤ} {a : ℝ} (h : I.IntSize m a) : ¬ I.Null R fun i => (m i : R) := fun k =>
  let ⟨_, a, b⟩ := (h.int_ne.and (int_of_null h.int_sizeLE.moderate k)).exists; a b

theorem intSize_prod {ι : Type} {m : ι → I → ℤ} (h : ∀ j, I.IntSize (m j) 0) (s : Finset ι) :
    I.IntSize (fun i => ∏ j ∈ s, m j i) 0 := by
  induction s using Finset.cons_induction with
  | empty => exact Index.intSize_const one_ne_zero
  | cons j s _ ih => simpa only [Finset.prod_cons, add_zero] using (h j).int_mul ih

variable [StateTheory] [ElementFunctorNoiseTheory] {W : HeightedPlaceSystem} {φ : W.Fibre I} {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'}

theorem isBasis_comp {ι : Type} [Fintype ι] {g : I → M →ₗ[R] Q} {x : ι → I → M} {τ} (h : φ.IsBasis Y g x τ) (e : κ ≃ ι) :
    φ.IsBasis Y g (fun j => x (e j)) fun j => τ (e j) where
  spans T := have s := h.spans T
    { mem _ := s.mem _
      vec _ := s.vec _
      stable := s.stable
      independent m a b j := by
        simpa using s.independent (fun j => m (e.symm j)) (fun _ => a _) (by simpa [← e.sum_comp] using b) (e j)
      span a b c := let ⟨c, u, v⟩ := s.span a b c; ⟨fun j => c (e j), fun _ => u _, by rw [← v, ← e.sum_comp]⟩
      direct {_ c} a b := funext fun j => by
        simpa using congrFun (s.direct (c := fun j => c (e.symm j)) (fun _ => a _) (by simpa [← e.sum_comp] using b)) (e j) }
  inverse := let ⟨m, a, c, u, v, w⟩ := h.inverse
    ⟨m, a, fun j => c (e j), u, by rwa [e.sum_comp], w.mono fun i w => ⟨fun y k => by rw [← w.1 y k, ← e.sum_comp],
      fun j => ⟨(w.2 _).1, fun k ne => (w.2 _).2 _ (e.injective.ne ne)⟩⟩⟩
  coords a b := let ⟨d, u, p, q, r, s⟩ := h.coords a b
    ⟨d, fun j => u (e j), p, q, fun _ => r _, by simpa only [← e.sum_comp] using s⟩

theorem coord_sum {c : κ → M →ₗ[R] R} {x : κ → M} {m : R} (h : ∀ j, c j (x j) = m ∧ ∀ k ≠ j, c j (x k) = 0) (u : κ → R) (j : κ) :
    c j (∑ k, u k • x k) = u j * m := by
  rw [map_sum, Fintype.sum_eq_single j fun k ne => by simp [(h j).2 k ne], map_smul, (h j).1, smul_eq_mul]

theorem factor {g : I → M →ₗ[R] Q} {x : κ → I → M} {τ : κ → ℝ} {f : I → M' →ₗ[R] M} {a : ℝ} (l : φ.IsLattice Y)
    (l' : φ.IsLattice Y') (h : φ.IsBasis Y g x τ) (b : φ.Bdd Y' Y f a) (z : ∀ᶠ i in I.𝒰, ∀ z, g i (f i z) = 0) :
    ∃ (m : I → ℤ) (l : κ → I → M' →ₗ[R] R), I.IntSize m 0 ∧ (∀ j, φ.Bdd Y' (fun _ => W.β R) (l j) (a - τ j)) ∧
      ∀ᶠ i in I.𝒰, ∀ z, m i • f i z = ∑ j, l j i z • x j i := by
  classical
  obtain ⟨m, _, c, hm, -, e⟩ := h.inverse
  have β := isLattice_β (φ := φ) R
  choose d u hd hu eu using fun j => l'.exists_bdd_of_div β (f := fun i => c j i ∘ₗ f i) (a := a - τ j) hm one_pos fun y hy => by
    obtain ⟨w, hw, k⟩ := (h.spans _).span le_rfl (b.mem l' l hy) (by
      rw [act_act, act_congr (f' := fun _ => 0) (z.mono fun _ e => by ext; exact e _), act_zero])
    refine ⟨w j, by simpa only [add_sub_assoc] using hw j, ?_⟩
    rw [← act_act, ← k, map_sum, Fintype.sum_eq_single j fun k ne => by
      rw [act_act, act_congr (f' := fun _ => 0) (e.mono fun i e => by ext; simp [(e.2 j).2 k ne]), act_zero], act_act,
      Fibre.smul_def]
    exact DFunLike.congr_fun (act_congr (e.mono fun i e => by ext; simp [(e.2 j).1])) _
  have pr := intSize_prod fun j => (hd j).intSize_pow
  refine ⟨_, _, pr .univ, fun j => ((hu j).zsmul l' β (pr (Finset.univ.erase j)).int_sizeLE).mono (by simp), ?_⟩
  filter_upwards [e, z, hm.int_ne, eventually_all.2 eu] with i e z ne eu y
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff R]
  refine fun L => Adic.regular ne ?_
  rw [← zsmul_eq_mul, ← map_zsmul, smul_sub, smul_comm, ← e.1 _ (z y), Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun j _ => ?_, map_zero]
  have k : (Adic.L R : ℤ) ^ d j i • c j i (f i y) = m i • u j i y := LinearMap.congr_fun (eu j) y
  rw [← smul_assoc, ← smul_assoc, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, k, LinearMap.smul_apply,
    smul_comm (m i), sub_self]

variable [HeightAverageLaws] [W.HasShtukas] [W.HasLang] {O : Type} [Ring O] [Algebra R O] [Free R Q] [Module.Finite R Q]

theorem fixed {V : I → GalRep R O} {tr} {g : I → O →ₗ[R] Q} {v σ ω} {P P' : I → O →ₗ[R] O} {m : I → ℤ} {b c c' : ℝ}
    (sm : Shtuka.Small V tr) (an : Anchored W V v σ ω) (st : Still W V ω) (rk : Fintype.card κ + finrank R Q = finrank R O)
    (sj : ∀ᶠ i in I.𝒰, Function.Surjective (g i)) (cm : ∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (v i).frob) z)
    (hm : I.IntSize m b) (e₁ : ∀ᶠ i in I.𝒰, ∀ z, g i (P i z) = 0) (e₂ : ∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → P i (P' i z) = m i • z)
    (bd : (W.fibre I ω 0).Bdd (Z W V 1) (Z W V 1) (fun i => (V i).conj (σ i) ∘ₗ P i ∘ₗ (V i).conj (σ i)⁻¹) c)
    (bd' : (W.fibre I ω 0).Bdd (Z W V 1) (Z W V 1) (fun i => (V i).conj (σ i) ∘ₗ P' i ∘ₗ (V i).conj (σ i)⁻¹) c') :
    ∃ (x : κ → I → O) (τ : κ → ℝ), Fixed W V v g x τ ∧ ∀ j, τ j ≤ c := by
  have := sm.free; have := sm.finite
  have l := (HeightedPlaceSystem.HasShtukas.zFacts (W := W) sm).lattice (s := 1) 0 (fun _ => one_pos) (anchored_good an)
  let G i := g i ∘ₗ (V i).conj (σ i)⁻¹
  set A := fun i => (V i).conj (σ i) ∘ₗ P i ∘ₗ (V i).conj (σ i)⁻¹
  set A' := fun i => (V i).conj (σ i) ∘ₗ P' i ∘ₗ (V i).conj (σ i)⁻¹
  have sj' {σ ω} (an : Anchored W V v σ ω) : ∀ᶠ i in I.𝒰, Function.Surjective (g i ∘ₗ (V i).conj (σ i)⁻¹) :=
    (sj.and an.mem).mono fun i e => e.1.comp ((V i).conjEquiv (inv_mem e.2)).surjective
  have k₁ : ∀ᶠ i in I.𝒰, ∀ z, G i (A i z) = 0 := (e₁.and an.mem).mono fun i e z => by
    simp only [G, A, LinearMap.comp_apply, (V i).conj_inv_conj e.2, e.1]
  have k₂ : ∀ᶠ i in I.𝒰, ∀ z, G i z = 0 → A i (A' i z) = m i • z := (e₂.and an.mem).mono fun i e z k => by
    simp only [A, A', LinearMap.comp_apply, (V i).conj_inv_conj e.2, e.1 _ k, map_zsmul, (V i).conj_conj_inv e.2]
  let f i := m i • LinearMap.id - A i ∘ₗ A' i
  obtain ⟨a, a0, bf⟩ : ∃ a ≥ 0, (W.fibre I ω 0).Bdd (Z W V 1) (Z W V 1) f a := ⟨_, le_max_of_le_left hm.int_nonneg,
    ((l.smul m b hm.int_sizeLE).mono (le_max_left _ _)).sub ((bd.comp bd' l l l).mono (le_max_right _ _))⟩
  obtain ⟨h, fh⟩ := I.skolem (α := fun _ => Q →ₗ[R] O) (P := fun i h => f i = h ∘ₗ G i) (by
    filter_upwards [sj' an, k₂] with i s k
    obtain ⟨u, e⟩ := projective_lifting_property (G i) .id s
    refine ⟨f i ∘ₗ u, LinearMap.ext fun z => sub_eq_zero.1 ((map_sub (f i) _ _).symm.trans (sub_eq_zero.2 (k _ ?_).symm))⟩
    exact (map_sub ..).trans (sub_eq_zero.2 (LinearMap.congr_fun e _).symm))
  have gf : ∀ᶠ i in I.𝒰, m i • G i = G i ∘ₗ f i := k₁.mono fun i k => LinearMap.ext fun z => by
    simp only [f, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, k, LinearMap.smul_apply, map_zsmul, LinearMap.id_apply,
      sub_zero]
  have cl : (W.fibre I ω 0).Closed (Z W V 1) G := ⟨O, _, _, ‹_›, ‹_›, _, f, a, l, bf,
    ⟨h, Index.Null.zero.congr (fh.mono fun _ e => (sub_eq_zero.2 e).symm)⟩,
    G, m, b, hm, Index.Null.zero.congr (gf.mono fun _ e => (sub_eq_zero.2 e).symm)⟩
  obtain ⟨T, st, T0, big⟩ := (st.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (finrank R Q * a)))).exists
  obtain ⟨k, x, τ, le, mem, hτ, vol, sp⟩ := HeightedPlaceSystem.HasLang.lang sm an sj cm T0 cl ((eventually_atTop.1 st).imp
      fun _ st n t ν a le b c s d e => by
    refine AddSubgroup.ext fun y => and_congr_left fun z => st ν le n t a b c s d
      ((e.and (anchored_frob an)).mono fun _ e => e.2.1 ▸ e.1) y (sub_eq_zero.1 ?_)
    have := hom_eq_zero_of_ker (g := fun i => Res.map (n i) ((V i).conj (W.frob (ω i))) - .id _) ?_ z
    · rwa [hom_sub, hom_id] at this
    filter_upwards [sj' an, cm, anchored_frob an, an.mem] with i sj cm ⟨_, fm, fe⟩ σm y k
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨w, k⟩ := (mem_mults R Q).1 ((Submodule.Quotient.mk_eq_zero _).1 k)
    obtain ⟨w, rfl⟩ := sj w
    rw [show (mults R O (n i)).mkQ y = (mults R O (n i)).mkQ (y - (Adic.L R : R) ^ n i • w) from
      (Submodule.Quotient.eq _).2 ⟨w, by simp⟩]
    refine sub_eq_zero.2 (congrArg Submodule.Quotient.mk (((V i).conj_eq_self fm).2 ?_))
    have := (cm ((V i).conj (σ i)⁻¹ (y - (Adic.L R : R) ^ n i • w)) (by
      rw [map_sub, map_sub, map_smul, map_smul]; exact sub_eq_zero.2 k.symm)).map ((V i).conjEquiv σm)
    rwa [GalRep.conjEquiv_apply, GalRep.conjEquiv_apply, (V i).conj_conj_inv σm, ← fe] at this)
  have hk : k + finrank R Q = finrank R O := le.antisymm <| not_lt.1 fun lt => by
    have u := (l.inside T).hdim_map_add_hdim_inf_ker l bf
    have w := ((l.inside T).map l bf).hdim_le_finrank_mul_of_le_range h (τ := T + a) (by linarith)
      (by rintro _ ⟨y, k, rfl⟩; exact bf.mem l l k) (by rintro _ ⟨y, -, rfl⟩; exact ⟨Fibre.act _ G y, by rw [act_congr fh, act_act]⟩)
    have z := ((l.inside T).inf_ker l bf).hatDimension_mono ((l.inside T).inf_closed cl) <| inf_le_inf_left _ fun y (k : _ = _) =>
      ElementFunctorNoiseTheory.eq_zero hm (by rw [← act_zsmul, act_congr gf, ← act_act, k, map_zero])
    rw [l.balls.hdim T0.le] at u
    have s : 0 ≤ ∑ j, τ j := Finset.sum_nonneg fun j _ => (hτ j).1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at vol
    replace z := z.trans vol.ge
    have : (k + finrank R Q + 1 : ℝ) ≤ finrank R O := by exact_mod_cast lt
    nlinarith
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin k) := ⟨Fintype.equivFinOfCardEq (by omega)⟩
  have fx : Fixed W V v g (fun j => x (e j)) fun j => τ (e j) := ⟨fun _ => mem _, fun _ => (hτ _).1, fun an hΔ =>
    isBasis_comp (HeightedPlaceSystem.HasLang.isBasis ((HeightedPlaceSystem.HasShtukas.zFacts sm).lattice _ (fun _ => one_pos) (anchored_good an))
      (sj' an) (sp _ _ _ an hΔ) (fun j => (hτ j).2) hk) e⟩
  refine ⟨_, _, fx, fun j => not_lt.1 fun lt => ?_⟩
  have B := fx.basis (Δ := 0) an (Index.SizeLE.zero 0)
  obtain ⟨m₀, u, h₀, bu, eu⟩ := factor l l B bd k₁
  obtain ⟨m₁, _, co, h₁, -, ec⟩ := B.inverse
  refine not_null (R := R) ((h₀.int_mul hm).int_mul h₁) (((((bu j).null l (isLattice_β R) (by linarith)).apply
    fun i => A' i ((V i).conj (σ i) (x (e j) i))).zsmul m₁).congr ?_)
  filter_upwards [eu, ec, k₂, (B.spans 0).mem j] with i eu ec k z
  have := congrArg (co j i) (eu (A' i ((V i).conj (σ i) (x (e j) i))))
  rw [coord_sum ec.2, k _ z, map_zsmul, map_zsmul, (ec.2 j).1] at this
  rw [zsmul_eq_mul', ← this]; simp [mul_assoc]

end ShtukaTheory.Speed
