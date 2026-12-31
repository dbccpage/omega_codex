import Gln.Reciprocity.FontaineMazur.Local.Towers.JointGroup
import Gln.Reciprocity.FontaineMazur.Local.Towers.Sheets
import Gln.Reciprocity.FontaineMazur.Character.TraceIsCharacter

noncomputable section

open MeasureTheory Filter Topology Function FontaineMazurTheory.Monodromy FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} (σ : PadicAlgCl ℓ →+* ℂ)

structure Characters {J : Type} [Group J] [CompactGroup J] (b : J →* Gal(Ω/ℚ)) (bad : Finset ℕ) (law : ℕ → Measure J) where
  ι : Type
  [fintype : Fintype ι]
  H : ι → Subgroup Gal(Ω/ℚ)
  w : ι → ℕ
  τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ
  g : ι → J → ℂ
  arithmetic : ∀ m, IsArithmetic bad (H m) (w m) (τ m)
  continuous : ∀ m, Continuous (g m)
  isTrace : ∀ m, IsTrace ((H m).comap b) (g m)
  one : ∀ m, g m 1 = σ (τ m 1)
  eq : ∀ p, p.Prime → p ∉ bad → ∀ᵐ x ∂law p, ∀ m (κ : J) (i : ℕ),
    g m (κ⁻¹ * x ^ i * κ) = σ (τ m (b (κ⁻¹ * x ^ i * κ))) / (√p : ℝ) ^ (i * w m)

namespace Characters

attribute [instance] fintype

theorem weight_eq {H H' w w'} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsArithmetic bad H w τ) (h' : IsArithmetic bad H' w' τ)
    (ne : τ 1 ≠ 0) : w = w' := by
  have a := h.restrict (T := H ⊓ H') inf_le_left (h.isOpen.inter h'.isOpen) (le_inf h.inertia_le h'.inertia_le)
  have := a.finiteIndex
  let := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H ⊓ H')
  refine a.induce.weight_unique (h'.restrict inf_le_right a.isOpen a.inertia_le).induce.toIsPureTrace ?_
  simp [ind, finsum_eq_sum_of_fintype, res, ne]

theorem conj_pow' {A : Type} [Group A] (κ x : A) (i : ℕ) : (κ⁻¹ * x * κ) ^ i = κ⁻¹ * x ^ i * κ := by
  simpa using conj_pow (i := i) (a := κ⁻¹) (b := x)

variable {Q : Type} [Group Q] [Finite Q] {q : Gal(Ω/ℚ) →* Q}

theorem exists_isList {κ : Type} [Finite κ] (ell : ℓ ∈ bad) (onto : Surjective q) (isOpen : IsOpen (q.ker : Set Gal(Ω/ℚ)))
    (inertia : inertiaOutside Ω bad ≤ q.ker) {S : κ → Subgroup Q} {w : κ → ℕ} {τ : κ → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (ar : ∀ m, IsArithmetic bad ((S m).comap q) (w m) (τ m)) :
    ∃ W, IsList bad q W {τ' | ∃ m, IsIrreducibleTrace ((S m).comap q) (τ m) ∧ ∃ γ, τ' = fun g => τ m (γ⁻¹ * g * γ)} ∧
      ∀ m, IsIrreducibleTrace ((S m).comap q) (τ m) → W (τ m) = w m := by
  obtain ⟨W, hW⟩ : ∃ W : _ → ℕ, ∀ {H w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}, IsArithmetic bad H w τ → τ 1 ≠ 0 → W τ = w :=
    ⟨fun τ => Classical.epsilon fun w => ∃ H, IsArithmetic bad H w τ, fun {H w τ} h ne =>
      weight_eq (Classical.epsilon_spec (p := fun w => ∃ H, IsArithmetic bad H w τ) ⟨w, H, h⟩).choose_spec h ne⟩
  have conj {m} (irr : IsIrreducibleTrace ((S m).comap q) (τ m)) γ : W (fun g => τ m (γ⁻¹ * g * γ)) = w m :=
    hW ((ar m).conjugate γ) (by simpa using irr.one_ne_zero)
  refine ⟨W, ⟨ell, onto, isOpen, inertia, ?_, ?_, ?_, ?_⟩, fun m irr => hW (ar m) irr.one_ne_zero⟩
  · choose x hx using onto
    refine (Set.finite_range fun (c : κ × Q) g => τ c.1 ((x c.2)⁻¹ * g * x c.2)).subset ?_
    rintro _ ⟨m, -, γ, rfl⟩
    refine ⟨(m, q γ), funext fun g => ?_⟩
    rw [← (ar m).isTrace.conj (γ⁻¹ * x (q γ)) (by simp [hx]) (γ⁻¹ * g * γ)]
    simp [mul_assoc]
  · rintro _ ⟨m, irr, γ, rfl⟩
    rw [conj irr]
    refine ⟨_, ?_, (ar m).conjugate γ, by simpa only [inv_inv] using irr.conjugate γ⁻¹⟩
    exact fun g hg => Subgroup.mem_comap.2 (by simp [MonoidHom.mem_ker.1 hg])
  · rintro _ ⟨m, irr, γ, rfl⟩ γ'
    exact ⟨m, irr, γ' * γ, by simp [mul_assoc]⟩
  · rintro _ ⟨m, irr, γ, rfl⟩ γ'
    rw [conj irr, ← conj irr (γ' * γ)]
    simp [mul_assoc]

variable [IsAlgClosed Ω]

variable {σ} in
theorem exists_realisation {W list} {Λ : DepthSpace} {G : Ground Λ} {V : Places Λ} {K J : Type} [Group K] [CompactGroup K] [Group J]
    [CompactGroup J] {F : Frobenius V.primes K} {π f} {a : J →* K} {b F'} (h : IsList bad q W list) (ne : list.Nonempty)
    (R : ReadsList σ bad W list G F π f) (j : IsJoint bad F π a b F') :
    ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (r : K →* H) (R' : Realisation H bad q), Continuous r ∧
      (∀ x, R'.π (r (a x)) = q (b x)) ∧ (∀ p, p.Prime → p ∉ bad → ∀ᵐ x ∂F'.law p, R'.Over p (r (a x)) (b x)) ∧
      ∀ τ ∈ list, ∃ f', R'.Realises σ (W τ) τ f' ∧ (∀ k, f' (r k) = f τ k) ∧ FiniteDimensional ℂ (translates f') ∧
        Module.finrank ℂ (translates f') ≤ Module.finrank (PadicAlgCl ℓ) (translates τ) := by
  obtain ⟨H, _, _, law, π', f', r, cont, iff, eq, c⟩ := R.exists_quotient_isCover h ne
  have comm x : π' (r (a x)) = q (b x) := (iff _ _).2 (j.commutes x _ h.inertia_le)
  refine ⟨H, _, _, r, ⟨π', law, fun p k φ => IsGoodFrobenius bad p φ ∧ π' k = q φ ∧
    ∀ τ ∈ list, ∀ i : ℕ, f' τ (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * W τ),
    h.onto, c.onto, c.isOpen, c.hasCurve, ?_, ?_, ?_, c.frobenius⟩, cont, comm, fun p hp good => ?_,
    fun τ m => ⟨f' τ, ⟨c.continuous τ m, fun ov => ov.2.2 τ m⟩, eq τ m, c.finite τ m, c.finrank_le τ m⟩⟩
  · exact fun ov => ov.1
  · exact fun ov => ov.2.1
  · rintro p k φ κ γ ⟨good, map, value⟩ e
    refine ⟨good.conj γ, by simp [map, e], fun τ m i => ?_⟩
    rw [conj_pow', conj_pow', ← c.conj τ m κ γ e, value _ (h.conj_mem τ m γ), h.weight_conj τ m]
  obtain ⟨U, -, hU, same⟩ := h.exists_level hp good
  filter_upwards [j.ae_isFrobenius hp, j.ae_left good (h.finite.eventually_all.2 fun τ m => ae_all_iff.2 fun i =>
    R.exact p hp good (R.separates_all h hp good) τ m i U hU)] with x fr value
  refine ⟨⟨hp, good, fr⟩, comm x, fun τ m i => ?_⟩
  obtain ⟨φ, hφ, image, e⟩ := value τ m i
  rw [← map_pow, eq τ m, e, same φ (b x) hφ ⟨hp, good, fr⟩ (image.symm.trans (j.commutes x U hU)) τ m]

theorem exists_list {ι : Type} [Finite ι] {H : ι → Subgroup Gal(Ω/ℚ)} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (h : ∀ i, IsArithmetic bad (H i) (w i) (τ i)) {i₀} (irr₀ : IsIrreducibleTrace (H i₀) (τ i₀)) :
    ∃ (bad' : Finset ℕ) (Q : Type) (_ : Group Q) (_ : Finite Q) (q : Gal(Ω/ℚ) →* Q) (W : _) (list : _), bad ⊆ bad' ∧ IsList bad' q W list ∧
      ∀ {Λ : DepthSpace} {G : Ground Λ} {V : Places Λ} {K J : Type} [Group K] [CompactGroup K] [Group J] [CompactGroup J]
        {F : Frobenius V.primes K} {π f} {a : J →* K} {b F'}, ReadsList σ bad' W list G F π f → IsJoint bad' F π a b F' →
        ∃ M : Characters σ b bad' F'.law, (∀ i, ∃ m, M.H m = H i ∧ M.w m = w i ∧ M.τ m = τ i) ∧ (∀ x, a x = 1 → ∀ m, M.g m x = M.g m 1) ∧
          ∀ x, b x = 1 → (∀ m κ, M.g m (κ⁻¹ * x * κ) = M.g m 1) → x = 1 := by
  obtain ⟨Q, _, _, q, onto, isOpen, small⟩ : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : Gal(Ω/ℚ) →* Q),
      Surjective q ∧ IsOpen (q.ker : Set Gal(Ω/ℚ)) ∧ ∀ g ∈ q.ker, ∀ i, IsNeat (eigenvalues (τ i) g) ∧ g ∈ H i := by
    obtain ⟨U, hU, isOpen, one⟩ := eventually_nhds_iff.1 (eventually_all.2 fun i =>
      (h i).eventually_isNeat_eigenvalues.and ((h i).isOpen.eventually_mem (H i).one_mem))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
    refine ⟨_, _, inferInstance, _, QuotientGroup.mk'_surjective N.toSubgroup, ?_⟩
    rw [QuotientGroup.ker_mk']
    exact ⟨N.isOpen, fun g hg => hU g (hN hg)⟩
  obtain ⟨S₀, rfl⟩ : ∃ S : ι → Subgroup Q, (fun i => (S i).comap q) = H :=
    ⟨fun i => (H i).map q, funext fun i => Subgroup.comap_map_eq_self fun g hg => (small g hg i).2⟩
  obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  have index := finiteIndex_comap_finite q
  obtain ⟨κ, _, i, S, τ', le, sum, all⟩ : ∃ (κ : Type) (_ : Fintype κ) (i : κ → ι) (S : κ → Subgroup Q) (τ' : κ → _), (∀ m, S m ≤ S₀ (i m)) ∧
      (∀ m, IsSummand ((S m).comap q) (τ' m) (res ((S m).comap q) (τ (i m)))) ∧
      ∀ k, ∀ T ≤ S₀ k, ∀ t, IsSummand (T.comap q) t (res (T.comap q) (τ k)) → ∃ m, i m = k ∧ S m = T ∧ τ' m = t := by
    have fin i (S : Subgroup Q) := (finite_summands (H := S.comap q) (res (S.comap q) (τ i))).to_subtype
    exact ⟨Σ i, Σ S : {S // S ≤ S₀ i}, {t | IsSummand (S.1.comap q) t (res (S.1.comap q) (τ i))}, .ofFinite _, (·.1), (·.2.1), (·.2.2),
      (·.2.1.2), (·.2.2.2), fun k T le t s => ⟨⟨k, ⟨T, le⟩, t, s⟩, rfl, rfl, rfl⟩⟩
  have ar m : IsArithmetic bad' ((S m).comap q) (w (i m)) (τ' m) :=
    (((h _).mono sub).restrict (Subgroup.comap_mono (le m)) (Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) isOpen)
      (inertia.trans (Subgroup.ker_le_comap ..))).of_isSummand (sum m)
  have self k := all k _ le_rfl (τ k) <| by
    convert (h k).isTrace.isSummand
    exact funext fun g => Set.indicator_apply_eq_self.2 ((h k).isTrace.zero g)
  obtain ⟨W, hl, hW⟩ := exists_isList (sub (h i₀).ell_mem) onto isOpen inertia ar
  refine ⟨bad', Q, _, ‹_›, q, W, _, sub, hl, fun {Λ G V K J _ _ _ _ F π f a b F'} R j => ?_⟩
  obtain ⟨L, _, _, r, R', cont, comm, ae, real⟩ := exists_realisation hl
    ((self i₀).elim fun m ⟨_, e, e'⟩ => ⟨_, m, by rwa [e, e'], 1, rfl⟩) R j
  replace real m irr := hW m irr ▸ real (τ' m) ⟨m, irr, 1, by simp⟩
  have block k (T : Subgroup Q) l t s (irr : IsIrreducibleTrace (T.comap q) t) : ∃ f, R'.Realises σ (w k) t f ∧ ∃ r, IsBlock volume (T.comap R'.π) r f :=
    (all k T l t s).elim fun m => by
      rintro ⟨rfl, rfl, rfl⟩
      exact (real m irr).imp fun f hf => ⟨hf.1, hf.1.isBlock (ar m) irr hf.2.2.1 hf.2.2.2⟩
  choose g hg tr using fun m => Realisation.exists_isTrace (h (i m)).isTrace (fun g hg => (small g hg _).1) (block _) (le m) (sum m)
  refine ⟨⟨κ, _, _, τ', fun m x => g m (r (a x)), ar, fun m => (hg m).continuous.comp (cont.comp j.continuous_left), fun m => ?_,
    fun m => by simpa using (hg m).one, fun p hp good => (ae p hp good).mono fun x ov m c n => ?_⟩,
    fun k => (self k).imp fun m ⟨x, y, z⟩ => ⟨congrArg (Subgroup.comap q) y, congrArg w x, z⟩, fun x e m => by simp [e], fun x one fixed => ?_⟩
  · rw [show ((S m).comap q).comap b = ((S m).comap R'.π).comap (r.comp a) from SetLike.ext fun x => by simp [comm]]
    exact (tr m).comp _
  · simpa only [conj_pow', map_mul, map_inv, map_pow] using (hg m).eq (R'.over_conj ov (comm c)) n
  refine (map_eq_one_iff _ j.embedding.injective).1 (Prod.ext (R.eq_one hl (fun U le => (j.commutes x U le).trans (by rw [one]; rfl)) ?_) one)
  rintro _ ⟨m, irr, γ, rfl⟩
  obtain ⟨c, rfl⟩ := j.onto_right γ
  obtain ⟨f', hf, e, -⟩ := real m irr
  obtain rfl := (hg m).unique hf fun _ => rfl
  simp only [R.conj hl (τ := τ' m) ⟨m, irr, 1, by simp⟩ (j.commutes c hl.level inertia), ← e]
  simpa using fixed m c

end Characters

end FontaineMazurTheory.Local
