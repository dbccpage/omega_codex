import Gln.GaussianModel.Ramanujan.Pairing.Main

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function TensorProduct Pairing Variety Filter

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M M' : GrMod 𝒜 (ModuleCat.{0} R)} {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {Z : Set X.Point}
  {N : ℕ} {J : Ideal X.A}

theorem flatAlong_of_keeps (h : ∀ ⦃U V W : X.Mod⦄ (f : U ⟶ V) (g : V ⟶ W), Injective f → Exact f g → Surjective g → X.FlatOn Zᶜ W → 𝔸.Keeps B f.hom) :
    𝔸.FlatAlong Z := fun M _ U V _ f g i e s _ w z hz => by
  let b := Module.Free.chooseBasis B (Tot M)
  let p j := ((b.coord j).restrictScalars X.A).rTensor U
  let q j := (LinearMap.toSpanSingleton B _ (b j)).restrictScalars X.A
  have sum z : ∀ᶠ S in atTop, ∑ j ∈ S, (q j).rTensor U (p j z) = z := by
    induction z with
    | add _ _ u v => filter_upwards [u, v] with S u v; simp only [map_add, Finset.sum_add_distrib, u, v]
    | tmul t u =>
      filter_upwards [eventually_ge_atTop (b.repr t).support] with S l
      exact (sum_tmul ..).symm.trans (congrArg (· ⊗ₜ u) (((b.repr t).sum_of_support_subset l (fun j a => a • b j) (by simp)).symm.trans (b.linearCombination_repr t)))
  obtain ⟨S, eq⟩ := (sum z).exists
  rw [← eq]
  refine Finset.sum_induction _ _ (fun _ _ => .add) .zero fun j _ => (h f g i e s w _ ?_).map _ (rTensor_smul (q j) fun x y => mul_smul x y (b j))
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hz, map_zero]

theorem Base.acyclic_of_points (β : 𝔸.Base X) (h : ∀ x ∈ Z, X.FlatOn {x} (Tot M) ∨ ∃ a ∈ x.ideal, Bijective fun t : Tot M => a • t) :
    𝔸.acyclic R Z N M := fun U _ _ f g i e s _ w z hz => by
  have smul (a : X.A) t : β.el M U (a • t) = a • β.el M U t := by rw [← algebraMap_smul B, β.elementMap_smul, algebraMap_smul]
  have flat {x : X.Point} {S : Set X.Point} (m : x ∈ S) (h : X.InjOn S (f.hom.lTensor (Tot M))) t (z : Tot.map ((β.timesMap R f).app M) t = 0) : ∃ a ∉ x.ideal, a • t = 0 := by
    simpa [← smul] using injOn_iff.1 h x m (β.el M U t) (by rw [← β.el_timesMap_eq_lTensor, z, map_zero])
  obtain ⟨z, rfl⟩ := (β.el M U).surjective z
  refine (β.irrelevant_of_associatedPoints ((β.timesMap R f).app M) (fun x => ?_) ((β.el ..).map_eq_zero_iff.1 ((β.el_timesMap_eq_lTensor ..).trans hz))).map _ β.elementMap_smul
  by_cases m : x ∈ Z
  · refine (h x m).imp (fun h => flat (Set.mem_singleton x) (h.injOn_lTensor (.of_injective i))) fun ⟨a, m, b⟩ => ⟨a, m, fun t z => ?_⟩
    have (t : Tot M ⊗[X.A] U) : (LinearEquiv.ofBijective (LinearMap.lsmul X.A _ a) b).rTensor U t = a • t := by
      induction t with
      | add _ _ u v => simp only [map_add, smul_add, u, v]
      | tmul => rfl
    simpa [← smul, z] using this (β.el M U t)
  · exact .inl (flat (S := Zᶜ) m (w.injOn_lTensor_of_coker (g := g.hom) (.of_injective i) (.of_exact e) (.of_surjective s)))

theorem Base.flatOn_of_cosets (β : 𝔸.Base X) {W : G → X.Mod} (flat : ∀ b, X.FlatOn Z (W b)) (of : ∀ b g, M.obj (β.deg g + b) →+ W b)
    (act : ∀ b g g', ∀ x ∈ X.deg (g' - g), ∀ m, of b g' (M.act _ _ (algebraMap X.A B x) m) = x • of b g m)
    (desc : ∀ b, ∃ p : W b →ₗ[X.A] Tot M, ∀ g m, p (of b g m) = Tot.of M _ m) : X.FlatOn Z (Tot M) := by
  choose p hp using desc
  obtain ⟨ρ, inv, rep⟩ : ∃ ρ : G → G, (∀ g c, ρ (β.deg g + c) = ρ c) ∧ ∀ c, ∃ g, β.deg g + ρ c = c :=
    ⟨fun c => (c : G ⧸ β.deg.range).out, fun g c => congrArg _ (by simp), fun c =>
      let ⟨⟨_, g, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add β.deg.range c; ⟨-g, by simp [e]⟩⟩
  choose δ hδ using rep
  let ι b g : Tot M →+ DirectSum G fun b => W b := ((DirectSum.of (fun b => W b) b).comp (of b g)).comp (Tot.part M _).toAddMonoidHom
  obtain ⟨j, hj⟩ : ∃ j : Tot M →+ DirectSum G fun b => W b, ∀ c m, j (Tot.of M c m) = ι (ρ c) (δ c) (Tot.of M c m) :=
    ⟨DirectSum.toAddMonoid fun c => (ι (ρ c) (δ c)).comp (Tot.of M c).toAddMonoidHom, DirectSum.toAddMonoid_of _⟩
  have val b g (e : ρ b = b) m : j (Tot.of M (β.deg g + b) m) = DirectSum.lof X.A G (fun b => W b) b (of b g m) := by
    rw [hj, show δ (β.deg g + b) = g from β.injective (by simpa [inv, e] using hδ (β.deg g + b)), inv, e]
    simp [ι, DirectSum.lof_eq_of]
  have cases c : ∃ b g, ρ b = b ∧ β.deg g + b = c := ⟨ρ c, δ c, by rw [← inv (δ c), hδ], hδ c⟩
  refine (FlatOn.sum flat).of_retract (a := 1) { j with map_smul' x t := show j _ = x • j t from ?_ } (DirectSum.toModule X.A G _ p)
    (fun x _ => x.ideal.one_notMem) fun t => ?_
  · induction t using Tot.induction with
    | add _ _ u v => simp only [map_add, smul_add, u, v]
    | of c m =>
      obtain ⟨b, g, e, rfl⟩ := cases c
      induction x using X.O.induction with
      | add _ _ u v => simp only [map_add, add_smul, u, v]
      | mem l x h =>
        rw [← algebraMap_smul B x (Tot.of M _ m), Tot.smul_of M (b := β.deg (l + g) + b) (β.mem h) (by rw [map_add, add_assoc]), val _ _ e, val _ _ e,
          act _ _ _ _ (by simpa), map_smul]
  · induction t using Tot.induction with
    | add _ _ u v => simp only [map_add, smul_add, u, v]
    | of c m => obtain ⟨b, g, e, rfl⟩ := cases c; simp [val _ _ e, hp]

variable (𝔸) in
structure Restricts (J : Ideal X.A) (u : M ⟶ M') : Prop where
  kills : Kills J M'
  inj (i t) : Tot.map u t = 0 → ∃ n : ℕ, 𝔸.x i ^ n • t ∈ (J • ⊤ : Submodule X.A (Tot M))
  surj (i t) : ∃ (n : ℕ) (m : _), 𝔸.x i ^ n • t = Tot.map u m

variable [BigLength R]

theorem Restricts.exists_hom [X.Homog J] {u : M ⟶ M'} (h : 𝔸.Restricts J u) (β : 𝔸.Base X) (g : X.G) :
    ∃ φ : (β.times R ((X.O.quot J).twist g)).obj M ⟶ M'.twist (β.deg g), IsIso ((𝔸.of R).map φ) := by
  let e := tensorQuotEquivQuotSMul (Tot M) J
  let ψ := (J • ⊤ : Submodule X.A (Tot M)).liftQ (lin X u) (Submodule.smul_le.2 fun a m t _ => (map_smul ..).trans (h.kills a m _)) ∘ₗ e.toLinearMap
  have val t (a : X.A) : ψ (t ⊗ₜ Ideal.Quotient.mk J a) = a • Tot.map u t := by simp [ψ, e]
  obtain ⟨φ, hφ⟩ := β.exists_desc (V := X.O.quot J) ψ (fun c t => Ideal.Quotient.mk_surjective.forall.2 fun a => by simp only [val, map_smul, smul_comm a])
    (fun c t => Ideal.Quotient.mk_surjective.forall.2 fun a => by simp only [val, Tot.map_smul, smul_comm a])
    (by rintro c m b _ ⟨a, x, rfl⟩; exact (val _ a).symm ▸ Tot.smul_mem (β.mem x) ⟨_, (Tot.map_of u m).symm⟩ (add_comm ..))
  have : IsIso ((𝔸.of R).map φ) := by
    refine (isIso_of_iff φ).2 ⟨negligible_of_torsion fun i => nilp_kernel _ fun z w => ?_, negligible_of_torsion fun i => nilp_cokernel _ fun t =>
      (h.surj i t).imp fun n ⟨m, w⟩ => ⟨(β.el M _).symm (m ⊗ₜ Ideal.Quotient.mk J 1), by rw [hφ, LinearEquiv.apply_symm_apply, val, one_smul, w]⟩⟩
    obtain ⟨t, ht⟩ : ∃ t, t ⊗ₜ Ideal.Quotient.mk J 1 = β.el M _ z := (e.symm.surjective.comp (Submodule.Quotient.mk_surjective _)) _
    refine (h.inj i t (by rwa [hφ, ← ht, val, one_smul] at w)).imp fun n m => (β.el M _).map_eq_zero_iff.1 ?_
    rw [β.elementMap_smul, ← ht]
    exact e.symm.map_eq_zero_iff.2 ((Submodule.Quotient.mk_eq_zero _).2 m)
  have : IsIso ((𝔸.of R).map ((GrMod.twistF 𝒜 _ (β.deg g)).map φ)) :=
    (NatIso.isIso_map_iff (𝔸.twistOf R _) φ).1 ((𝔸.twist R _).map_isIso ((𝔸.of R).map φ))
  exact ⟨(β.nonempty_times_twist R _ g).some.hom.app M ≫ (GrMod.twistF 𝒜 _ _).map φ, by rw [Functor.map_comp]; exact IsIso.comp_isIso' inferInstance this⟩

theorem isFin_of_good (good : ∀ᶠ n : ℕ in atTop, 𝔸.Good M (n • 𝔸.h)) (fin : ∀ a, elen (M.obj a) ≠ ⊤) : isFin _ ((𝔸.of R).obj M) := by
  obtain ⟨m, good⟩ := eventually_atTop.1 good
  have hl (n : ℕ) j : ((𝔸.twist R (m • 𝔸.h)).obj ((𝔸.of R).obj M)).hl (n • 𝔸.h) j = if j = 0 then elen (M.obj ((n + m) • 𝔸.h)) else 0 := by
    rw [cohomologyLength_twist₂, ← add_smul, Large.cohomologyLength_of_good₂ (good (n + m) (by omega))]
  refine (KeepsFin.fin (F := 𝔸.twist R (-(m • 𝔸.h))) (E := (𝔸.twist R (m • 𝔸.h)).obj ((𝔸.of R).obj M)) ?_).of_iso
    ((𝔸.twistAdd R (m • 𝔸.h) _ 0 (add_neg_cancel _) ≪≫ 𝔸.twistZero R).app _)
  rw [isFin, Large.esize_eq 0 fun j l n _ => by rw [hl, ite_eq_right (abs_pos.1 l)]]
  simp only [hl, tsum_ite_eq]
  exact ENNReal.sum_lt_top.2 fun _ _ => (fin _).lt_top

variable [X.Projective] {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [C.Smooth] [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]

theorem ColouredBase₂.cls_of (t : 𝔸.ColouredBase₂ C 𝒞) (flat : 𝔸.acyclic R C.Z X.dim M) {l} (hl : C.IsClass l) {a : X.G} (ample : X.Ample a)
    (h : ∀ x ∈ C.Z, ∃ (M' : _) (u : M ⟶ M') (ε : ∀ b, 𝒞 → (M'.obj b ⟶ M'.obj b)), 𝔸.Restricts x.ideal u ∧ isFin _ ((𝔸.of R).obj M') ∧ (∀ b, SetRules (ε b)) ∧
      (∀ c s z, t.Rep x c s z → ∀ b m, z • Tot.of M' b m = s.val • Tot.of M' b (ε b c m)) ∧
      ∀ g, ∀ᶠ n : ℕ in atTop, 𝔸.Good M' (t.deg (g + n • a)) ∧ ∀ c, (erank (ε (t.deg (g + n • a)) c)).toReal = l x (x.sheaf.twist (g + n • a)) c) :
    t.Near ((𝔸.of R).obj M) ∧ ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → t.cls ((𝔸.of R).obj M) x V = l x V := by
  have p : t.setting.Presents ((HomologicalComplex.single _ (.up ℤ) 0).obj M) ((𝔸.of R).obj M) := by
    refine ⟨fun n => ?_, ⟨.refl _⟩⟩
    by_cases e : n = 0
    · have i := HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 M n e
      exact summable_acyclic i.hom i.inv 0 0 (by simp) flat flat
    · exact summable_acyclic 0 0 0 0 ((HomologicalComplex.isZero_single_obj_X _ 0 M n e).eq_of_src ..) flat flat
  have lies (x : X.Point) g : (x.sheaf.twist g).Over x :=
    ⟨inferInstanceAs (Module.Finite X.A (X.A ⧸ x.ideal)), fun _ m => Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge m)⟩
  let i (V : X.Mod) := (HomologicalComplex.singleMapHomologicalComplex (t.times R V) (.up ℤ) 0).app M
  have twist {M'} (h : isFin _ ((𝔸.of R).obj M')) b : isFin _ ((𝔸.of R).obj (M'.twist b)) := (KeepsFin.fin h).of_iso ((𝔸.twistOf R b).app M')
  have near : t.Near ((𝔸.of R).obj M) := fun x z V o => by
    have l : X.supp V ⊆ C.Z := supp_subset_zeros fun a m => Module.mem_annihilator.2 (o.kills a (z m))
    have := o.finite
    refine Mod.IsCoherentSupportedIn.induction (S := C.Z) (P := fun V => isFin _ (t.setting.tensor V _)) ⟨.of_finite, l⟩ (fun _ n => .of_isZero (t.isZero_tensor _ n))
      (fun y m g => ?_) fun _ _ _ o ⟨f, g, i, e, s⟩ => (𝔸.isTri_Q_of_short (t.short_short _ o.supp i e s)).isExt.fin₂
    obtain ⟨M', u, -, res, fin, -⟩ := h y (l m)
    obtain ⟨φ, _⟩ := res.exists_hom t.toBase g
    exact (twist fin _).of_iso ((asIso ((𝔸.of R).map φ)).symm ≪≫ (𝔸.Q R).mapIso (i _).symm ≪≫ ((t.admits (l m) (lies y g)).compute (t.colourSectionsAt (l m)) p).1.some)
  refine ⟨near, (t.isClass near).ext hl ample fun x z g => ?_⟩
  obtain ⟨M', u, ε, res, fin, rules, acts, large⟩ := h x z
  filter_upwards [large g] with n
  generalize g + n • a = g
  rintro ⟨good, rank⟩
  obtain ⟨φ, iso⟩ := res.exists_hom t.toBase g
  have kills : Kills x.ideal (M'.twist (t.deg g)) := fun a m _ => (untwistLin M' _ X).map_eq_zero_iff.1 ((map_smul ..).trans (res.kills a m _))
  have single {M : GrMod 𝒜 (ModuleCat.{0} R)} (k : Kills x.ideal M) (f : isFin _ ((𝔸.of R).obj M)) :
      𝔸.FinOn x.ideal ((HomologicalComplex.single _ (.up ℤ) 0).obj M) := ⟨fun n => by
    obtain rfl | e := eq_or_ne n 0
    · exact k
    · exact fun _ _ _ => isZero_iff_tot.1 (HomologicalComplex.isZero_single_obj_X _ 0 M n e) _, f⟩
  have e₁ := ((t.admits z (lies x g)).compute (t.colourSectionsAt z) p).2 (near x z _ (lies x g))
  have e₂ := (t.colourSectionsAt z).chi_iso (i (x.sheaf.twist g))
  have e₃ := (t.colourSectionsAt z).chi_of_isIso (single (t.kills_times (lies x g).kills M) ((twist fin _).of_iso (asIso ((𝔸.of R).map φ)).symm))
    (single kills (twist fin _)) ((HomologicalComplex.single _ (.up ℤ) 0).map φ) iso
  dsimp only [Functor.comp_obj] at e₂
  rw [← zero_add (t.deg g)] at good rank
  rw [t.cls_eq _ z (lies x g), e₁, e₂, e₃]
  refine funext fun c => .trans ((t.colourSectionsAt z).chi_single kills (good_twist.2 good) ?_ (rules _) (fun c y => ?_) c) (rank c)
  · simpa only [Large.cohomologyLength_of_good₂ good, ite_true] using Large.cohomologyLength_ne_top₂ fin (0 + t.deg g) 0
  · obtain ⟨s, b, n, rep⟩ := t.exists_rep c y z
    refine ⟨s, b, n, rep, fun m i => ⟨0, (Tot.untwist M' _).map_eq_zero_iff.1 ?_⟩⟩
    simp only [← algebraMap_smul B s.val, Tot.untwist_smul, map_sub]
    rw [Tot.untwist_of, Tot.untwist_of, acts c s b rep, algebraMap_smul, sub_self, smul_zero]

end RamanujanBound.Axes
