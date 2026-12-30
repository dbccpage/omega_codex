import Gln.GaussianModel.Ramanujan.Lifting.FlatQuotient
import Gln.GaussianModel.Ramanujan.Lifting.LiftingFunctor
import Gln.GaussianModel.Ramanujan.Sheaf.RayOfDegrees

noncomputable section

open CategoryTheory in
theorem RamanujanBound.Lift.Presents.exists_equiv {k : Type} [CommRing k] {P : Variety k} {A D : Type} [SmallCategory A] [Preadditive A] [SmallCategory D]
    [Preadditive D] {R : Type} [Ring R] {U : A ⥤ ModuleCat.{0} R} {V : D ⥤ ModuleCat.{0} R} [U.Additive] [V.Additive] {M : P.Sheaf A} {E : P.Sheaf D}
    {u : M.mod U ⟶ E.mod V} {g : P.G} (p : Presents u ⊥ g) (op : ∀ r m, u (M.op U r m) = E.op V r (u m)) :
    ∃ e : U.obj (M.obj g) ≃ₗ[R] V.obj (E.obj g), ∀ m, E.of V g (e m) = u (M.of U g m) := by
  choose f e using fun m => (E.mem_deg V).1 (u.map_mem (M.of_mem (a := g) U m))
  let l : U.obj (M.obj g) →ₗ[R] V.obj (E.obj g) := ⟨⟨f, fun _ _ => E.of_injective V g (by simp only [map_add, e])⟩,
    fun r m => E.of_injective V g ((e _).trans (by rw [← M.op_of U, op, ← e]; exact E.op_of V r _))⟩
  refine ⟨.ofBijective l ⟨(injective_iff_map_eq_zero _).2 fun m (z : f m = 0) => ?_, fun n => ?_⟩, e⟩
  · exact (M.of_eq_zero U).1 ((p.ker _ (M.of_mem U m)).1 (by rw [← e, z, map_zero]))
  · obtain ⟨m, d, z⟩ := p.onto _ (E.of_mem V n)
    obtain ⟨m, rfl⟩ := (M.mem_deg U).1 d
    exact ⟨m, E.of_injective V g ((e m).trans z)⟩

namespace RamanujanBound.Lift.Sections.Lifted
open CategoryTheory Limits Variety TensorProduct Finset Filter
open scoped PowerSeries LaurentSeries

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {P : Variety k} {𝒜 : P.Alg} {τ : Set 𝒜.B} {S : Sections k 𝒜.deg τ} {C : ℕ → LenCat k} {D : LenCat k⸨X⸩}
  (𝓣 : S.Lifted C D) {M N Q : GrMod 𝒜.deg (Fam C)} {g h : P.G} {w : ℝ}

theorem short_kernel {u : N ⟶ Q} (e : ∀ δ ∈ S.Δ, Epi (u.app δ)) (b : S.lattice N) (c : S.lattice Q) :
    S.lattice (kernel u) ∧ Short (𝓣.T.map (kernel.ι u)) (𝓣.T.map u) :=
  have s : ShortOn S.Δ (kernel.ι u) u :=
    ⟨kernel.condition u, fun δ m => ⟨inferInstance, Exact.map ⟨_, ShortComplex.exact_kernel u⟩ (GrMod.eval _ _ δ), e δ m⟩⟩
  have a : S.lattice (kernel u) := ⟨_, isLattice₁ s (b.choose_spec.torsion.of_mono (kernel.ι u)) b.choose_spec c.choose_spec⟩
  ⟨a, 𝓣.short s a b c⟩

theorem coker {f : M ⟶ N} {u : N ⟶ Q} (z : f ≫ u = 0) (e : ∀ δ ∈ S.Δ, Epi (u.app δ) ∧ Exact (f.app δ) (u.app δ)) (a : S.lattice M)
    (b : S.lattice N) (c : S.lattice Q) : Epi (𝓣.T.map u) ∧ Exact (𝓣.T.map f) (𝓣.T.map u) := by
  obtain ⟨l, s⟩ := 𝓣.short_kernel (fun δ m => (e δ m).1) b c
  obtain ⟨f, rfl⟩ : ∃ f', f' ≫ kernel.ι u = f := ⟨_, kernel.lift_ι _ _ z⟩
  have := (𝓣.short_kernel (u := f) (fun δ m => epi_iff_elementMap.2 fun y => ?_) a l).2.epi
  · exact ⟨s.epi, by simpa using (exact_congr (𝓣.T.map f) (𝟙 _)).2 s.exact⟩
  · refine ((exact_iff_elementMap.1 (e δ m).2 (el ((kernel.ι u).app δ) y)).1 ?_).imp fun x h =>
      el_injective_of_mono (f := (kernel.ι u).app δ) inferInstance ((elementMap_comp₃ ..).symm.trans h)
    rw [← elementMap_comp₃, ← GrMod.comp_app, kernel.condition]; exact elementMap_zero₂ _

theorem divisible (l : S.lattice M) {c : k⟦X⟧} (n : c ≠ 0) : Function.Surjective (𝓣.T.map (c • 𝟙 M)) := by
  obtain ⟨W, e, -, smul⟩ := 𝓣.iso l.choose_spec
  have : Epi (algebraMap k⟦X⟧ k⸨X⸩ c • 𝟙 W) := (epi_iff_rank _).2 (by rw [rank_smul (IsFractionRing.to_map_eq_zero_iff.not.2 n), rank_id])
  exact (ModuleCat.epi_iff_surjective _).1 (epi_of_epi_fac (smul c).symm)

theorem _root_.RamanujanBound.Lift.Fam.flat_retract {A B : Fam C} {i : A ⟶ B} {r : B ⟶ A} (e : i ≫ r = 𝟙 _) (b : Fam.Flat B) : Fam.Flat A := by
  have ri (x) : el r (el i x) = x := by rw [← elementMap_comp₃, e]; simp [el]
  have sub (x) : el (𝟙 B - r ≫ i) x = x - el i (el r x) := by simp [el]
  refine Fam.flat_coker (f := r ≫ i) (g := 𝟙 B - r ≫ i) (p := r) (exact_iff_elementMap.2 fun y => ?_) (exact_iff_elementMap.2 fun y => ?_) (epi_of_epi_fac e) b b b
  · simp only [sub, elementMap_comp₃, sub_eq_zero]; exact ⟨fun h => ⟨y, h.symm⟩, by rintro ⟨x, rfl⟩; rw [ri]⟩
  · simp only [sub]; exact ⟨fun h => ⟨y, by rw [h, map_zero, sub_zero]⟩, by rintro ⟨x, rfl⟩; rw [map_sub, ri, sub_self]⟩

theorem _root_.RamanujanBound.Lift.Torsion.twist (t : Torsion τ M) (g : P.G) : Torsion τ (M.twist g) := fun n U x m => (t n U x m).mono fun _ e _ _ => e ..

abbrev mod (M : GrMod 𝒜.deg (Fam C)) : P.Mod := (twists M).mod 𝓣.T

abbrev _root_.RamanujanBound.Lift.twistsMap (f : M ⟶ N) : twists M ⟶ twists N :=
  ⟨fun g => (GrMod.twistF _ _ g).map f, fun _ _ _ => GrMod.hom_ext fun _ => f.comm ..⟩

abbrev map (f : M ⟶ N) : 𝓣.mod M ⟶ 𝓣.mod N := GrMod.modMap 𝓣.T (twistsMap f)

theorem map_comp (f : M ⟶ N) (u : N ⟶ Q) (m) : 𝓣.map (f ≫ u) m = 𝓣.map u (𝓣.map f m) :=
  congr($(GrMod.modMap_comp 𝓣.T (twistsMap f) (twistsMap u)) m)

theorem map_id (m) : 𝓣.map (𝟙 M) m = m := congr($(GrMod.modMap_id (E := twists M) 𝓣.T) m)
theorem map_add' (f u : M ⟶ N) (m) : 𝓣.map (f + u) m = 𝓣.map f m + 𝓣.map u m := congr($(GrMod.modMap_add 𝓣.T (twistsMap f) (twistsMap u)) m)

theorem tail {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → P.Form} {p m : ℕ}
    (lat : ∀ T : Finset σ, p ≤ #T → S.lattice (M.twist (g + ∑ i ∈ T, (s i).deg)))
    (H : ∀ δ ∈ S.box, ∀ n (U : Tors (C n)), Thin U → Tail s (δ + g) (red M U).el p m) : Tail s g (𝓣.mod M) p m := by
  have l (j) : S.lattice (koszul (twists M) s g (p + j)) := lattice_sum fun T => lat T (by simp [T.2])
  have z (j) := koszulD_comp (twists M) s g (p + j)
  rw [← zero_add g]
  refine (realises 𝓣.T (twists M)).resolves_iff.1 (𝓣.resolves ⟨m, _, fun j => koszulD (twists M) s g (p + j)⟩ l z fun δ b => ?_)
  have f (j) := (l j).choose_spec.flat δ (S.box_le b)
  have r (n) (U : Tors (C n)) (t : Thin U) := (Realises.resolves_iff (U := GrMod.eval 𝒜.deg _ δ ⋙ Fam.val U ⋙ FreydMitchellEmbedding _) (E := twists M)
    ⟨fun a => (red M U).of (FreydMitchellEmbedding _) (δ + a), fun _ => GrMod.of_injective .., (red M U).mem_deg _, fun {a b _} h =>
      (red M U).of_act (a := δ + a) (b := δ + b) _ (by simpa)⟩).2 (H δ b n U t)
  refine ⟨Fam.mono_of_thin (f 0) (f 1) fun n U t => (FreydMitchellEmbedding _).mono_of_mono_map (r n U t).1, fun j l => ?_⟩
  have z := GrMod.congr_app (z j) δ
  exact Fam.exact_of_thin (f j) (f (j + 1)) (f (j + 2)) z fun n U t =>
    ⟨((ShortComplex.mk _ _ z).map (Fam.val U)).zero, (FreydMitchellEmbedding _).reflects_exact_of_faithful _ ((r n U t).2 j l).2⟩

theorem good (hh : P.Polarises h) (lat : ∀ j : ℕ, S.lattice (M.twist (g + j • h)))
    (H : ∀ j : ℕ, ∀ δ ∈ S.box, ∀ n (U : Tors (C n)), Thin U → (red M U).el.Good (δ + (g + j • h))) : (𝓣.mod M).Good g := by
  obtain ⟨r, gen, ne⟩ := (hh.ample.generated.and (eventually_ne_atTop 0)).exists
  obtain ⟨_, s, e⟩ : ∃ (n : ℕ) (s : P.System (Fin n)), s.deg = r • h := gen.exists_forms.imp fun _ ⟨s, m, i⟩ => ⟨⟨_, s, m, i⟩, rfl⟩
  refine ((Mod.regular_iff s (e ▸ hh.nsmul ne)).2 fun j p => ?_).good
  have d (T : Finset _) : g + j • s.deg + ∑ i ∈ T, (s.form i).deg = g + ((j + #T) * r) • h := by simp only [System.form_deg, sum_const, e]; module
  have t := 𝓣.tail (M := M) (s := s.form) (g := g + j • s.deg) (p := 0) (m := p) (fun T _ => d T ▸ lat _) fun δ b n U t =>
    have x (p) : (red M U).el.KoszulExact s.form p (δ + (g + j • s.deg)) :=
      Mod.koszulExact_of_good s.irr_le fun T _ => by rw [add_assoc, d]; exact H _ δ b n U t
    ⟨fun c hc z => ((x 0).cases hc z).resolve_right (by simp), fun _ _ => x _⟩
  obtain _ | p := p
  · exact fun c hc z => ⟨0, by simp [t.1 c hc z]⟩
  · simpa using t.2 p

theorem _root_.RamanujanBound.Lift.tail_iff {σ : Type} [Fintype σ] [LinearOrder σ] {s : σ → P.Form} {M : P.Mod} {m : ℕ} (hs : P.NoZero s)
    (H : ∀ T : Finset σ, T.Nonempty → M.Good (g + ∑ j ∈ T, (s j).deg)) : Tail s g M 1 m ↔ ∀ i < m + 1, (M.H i).deg g = ⊥ := by
  rw [Nat.forall_lt_succ_left]
  exact and_congr (Mod.H_zero_eq_bot_iff hs H).symm (forall₂_congr fun j _ => by rw [Mod.H_succ_eq_bot_iff hs H, add_comm 1])

theorem eventually_good (hh : P.Polarises h) (lat : ∀ᶠ g in far h, S.lattice (M.twist g))
    (good : ∀ᶠ g in far h, ∀ δ ∈ S.box, ∀ n (U : Tors (C n)), Thin U → (red M U).el.Good (δ + g)) : ∀ᶠ g in far h, (𝓣.mod M).Good g :=
  ((far_ray lat).and (far_ray good)).mono fun _ p => 𝓣.good hh p.1 p.2

theorem H_eq_bot (hh : P.Polarises h) {d : ℕ} (lat : ∀ᶠ g in far h, S.lattice (M.twist g))
    (good : ∀ᶠ g in far h, ∀ δ ∈ S.box, ∀ n (U : Tors (C n)), Thin U → (red M U).el.Good (δ + g))
    (H : ∀ δ ∈ S.box, ∀ n (U : Tors (C n)), Thin U → ∀ i < d, ((red M U).el.H i).deg (δ + g) = ⊥) : ∀ i < d, ((𝓣.mod M).H i).deg g = ⊥ := by
  obtain _ | d := d
  · simp
  obtain ⟨r, gen, ray⟩ := (hh.ample.generated.and (eventually_far.1 (far_ray (lat.and (good.and (𝓣.eventually_good hh lat good)))) g)).exists
  obtain ⟨_, s, e⟩ : ∃ (n : ℕ) (s : P.System (Fin n)), s.deg = r • h := gen.exists_forms.imp fun _ ⟨s, m, i⟩ => ⟨⟨_, s, m, i⟩, rfl⟩
  have x (T : Finset _) (n : T.Nonempty) : g + ∑ i ∈ T, (s.form i).deg = g + r • h + ((#T - 1) * r) • h := by
    obtain ⟨j, c⟩ := Nat.exists_eq_add_of_le' n.card_pos
    simp only [System.form_deg, sum_const, e, c, Nat.add_sub_cancel]; module
  refine (tail_iff (s := s.form) (M := 𝓣.mod M) (g := g) (m := d) s.irr_le fun T n => ?_).1 (𝓣.tail (fun T n => ?_) fun δ b n U t =>
    (tail_iff (s := s.form) (M := (red M U).el) (g := δ + g) (m := d) s.irr_le fun T ne => ?_).2 (H δ b n U t))
  · rw [x T n]; exact (ray _).2.2
  · rw [x T (card_pos.1 n)]; exact (ray _).1
  · rw [add_assoc, x T ne]; exact (ray _).2.1 δ b n U t

structure Sat (M : GrMod 𝒜.deg (Fam C)) (E : P.Sheaf D) where
  hom : 𝓣.mod M ⟶ E.el
  iso : P.IsoOn .univ hom.hom
  saturated : P.SaturatedOn .univ E.el
  op (r m) : hom ((twists M).op 𝓣.T r m) = E.op _ r (hom m)

variable [P.Projective]

theorem exists_sat (hh : P.Polarises h) (lat : ∀ᶠ g in far h, S.lattice (M.twist g)) (good : ∀ᶠ g in far h, (𝓣.mod M).Good g) :
    ∃ E : P.Sheaf D, E.IsRegular ∧ Nonempty (𝓣.Sat M E) := by
  obtain ⟨n, r⟩ := (eventually_far.1 (far_ray good) 0).exists
  obtain ⟨E, u, reg, sat, -, iso, op⟩ := GrMod.exists_of_ray ((twists M).op 𝓣.T) hh r <| (eventually_far.1 lat (0 + n • h)).mono fun n ⟨_, l⟩ => by
    obtain ⟨W, e, -⟩ := 𝓣.iso l
    refine ⟨W, ((twists M).of 𝓣.T _).comp e.toLinearEquiv.toAddMonoidHom, (GrMod.of_injective ..).comp e.toLinearEquiv.injective,
      Set.ext fun m => .trans ?_ (GrMod.mem_deg ..).symm, fun r w => ?_⟩
    · exact (e.toLinearEquiv.surjective.exists (p := fun n => (twists M).of 𝓣.T _ n = m)).symm
    · exact (congrArg ((twists M).of 𝓣.T _) (e.toLinearEquiv.map_smul r w)).trans (GrMod.op_of ..).symm
  exact ⟨E, reg, u, iso, sat, op⟩

namespace Sat
variable {𝓣} {E F : P.Sheaf D} (u : 𝓣.Sat M E) (v : 𝓣.Sat N F)

theorem exists_hom (f : M ⟶ N) : ∃ f' : E ⟶ F, ∀ m, f'.el (u.hom m) = v.hom (𝓣.map f m) := by
  obtain ⟨x, e⟩ := v.saturated.exists_hom u.iso (𝓣.map f ≫ v.hom)
  replace e (m) : x (u.hom m) = v.hom (𝓣.map f m) := e m
  refine ⟨GrMod.ofElementMap x fun r => LinearMap.congr_fun (v.saturated.hom_ext (u := (E.op _ r ≫ x).hom) (v := (x ≫ F.op _ r).hom) u.iso.surj fun m => ?_),
    by simpa only [GrMod.Hom.el, GrMod.modMap_ofEl]⟩
  simp only [Mod.hom_comp, LinearMap.comp_apply, ← u.op, e, ← v.op, GrMod.modMap_op]

include v in
theorem hom_ext {f f' : E ⟶ F} (e : ∀ m, f.el (u.hom m) = f'.el (u.hom m)) : f = f' :=
  GrMod.hom_ext_el (LinearMap.congr_fun (v.saturated.hom_ext u.iso.surj e))

theorem presents (good : (𝓣.mod M).Good g) : E.el.Good g ∧ Presents u.hom ⊥ g := by
  have e : E.el.Good g := GrMod.good_of_saturated u.saturated fun i => (GrMod.H_eq_bot_iff_of_isoOn u.iso _).1 (good.higher i)
  obtain ⟨i, s⟩ := good.bijOn_hom e u.iso
  exact ⟨e, s, fun m d => ⟨i m d, by simp +contextual⟩⟩

theorem exists_equiv (p : Presents u.hom ⊥ g) :
    ∃ e : 𝓣.T.obj (M.twist g) ≃ₗ[FreydMitchellRing D] (FreydMitchellEmbedding D).obj (E.obj g), ∀ m, E.of _ g (e m) = u.hom ((twists M).of 𝓣.T g m) := by
  exact p.exists_equiv u.op

theorem rank_eq (p : Presents u.hom ⊥ g) (l : S.IsLattice (N.twist g) w) {r : M ⟶ N} {i : N ⟶ M} (ir : i ≫ r = 𝟙 _) {f : E ⟶ E}
    (hf : ∀ m, f.el (u.hom m) = u.hom (𝓣.map (r ≫ i) m)) : rank (f.app g) = w := by
  obtain ⟨W, j, rfl, -⟩ := 𝓣.iso l
  obtain ⟨e, he⟩ := u.exists_equiv p
  let G := GrMod.twistF 𝒜.deg _ g ⋙ 𝓣.T
  obtain ⟨a, ha⟩ := (FreydMitchellEmbedding D).map_surjective (e.toModuleIso.inv ≫ G.map r ≫ j.inv)
  obtain ⟨b, hb⟩ := (FreydMitchellEmbedding D).map_surjective (j.hom ≫ G.map i ≫ e.toModuleIso.hom)
  have ba : b ≫ a = 𝟙 _ := (FreydMitchellEmbedding D).map_injective (by
    simp only [(FreydMitchellEmbedding D).map_comp, ha, hb, Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp_assoc, ir]; simp)
  have := mono_of_mono_fac ba
  have := epi_of_epi_fac ba
  refine rank_eq_len a b ((FreydMitchellEmbedding D).map_injective ?_)
  simp only [(FreydMitchellEmbedding D).map_comp, ha, hb, Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp_assoc, Iso.inv_comp_eq]
  ext m
  refine E.of_injective _ g ((he _).trans (.trans ?_ (GrMod.modMap_of _ f (e m))))
  rw [he, hf]; exact congrArg u.hom.hom (GrMod.modMap_of 𝓣.T (twistsMap (r ≫ i)) m).symm

theorem len_eq (p : Presents u.hom ⊥ g) (l : S.IsLattice (M.twist g) w) : len (E.obj g) = w :=
  (rank_id _).symm.trans (u.rank_eq (f := 𝟙 E) p l (Category.id_comp (𝟙 M)) fun m => by rw [Category.id_comp, map_id]; simp)

theorem act_eq (u : 𝓣.Sat M E) (hh : P.Ample h) (lat : ∀ᶠ g in far h, S.lattice (M.twist g)) (p : ∀ᶠ g in far h, Presents u.hom ⊥ g) {x y : P.A}
    {c : k⟦X⟧} (hx : x ∈ P.deg g) (hy : y ∈ P.deg g) (e : ∀ a b, (under M).act a b x = c • (under M).act a b y) (a b : P.G) :
    E.act a b x = algebraMap k⟦X⟧ k⸨X⸩ c • E.act a b y := by
  obtain rfl | n := eq_or_ne g (b - a); swap
  · rw [E.act_of_ne hx (mt eq_sub_iff_add_eq.2 n), E.act_of_ne hy (mt eq_sub_iff_add_eq.2 n), smul_zero]
  let d : E.el →ₗ[P.A] E.el := x • .id - y • (algebraMap k⟦X⟧ k⸨X⸩ c • 𝟙 E).el.hom
  have dz (m) : d m = 0 := u.saturated.eq_zero fun z _ => by
    refine (mem_of_far hh (S := ⊤) (T := d.ker) (m := m) ?_ z trivial).imp fun _ => .imp_right fun z => (map_smul ..).symm.trans z
    filter_upwards [lat, p] with g ⟨_, l⟩ p m hm _
    obtain ⟨W, j, -, hj⟩ := 𝓣.iso l
    obtain ⟨i, hi⟩ := u.exists_equiv p
    obtain ⟨f, hf⟩ := (FreydMitchellEmbedding D).map_surjective (j.hom ≫ i.toModuleIso.hom)
    obtain ⟨m, rfl⟩ := (E.mem_deg _).1 hm
    obtain ⟨m, rfl⟩ := i.surjective m
    have : i.toModuleIso.hom ≫ (FreydMitchellEmbedding D).map (algebraMap k⟦X⟧ k⸨X⸩ c • 𝟙 (E.obj g)) = 𝓣.T.map (c • 𝟙 _) ≫ i.toModuleIso.hom := by
      rw [← cancel_epi j.hom, ← reassoc_of% hj, ← reassoc_of% hf, ← hf, ← Functor.map_comp, ← Functor.map_comp]; simp
    have : (algebraMap k⟦X⟧ k⸨X⸩ c • 𝟙 E).el (E.of _ g (i m)) = E.of _ g (i (𝓣.T.map (c • 𝟙 _) m)) :=
      (GrMod.modMap_of ..).trans (congrArg (E.of _ g) congr($this m))
    refine sub_eq_zero.2 (Eq.trans (a := x • E.of _ g (i m)) ?_ (congrArg (y • ·) this.symm))
    simp only [hi, ← map_smul, (twists M).smul_of _ hx rfl, (twists M).smul_of _ hy rfl]
    rw [show (twists M).act g (b - a + g) x = (c • 𝟙 _) ≫ (twists M).act g _ y from GrMod.hom_ext fun _ => (e ..).trans (by simp), 𝓣.T.map_comp]; rfl
  rw [show algebraMap k⟦X⟧ k⸨X⸩ c • E.act a b y = (algebraMap k⟦X⟧ k⸨X⸩ c • 𝟙 E).app a ≫ E.act a b y by simp]
  refine GrMod.obj_ext fun m => ?_
  rw [(FreydMitchellEmbedding D).map_comp, ModuleCat.comp_apply, E.of_act _ hx, E.of_act _ hy, ← GrMod.modMap_of]
  exact sub_eq_zero.1 (dz _)

end Sat

end RamanujanBound.Lift.Sections.Lifted
