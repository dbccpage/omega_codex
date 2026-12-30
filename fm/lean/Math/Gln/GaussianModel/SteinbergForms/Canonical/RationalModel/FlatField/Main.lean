import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.FlatField.Folner
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FlatValuedField

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Integers Lin.Sub Filter Topology Absolute

variable {k K K' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {j : SitedFieldEmbedding k K} {C : SubField K}
  {ι : Type} [Finite ι] {A : K.Sub Unit}

theorem exists_into {S H : Set Site} (c : S.Countable) (h : H.Infinite) : ∃ g : Equiv.Perm Site, g '' S ⊆ H := by
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 c
  obtain ⟨g, e⟩ := Site.exists_extend c ((Subtype.val_injective.comp h.natEmbedding.injective).comp_injOn i)
  exact ⟨g, Set.image_subset_iff.2 fun s m => by simp [e s m]⟩

theorem imitable_adjoin (v : IsValued C) (sat : Saturated C) (u : IsTrivialValuationOn j) (i : Imitable j C) (h : Folner C A) (a : old j.range A) :
    ∃ D, Imitable j D ∧ C ⊓ old j.range ≤ D ∧ D A := by
  have le : j.range ≤ C := by rintro _ _ _ ⟨X, -, rfl⟩; exact i.mem X
  let D := ⨅ D : {D : SubField K // C ⊓ old j.range ≤ D ∧ D A}, D.1
  have l : C ⊓ old j.range ≤ D := le_iInf (·.2.1)
  refine ⟨D, ⟨fun X => l ⟨i.mem X, le_baseConstantPart ⟨X, trivial, rfl⟩⟩, fun {θ S} pos c big => ?_⟩, l, SubField.iInf_apply.2 (·.2.2)⟩
  obtain ⟨H, U, rfl, d, inf, inf'⟩ := big.exists_union_disjoint_cardinal_eq_of_infinite.imp fun H => Exists.imp fun U h => And.intro h.1 <| And.intro h.2.1 <|
    show H.Infinite ∧ U.Infinite by
      have := Set.infinite_union.1 (h.1 ▸ big)
      simpa only [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff, h.2.2, and_self, or_self] using this
  obtain ⟨cH, cU⟩ := Set.countable_union.1 c
  obtain ⟨σ, T, -, cT, -, off, on⟩ := exists_perm_fresh Set.countable_empty cH A
  have this (m : ℕ) : ∃ p X, Faithful C (1 / (m + 1)) p ∧ On H p.graph ∧ C X ∧ p.image X ≤ perm σ A ∧ rk A - 1 / (m + 1) ≤ rk X := by
    obtain ⟨g, p, X, f, i, x, l, r⟩ := h.exists_window v sat (Nat.one_div_pos_of_nat (n := m))
    obtain ⟨S, V, cS, cV, d, oA, op⟩ := i.exists_countable
    obtain ⟨τ, into⟩ := exists_into cV inf
    have o : On ((σ * g⁻¹) ⁻¹' T) (perm g A) := on_perm.1 (by simpa [← perm_mul] using on)
    obtain ⟨ρ, e, e'⟩ := Site.exists_glue₂ (cS.mono (Set.inter_subset_left (t := (σ * g⁻¹) ⁻¹' T))) cV (σ * g⁻¹) τ (d.mono_left inf_le_left)
      (off.symm.mono (Set.image_subset_iff.2 Set.inter_subset_right) into)
    refine ⟨_, perm ρ X, f.perm ρ, ?_, C.perm_mem _ x, ?_, by simpa using r⟩
    · rw [← Hom.map_graph, On.congr op e']; sites
    · grw [← Hom.map_image, l, On.congr (On.inter oA o) e]; simp [← perm_mul]
  choose p X f o x into r using this
  let W : Windows j C H := ⟨v, u, le, cH, _, p, tendsto_one_div_add_atTop_nhds_zero_nat, f, o⟩
  have full : W.full (perm σ A) := W.tendsto_of ⟨SubField.perm_mem _ _ a, by sites⟩ (tendsto_const_nhds (x := 0)) 1 fun m => by
    grw [← W.le_sec (i := m) (x m) (by simpa using into m), ← r m]; simp [W]
  have : D ≤ W.field := iInf_le_of_le ⟨W.field, fun _ _ X x => by
    obtain ⟨T, c, o⟩ := exists_on X
    exact ⟨T, c, fun g h => subset_closure (Windows.full_const (C.perm_mem _ x.1) (SubField.perm_mem _ _ x.2) (On.mono (On.image o g) (Set.image_subset_iff.2 h)))⟩,
    by simpa using Windows.mem_field full⟩ le_rfl
  obtain ⟨y⟩ := W.nonempty_imitation cU d (i.out pos cU inf').some pos
  exact ⟨y.L, y.d, y.absolute, y.val, fun f _ a => y.rk_map f ⟨this a.1, a.2⟩, fun a b => y.prod ⟨this a.1, a.2⟩ ⟨this b.1, b.2⟩, y.const, fun a => y.on_val ⟨this a.1, a.2⟩⟩

theorem imitable_iSup' {I : Type} [Nonempty I] {D : I → SubField K} (dir : Directed (· ≤ ·) D) (h : ∀ i, Imitable j (D i)) : Imitable j (⨆ i, D i) := by
  classical
  choose top le using fun s : Finset I × ℕ => dir.finset_le s.1
  let 𝒰 := Ultrafilter.of (atTop ×ˢ atTop : Filter (Finset I × ℕ))
  have t : Tendsto Prod.snd (𝒰 : Filter (Finset I × ℕ)) atTop := tendsto_snd.mono_left (Ultrafilter.of_le _)
  have : GaussianFoundations.Unbounded (𝒰 : Filter (Finset I × ℕ)) := ⟨_, t⟩
  obtain ⟨V, -⟩ := exists_valuedPow 𝒰 K one_pos
  have mem {ι : Type} [Finite ι] (X : k.Sub ι) : (⨆ i, D i) (j X) := SubField.mem_iSup (Classical.arbitrary I) ((h _).mem X)
  refine (Imitable.limit (j := (V.diag one_pos).comp j) (C := (⨆ i, D i).image (V.diag one_pos)) (h <| top ·) V.point (c := 1) (by simp)
    (fun _ p _ _ _ _ f X _ => V.tendsto_test f X p) (fun _ _ X => ⟨⟨_, mem X, rfl⟩, (V.diag_apply one_pos _).symm⟩) ?_).comap (V.diag one_pos) one_pos
    (fun _ p _ _ _ _ f A => by simpa using (V.isScalingEmbedding₂ one_pos).test_eq f A p) (fun _ _ X => ⟨mem X, rfl⟩) fun _ _ X x => ⟨X, x, rfl⟩
  rintro ι _ _ ⟨A, a, rfl⟩
  choose i Y y near using fun m => (SubField.iSup_directed dir).1 a _ (Nat.one_div_pos_of_nat (n := m))
  obtain ⟨m, lim, ev⟩ := exists_slow (l := (𝒰 : Filter (Finset I × ℕ))) (p := fun m s => i m ∈ s.1) fun m => Ultrafilter.of_le _ (tendsto_fst.eventually (eventually_finset_mem_atTop _))
  let X s := if i (m s) ∈ s.1 then Y (m s) else ⊥
  obtain ⟨S, c, o⟩ := exists_on_family Y
  have : HasLim X := .of_on c fun s => by unfold X; split_ifs; exacts [o _, by simp]
  refine ⟨_, ⟨X, this, fun s => by unfold X; split_ifs with e; exacts [le s _ e (y _), Class.bot _], rfl⟩,
    (V.lim_eq_of_tendsto (X := X) ?_).trans (V.diag_apply one_pos A).symm⟩
  exact squeeze_zero' (by simp) (ev.mono fun s e => by simpa [X, e _ le_rfl, dist_comm] using (near (m s)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp lim)

instance instSmallSubField : Small.{0} (SubField K) := small_of_injective (f := fun C n (X : K.Sub (Fin n)) => C X) fun C D h => by
  have l {C D : SubField K} (h : ∀ n (X : K.Sub (Fin n)), C X = D X) : C ≤ D := fun ι _ X x => by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    have : D ((X.reindex e).reindex e.symm) := D.toClass.reindex (cast (h _ _) (C.toClass.reindex (e := e) x))
    simpa using this
  exact (l fun n X => congr($h n X)).antisymm (l fun n X => congr($h.symm n X))

theorem imitable_iSup {I : Type*} [Small.{0} I] [Nonempty I] {D : I → SubField K} (dir : Directed (· ≤ ·) D) (h : ∀ i, Imitable j (D i)) : Imitable j (⨆ i, D i) :=
  have := (equivShrink.{0} I).symm.nonempty
  (equivShrink.{0} I).symm.iSup_comp (g := D) ▸ imitable_iSup' (fun a b => (equivShrink I).symm.surjective.exists.1 (dir _ _)) fun _ => h _

variable (j C) in
structure Good : Prop where
  trivialValuation : IsTrivialValuationOn j
  imitable : Imitable j C
  leOfRange : C ≤ old j.range
  scalar (t : ℝ) : C (scalarGraph t)

structure IsLimit (C : SubField K) (V : ValuedPow (hyperfilter ℕ) 1 K) (D : SubField V.K) : Prop where
  iff {ι : Type} [Finite ι] {A : V.K.Sub ι} : D A ↔ ∃ X : ℕ → K.Sub ι, (∀ i, C (X i)) ∧ V.lim X = A
  valued : IsValued D

theorem IsLimit.diag {V D} (h : IsLimit C V D) {X : K.Sub ι} (x : C X) : D (V.diag one_pos X) := h.iff.2 ⟨_, fun _ => x, (V.diag_apply ..).symm⟩

theorem IsLimit.saturated {V D} (h : IsLimit C V D) : Saturated D := fun B c near => by
  obtain ⟨B, -, rfl⟩ := V.exists_lim B
  obtain ⟨X, x⟩ := exists_diagonal_nat (l := hyperfilter ℕ) (A := fun _ => K.Sub Unit)
    (p := fun m i X => C X ∧ excMod (m + 1) X (B i) ≤ 1 / (m + 1) ∧ c - rk X ≤ 1 / (m + 1)) fun m => by
      obtain ⟨_, y, l, r⟩ := near (m + 1) (by positivity)
      obtain ⟨X, x, rfl⟩ := h.iff.1 y
      filter_upwards [(V.tendsto_excMod_lim (s := m + 1) (by simp) X B).eventually_le_const (((excMod_eq_zero (by positivity)).2 l).trans_lt (Nat.one_div_pos_of_nat (n := m))),
        ((V.tendsto_rk X).const_sub c).eventually_le_const ((sub_nonpos.2 r).trans_lt (Nat.one_div_pos_of_nat (n := m)))] with i a b
      exact ⟨X i, fun j l => ⟨x i, ((excMod_mono _ _ (by simpa)).trans a).trans (Nat.one_div_le_one_div l), b.trans (Nat.one_div_le_one_div l)⟩⟩
  have e (m) := (x m).mono fun i h => (inside_le _).antisymm (le_inside h.1 le_rfl) ▸ h.2
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have mem : D (V.lim X) := h.iff.2 ⟨_, (inside_mem <| X ·), V.lim_congr ((x 0).mono fun _ h => (inside_le _).antisymm (le_inside h.1 le_rfl))⟩
  refine (sub_nonpos.1 (ge_of_tendsto' t fun m => le_of_tendsto ((V.tendsto_rk X).const_sub c) ((x m).mono fun _ h => h.2.2))).trans (rk_mono (le_inside mem ?_))
  exact excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' (le_of_tendsto_of_tendsto' ((tendsto_excMod_atTop ..).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)) t
    fun m => le_of_tendsto (V.tendsto_excMod_lim (s := m + 1) (by simp) X B) ((x m).mono fun _ h => by simpa using h.2.1))

namespace Good
variable (g : Good j C)
include g

theorem le : j.range ≤ C := by rintro _ _ _ ⟨X, -, rfl⟩; exact g.imitable.mem X
theorem valued : IsValued C := isValued_of g.trivialValuation g.le g.leOfRange (by simpa only [Prevaluation.scalarRel_unit] using g.scalar)

theorem incl_comp : C.incl.comp (j.codRestrict C fun _ _ => g.imitable.mem) = j := SitedFieldEmbedding.ext (by simp)

theorem tame : Lifting.Field.Tame (j.codRestrict C fun _ _ => g.imitable.mem) C.incl where
  trivialValuation := g.incl_comp.symm ▸ g.trivialValuation
  imitable := by simpa [g.incl_comp] using g.imitable
  old X := ((SitedFieldEmbedding.rich_range _).exchangeable_image_iff C.incl).1 (auxiliaryOperator_mono (k := j.range) (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, ⟨X, trivial, rfl⟩, by simp⟩) (g.leOfRange (C.incl_mem X)))
  scalar s := by simpa [Prevaluation.scalarRel_unit] using g.scalar s

theorem exists_limit (V : ValuedPow (hyperfilter ℕ) 1 K) (z : ∀ s, scalarGraph s = V.lim fun _ => scalarGraph s) : ∃ D, IsLimit C V D := by
  obtain ⟨N⟩ := g.tame.nonempty
  obtain ⟨u, v, e⟩ := N.exists_map (f' := .id K) (V.congr (by simp)) C.incl (by simp)
  have iff {ι : Type} [Finite ι] {A : V.K.Sub ι} : u.range A ↔ ∃ X : ℕ → K.Sub ι, (∀ i, C (X i)) ∧ V.lim X = A := by
    refine ⟨fun ⟨X, _, h⟩ => ?_, fun ⟨X, m, h⟩ => ⟨N.lim (C.toLin <| X ·), trivial, (e _).trans (by simpa [m] using! h)⟩⟩
    obtain ⟨X, -, rfl⟩ := N.exists_lim X
    exact ⟨_, (C.incl_mem <| X ·), (e X).symm.trans h⟩
  have c := hasConstants (K := N.K)
  refine ⟨u.range, iff, ⟨Data.const.image u, by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨X, trivial, rfl⟩, c.rich.image u, ?_, ?_⟩,
    fun {t} _ => ⟨_, _, scalarRel t, iff.2 ⟨_, fun _ => g.scalar t, by rw [Prevaluation.scalarRel_unit, z]⟩, by rw [← twist_eq_relImage]; simp⟩⟩
  · rintro _ _ _ ⟨X, -, rfl⟩; exact (c.rich.exchangeable_image_iff u).2 (c.old X)
  · rintro _ _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
    have := eq_of_le_of_rk_le (sup_le (red.mono le_sup_left) (red.mono le_sup_right)) ((red.rk_eq _).trans_le (c.rk_sup x y))
    change red (u X ⊔ u Y) = red (u X) ⊔ red (u Y)
    simp only [← Hom.map_sup, ← v.res_red, this]

theorem exists_adjoin (a : old j.range A) (h : ∀ (K' : Lin) [Tensor K'] [ValuedField K'] (σ : SitedFieldEmbedding K K') D, C ≤ D.preimage σ → Folner D (σ A)) :
    ∃ D, Good j D ∧ C ≤ D ∧ D A := by
  obtain ⟨V, z⟩ := exists_valuedPow (hyperfilter ℕ) K one_pos
  obtain ⟨N, n⟩ := g.exists_limit V (by simpa [V.diag_apply] using z)
  let σ := V.diag one_pos
  have t ⦃θ : ℝ⦄ (p : 0 < θ) ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (A) : test θ f (σ A) = test θ f A := by simpa using (V.isScalingEmbedding₂ one_pos).test_eq f A p
  have o {ι : Type} [Finite ι] {X : K.Sub ι} (x : old j.range X) : old (σ.comp j).range (σ X) :=
    auxiliaryOperator_mono (by rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact ⟨X, trivial, rfl⟩) ((j.rich_range.exchangeable_image_iff σ).2 x)
  obtain ⟨D, i, l, m⟩ := imitable_adjoin (j := σ.comp j) n.valued n.saturated (fun _ p _ _ _ _ f X => (t p f _).trans (g.trivialValuation p f X))
    (.limit (fun _ => g.imitable) V.point (c := 1) (by simp) (fun _ p _ _ _ _ f X _ => V.tendsto_test f X p)
      (fun _ _ X => ⟨n.diag (g.imitable.mem X), (V.diag_apply one_pos _).symm⟩) fun _ _ _ x => (n.iff.1 x).elim fun X h => ⟨_, ⟨X, inferInstance, h.1, rfl⟩, h.2⟩)
    (h _ σ N fun _ _ _ => n.diag) (o a)
  have le : C ≤ D.preimage σ ⊓ old j.range := fun _ _ X x => ⟨l ⟨n.diag x, o (g.leOfRange x)⟩, g.leOfRange x⟩
  exact ⟨_, ⟨g.trivialValuation, i.comap σ one_pos (by simpa using t) (fun _ _ X => ⟨le (g.imitable.mem X), rfl⟩) inf_le_left, inf_le_right, (le <| g.scalar ·)⟩, le, m, a⟩

theorem exists_maximal : ∃ D, C ≤ D ∧ Maximal (Good j) D := zorn_le_nonempty₀ {D | Good j D} (fun c l chain D m =>
  have : Nonempty c := ⟨D, m⟩
  ⟨⨆ D : c, D.1, ⟨g.trivialValuation, imitable_iSup chain.directed fun D => (l D.2).imitable, iSup_le fun D => (l D.2).leOfRange, fun t => SubField.mem_iSup ⟨D, m⟩ ((l m).scalar t)⟩,
    fun D m => le_iSup (fun D : c => D.1) ⟨D, m⟩⟩) C g

end Good

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (F : S.Ground) {T : Frame Ω G P} {ψ : Cell G}

open Generation in
theorem isOriginal_frame_kernel (m : T ∈ F.frames) (f : S.Fits T ψ) (x : P) : old F.const (T.K x ψ) := exchangeable_of_dist_turn_perm_lt fun g ε e => by
  let L (b : Bool) := cond b (T.move g) T
  have fits : ∀ b, S.Fits (L b) ψ := Bool.forall_bool.2 ⟨f, f.move g⟩
  obtain ⟨W, w, -, k, h⟩ := F.exists_diagonals fits Set.countable_empty (ε := ε / 8) (by positivity)
  obtain ⟨p, fix, eq⟩ := Site.exists_glue₂ W.countable T.countable 1 g (k false).2 (by simpa [L] using (k true).2)
  obtain ⟨Θ, c, o, pack, near⟩ := F.rich.exists_swap_family (fun _ : Unit => le_baseConstantPart (F.const_D w m (k false).2 (k false).1 f)) p W.countable fix (mul_pos (half_pos e) W.rk_pos)
  let X : Ω.Sub (Bool × Unit) := Θ.comap (.pull (Sum.elim (false, ·) (true, ·)))
  have r (A : Bool → Ω.Sub Unit) : dist (turn Θ (A false)) (A true) = 2 * exc (Lin.Sub.pi A) X - exc (Lin.Sub.pi A) ⊥ := by
    rw [excess_eq_rank_sub_rank_inf₂ _ X, rk_pi_graph pack, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
    simp [← turnEmb_apply pack]; ring
  have a := abs_le.1 (h X (Class.comap _ o))
  have b := abs_le.1 (h ⊥ (Class.bot _))
  have hi := le_ciSup (f := fun x => exc (Frame.block L (fun _ => ψ) x) X) ⟨_, Set.forall_mem_range.2 fun _ => excess_mono₃ le_top le_rfl⟩ x
  have : Nonempty P := ⟨x⟩
  have lo : ⨆ y, exc (Frame.block L (fun _ => ψ) y) ⊥ ≤ exc (Frame.block L (fun _ => ψ) x) ⊥ := ciSup_le fun y => by
    have this (b : Bool) : rk ((L b).K y ψ) = rk ((L b).K x ψ) := by simpa [excess_of_ge₂] using (S.exc_K (fits b) y).trans (S.exc_K (fits b) x).symm
    simp [Frame.block, this]
  have near := (div_lt_iff₀ W.rk_pos).2 (near ())
  rw [← Frame.D_move, W.move_eq_self fix, T.move_congr eq, show dist (turn Θ (W.D T ψ)) (W.D (T.move g) ψ) =
    2 * exc (W.diagonals L fun _ => ψ) X - exc (W.diagonals L fun _ => ψ) ⊥ from r fun b => W.D (L b) ψ, sub_div, mul_div_assoc] at near
  exact ⟨Θ, c, (r fun b => (L b).K x ψ).trans_lt (by unfold Frame.block at a b hi lo; linarith [a.1, b.2])⟩

theorem kernel_mem (g : Maximal (Good j) C) (σ : SitedFieldEmbedding Ω K) (l : F.const ≤ C.preimage σ) (m : T ∈ F.frames) (x : P) (ψ) : C (σ (T.K x ψ)) := by
  refine (Generation.stable_mem l x).kernel (F := F) ⟨le_rfl, le_rfl⟩ (interior_mem_nhds.2 S.nhd_mem) (2 * S.bound) (fun T m ψ f small thin => ?_) m ψ
  obtain ⟨D, good, le, mem⟩ := g.1.exists_adjoin (A := σ (T.K x ψ))
    (auxiliary_comparison (by rintro _ _ _ ⟨X, x, rfl⟩; exact g.1.leOfRange (l x)) ((F.rich.exchangeable_image_iff σ).2 (isOriginal_frame_kernel F m f x))) fun _ _ _ τ D le =>
      folner_kernel F (τ.comp σ) (fun _ _ _ x => le (l x)) m f (x := x) fun ε e => by
        obtain ⟨δ, ⟨p, l⟩, w⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT e) (eventually_all.2 fun k => nhdsWithin_le_nhds <|
          (show ContinuousAt (fun δ => S.bound * (ψ.peak k + δ)) 0 by fun_prop).tendsto.eventually_le_const (u := T.width k) (by
            have := thin k; simp at this; linarith [T.width_pos k]))).exists
        obtain ⟨φ, i, s, peak, area⟩ := ψ.exists_outside (subset_interior_iff_mem_nhdsSet.1 small) p
        exact ⟨φ, i, ⟨f.mem, s, fun k => (mul_le_mul_of_nonneg_left (peak k) (zero_le_one.trans S.one_le_bound)).trans (w k)⟩, by linarith⟩
  exact g.2 good le mem

end SteinbergForms.Canonical.Model
