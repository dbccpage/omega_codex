import Gln.GaussianModel.Varieties.Relation.Syzygy
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints
import Gln.GaussianModel.Varieties.Jets.Dimension
import Gln.GaussianModel.Varieties.Jets.TaylorCoefficients

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Omega
open GaussianCohomology GaussianFoundations.Laurent Marked TensorProduct Filter
variable {S : Blocks} {R α : Type} [OpField R] [Algebra Qbar R] {g h : S.ι → ℤ} {n r : ℕ} {δ : ℝ}

variable (S) in
@[simps] def size (pos : 0 < n) (d : δ ∈ Set.Ioc 0 1) : Jets.Size S := ⟨S.units n, fun i => ⌈δ * (S.units n i : ℕ)⌉₊,
  fun i => Nat.ceil_pos.2 (mul_pos d.1 (Nat.cast_pos.2 (S.units_pos pos i))), fun _ => Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) d.2)⟩

theorem size_vol (pos : 0 < n) (d : δ ∈ Set.Ioc 0 1) : (size S pos d).vol = S.volume n := by simp [Jets.Size.vol, S.cast_volume]

theorem exists_natural {B : ℕ} (m : g ∈ Set.Icc (S.degree n r) (S.degree n B)) : ∃ v : S.ι → ℕ, v ∈ Set.Icc (r • S.units n) (B • S.units n) ∧ (v · : _ → ℤ) = g := by
  lift g to S.ι → ℕ using fun i => le_trans (by positivity) (m.1 i)
  exact ⟨g, ⟨fun i => Int.ofNat_le.1 (m.1 i), fun i => Int.ofNat_le.1 (m.2 i)⟩, rfl⟩

theorem Detects.symm {m m'} (h : Detects S r δ m m') : Detects S r δ m' m := by
  let σ := Algebra.TensorProduct.comm Qbar S.Ring S.Ring
  have inv (f) : σ (σ f) = f := σ.symm_apply_apply f
  have two {u m m'} : twoSided u m m' ≤ (twoSided u m' m).comap σ :=
    sup_le (Ideal.map_le_iff_le_comap.2 fun _ k => Ideal.mem_sup_right (Ideal.mem_map_of_mem _ k)) (Ideal.map_le_iff_le_comap.2 fun _ k => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ k))
  have thick {n f} (m : f ∈ S.thick n δ) : σ f ∈ S.thick n δ := swap_mem m
  have deg {g h f} (d : f ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections g) (S.sections h)) : σ f ∈ Submodule.map₂ (TensorProduct.mk ..) (S.sections h) (S.sections g) :=
    prod_induction d (by simp) (fun _ _ a b => Submodule.apply_mem_map₂ (TensorProduct.mk ..) b a) fun _ _ a b => by simpa using add_mem a b
  clear_value σ
  refine ⟨fun n p f k => inv f ▸ two (h.le n p (thick k)), fun B ε p => (h.near B p).imp fun s k => k.mono fun n k g a g' b => ?_⟩
  obtain ⟨D, _, l, k⟩ := k g' b g a
  refine ⟨D.map σ.toLinearMap, inferInstance, (Nat.cast_le.2 (Submodule.finrank_map_le ..)).trans l, fun f d z => ?_⟩
  obtain ⟨x, p, y, q, e⟩ := Submodule.mem_sup.1 (k (σ f) (deg d) fun p m => two (z p m))
  rw [← inv f, ← e, map_add]; exact Submodule.add_mem_sup (thick p) ⟨y, q, rfl⟩

variable (S) in
theorem eventually_detects : ∀ᶠ r in atTop, ∀ δ ∈ Set.Ioc 0 1, Detects S r δ (·.mark) (·.dual δ) := by
  filter_upwards [Jets.exists_spots (S.var Qbar), Jets.finrank_thick_le (S.var Qbar)] with r spots count δ d
  refine ⟨fun n => Jets.thick_le_pairIdeal (X := S.var Qbar) δ _, fun B ε pos => ?_⟩
  obtain ⟨C, count⟩ := count B
  obtain ⟨η, ⟨lt, small⟩, (p : 0 < η)⟩ := ((((eventually_lt_nhds d.1).and (((continuous_const_mul (C * 2)).tendsto' 0 0 (mul_zero _)).eventually_le_const pos)).filter_mono
    (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨s, spots⟩ := spots B (δ - η) δ (by linarith) d.2
  use s
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop 1] with n np big g hg h hh
  obtain ⟨v, a, rfl⟩ := exists_natural hg; obtain ⟨w, b, rfl⟩ := exists_natural hh
  have d' : δ - η ∈ Set.Ioc 0 1 := ⟨by linarith, by linarith [d.2]⟩
  have le : (size S np d').t ≤ (size S np d).t := fun i => by dsimp only [size]; gcongr; linarith
  let E : Submodule Qbar (S.Ring ⊗[Qbar] S.Ring) := .map₂ (mk ..) (S.sections (v ·)) (S.sections (w ·))
  have : Module.Finite Qbar E := .of_fg (.map₂ _ (Module.Finite.iff_fg.1 inferInstance) (Module.Finite.iff_fg.1 inferInstance))
  let P (δ) := E ⊓ (S.thick n δ).restrictScalars Qbar
  have dim (δ : ℝ) : Module.finrank Qbar ((((S.var Qbar).prod (S.var Qbar)).O.sub ((S.embedded Qbar).thick fun i => ⌈δ * (S.units n i : ℕ)⌉₊)).deg
      ((S.embedded Qbar).unit v, (S.embedded Qbar).unit w)) = Module.finrank Qbar (P δ) :=
    LinearEquiv.finrank_eq { toFun x := ⟨x.1.1, x.2, x.1.2⟩, invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have low : r • (size S np d).t ≤ r • S.units n := by gcongr; exact (size S np d).le
  replace count := count (size S np d) _ (2 * η) (by positivity) le (size S np d').t_pos (fun i => by
    have x := (size S np d).le i; have y := (size S np d').t_pos i
    dsimp only [size, Blocks.units] at x y ⊢; split_ifs at x y ⊢
    · linarith [Nat.ceil_lt_add_one (mul_nonneg d.1.le n.cast_nonneg), Nat.le_ceil ((δ - η) * n)]
    · exact le_add_of_le_of_nonneg (Nat.cast_le.2 (x.trans y)) (by positivity)) v ⟨low.trans a.1, a.2⟩ w ⟨low.trans b.1, b.2⟩
  obtain ⟨D, dis, sum⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show P δ ≤ P (δ - η) from
    inf_le_inf_left _ (Submodule.restrictScalars_mono _ (iSup_mono fun i => Ideal.pow_le_pow_right (le i))))
  have : Module.Finite Qbar D := Submodule.finiteDimensional_of_le (le_sup_right.trans sum.le)
  refine ⟨D, this, ?_, fun f m k => (sup_le_sup_right inf_le_right D : P δ ⊔ D ≤ _) (sum.ge ⟨m, ?_⟩)⟩
  · have e := congrArg (Nat.cast (R := ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq (P δ) D)
    rw [sum, dis.eq_bot, finrank_bot] at e; erw [dim, dim, size_vol] at count
    grw [← small]; push_cast at e; linarith
  · obtain ⟨v, rfl⟩ := exists_add_of_le a.1; obtain ⟨w, rfl⟩ := exists_add_of_le b.1
    exact spots _ (S.units_pos np) v (le_add_self.trans a.2) w (le_add_self.trans b.2) f m k

theorem spread_mul (f : S.Ring) (v) : mul R α (f ⊗ₜ[Qbar] (1 : S.Ring)) (spread g v) = spread g (mul R _ f v) := funext fun a => by
  simp only [mul_apply, spread, LinearMap.pi_apply, expand_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by induction v (a, p) <;> simp [add_mul, *]

variable (S r δ) in
def Keeps : Prop := ∀ B : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ n > 0, ∀ {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] (X : Submodule R (α → R ⊗[Qbar] S.Ring)),
  (∀ f, ∀ v ∈ X, mul R α f v ∈ X) → ∀ g ε, (∀ q ≤ m, hom (mul R α <| axis S n ·) (terms n X (g + S.degree n (q - r))) ≤ ε) → ∀ h ∈ Set.Icc (S.degree n r) (S.degree n B),
    hom (fun j => (mul R α (axis S n j)).compLeft _) (fun T => cross (terms n X g T) (omega (κ := Unit) h (S.thick n δ) ⊤)) ≤ C * S.volume n * ε ∧
      hom (mul R _ <| axis S n ·) (terms n (omega g (S.thick n δ) X) h) ≤ C * S.volume n * ε

variable (S) in
theorem eventually_keeps : ∀ᶠ r in atTop, ∀ δ ∈ Set.Ioc 0 1, Keeps S r δ := by
  obtain ⟨c, key⟩ := Jets.defect_syzygy (S.var Qbar)
  filter_upwards [eventually_ge_atTop c] with r le δ d B
  obtain ⟨m, C, key⟩ := key B
  refine ⟨m + (r - c), C, fun n pos R α _ _ _ X closed g ε small h i => ?_⟩
  obtain ⟨w, icc, rfl⟩ := exists_natural i
  obtain ⟨N, e, syz, act, deg⟩ := exists_syzygy closed (S.thick n δ)
  have eq {A G M : Type} [CommRing A] [AddCommGroup G] [AddCommGroup M] [Module R M] {f : G → Set A} (P : Jets.GradedSubspaceAction f R M) (x : Fin (S.width + 1) → A) (u g) :
      P.defect x (fun _ => u) g = hom (P.act <| x ·) fun T => P.deg (g + T.card • u) := congrArg (hom _) (funext fun T => congrArg (P.deg <| g + ·) (Finset.sum_const u))
  rw [← size_vol pos d]
  refine (key (size S pos d) R _ _ N syz g ε (fun q l => le_of_eq_of_le ((eq ..).trans (congrArg (hom _) (funext fun T => congrArg (rows S R α · ⊓ X) (funext fun k => ?_))))
    (small (q + (r - c)) (by omega))) w ⟨le_trans (by dsimp only [size]; gcongr) icc.1, icc.2⟩).imp (le_of_eq_of_le ?_) (le_of_eq_of_le ?_)
  · show g k - c * (S.units n k : ℕ) + q * (S.units n k : ℕ) + T.card * (S.units n k : ℕ) = _; simp [Blocks.degree, le]; ring
  · let σ : (Unit × S.Index (w ·) → α → R ⊗[Qbar] S.Ring) ≃ₗ[R] α × S.Index (w ·) → R ⊗[Qbar] S.Ring :=
      { toFun r p := r ((), p.2) p.1, invFun r p a := r (a, p.2), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    rw [eq]
    refine (hom_map (j := e.toLinearMap ∘ₗ spread _ ∘ₗ σ.toLinearMap) (e.injective.comp (spread_injective.comp σ.injective))
      (fun j v => (act ..).trans (congrArg e (spread_mul (axis S n j) (σ v)))) _).symm.trans (congrArg (hom _) (funext fun T => ?_))
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, deg, box_eq, Submodule.map_comp, Submodule.map_comp, Submodule.map_equiv_eq_comap_symm σ]
    refine congrArg _ (congrArg _ (Submodule.ext fun v => mem_cross.trans (and_congr ⟨fun h p _ => h ((), p), fun h p => h p.2 trivial⟩ ?_)))
    simp [mem_omega, expand_apply, σ]; rfl
  · rw [eq]
    refine (hom_map (j := e.toLinearMap ∘ₗ swap.toLinearMap ∘ₗ spread g) (e.injective.comp (swap.injective.comp spread_injective))
      (fun j v => (act (1 ⊗ₜ axis S n j) _).trans (congrArg e ?_)) _).symm.trans (congrArg (hom _) (funext fun T => ?_))
    · refine .trans (funext fun a => ?_) (congrArg swap (spread_mul ..))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mul_apply, swap, LinearEquiv.piCongrRight_apply]
      have (x y : S.Ring ⊗[Qbar] S.Ring) : TensorProduct.comm Qbar _ _ (x * y) = TensorProduct.comm Qbar _ _ x * TensorProduct.comm Qbar _ _ y := map_mul (Algebra.TensorProduct.comm ..) x y
      induction spread g v a <;> simp [add_mul, *]
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, deg, box_swap, box_eq, Submodule.map_comp, Submodule.map_comp]
    exact congrArg _ (congrArg _ (congrArg _ (Submodule.ext fun v => and_congr_left' ⟨fun h p _ => ⟨fun a _ => h _ trivial, trivial⟩, fun h p _ => (h p.2 trivial).1 p.1 trivial⟩)))

theorem _root_.GaussianVarieties.Blocks.Divides.hom_le [Fintype α] (div : S.Divides r) (pos : 0 < n) (high : S.degree n r ≤ g) : hom (mul R α <| axis S n ·) (terms n ⊤ g) ≤ 0 := by
  let x := (S.embedded Qbar).axes (S.units n)
  let M := (S.var Qbar).O
  let d (T : Finset (Fin (S.width + 1))) (k) := g k + T.card * (S.units n k : ℕ)
  have deg (T : Finset (Fin (S.width + 1))) : HAdd.hAdd (α := (S.var Qbar).G) g (∑ j ∈ T, (x.form j).deg) = d T := congrArg _ (Finset.sum_const x.deg)
  have key (c : _ → S.Ring) (m : ∀ T, c T ∈ S.sections (d T)) (z : ∀ T, ∑ j ∈ T, RamanujanBound.Koszul.sign j T • (axis S n j * c (T.erase j)) = 0) :
      ∃ w : _ → S.Ring, (∀ T, w T ∈ S.sections (d T)) ∧ ∀ T, ∑ j ∈ T, RamanujanBound.Koszul.sign j T • (axis S n j * w (T.erase j)) = c T := by
    choose b e using fun p => RamanujanBound.Variety.Mod.koszulExact_of_good (M := M) (s := x.form) (p := p) (g := g) x.irr_le
      (fun T _ => deg T ▸ div _ (S.units_pos pos) _ fun k => le_add_of_le_of_nonneg (high k) (by positivity))
      (fun T => if T.card = p then c T else 0) ⟨fun T => by split; exacts [deg T ▸ m T, zero_mem _], by simp +contextual⟩ (funext fun T => by
        by_cases n : T.card - 1 = p
        · exact .trans (Finset.sum_congr rfl fun j m => congrArg (_ • _ • ·) (ite_eq_left (by simp [m, n]))) (z T)
        · rw [RamanujanBound.Koszul.d_apply]; exact Finset.sum_eq_zero (by simp +contextual [n]))
    refine ⟨fun T => M.proj (d T) (b (T.card + 1) T), fun _ => M.proj_mem .., fun T => ?_⟩
    have := congr(M.proj (d T) ($(e T.card) T))
    simp only [ite_true] at this
    rw [M.proj_of_mem (m T), RamanujanBound.Koszul.d_apply, map_sum] at this
    refine .trans (Finset.sum_congr rfl fun j h => ?_) this
    dsimp only; rw [map_zsmul, Finset.card_erase_add_one h, ← deg T, ← Finset.add_sum_erase T _ h, add_left_comm, M.proj_add_smul (x.form j).mem, deg]; rfl
  rw [hom, homology, ← realModuleDim_inf_ker_add_map (Jets.kos (mul R α <| axis S n ·)), two_mul, add_sub_add_right_eq_sub, sub_nonpos]
  refine realModuleDim_mono fun v ⟨m, z⟩ => ?_
  classical
  let b := Module.Free.chooseBasis Qbar R
  choose w mem e using fun a l => key (slice (b.coord l) <| v · a) (fun T => mem_baseChange.1 ((m T trivial).1 a trivial) _) fun T => by
    simpa [Jets.kos_apply, slice_mul, mul_comm, -zsmul_eq_mul] using congrArg (slice (b.coord l)) (congrFun₂ z T a)
  obtain ⟨s, sum⟩ := (eventually_all.2 fun T => eventually_all.2 fun a => show ∀ᶠ s in atTop, ∑ l ∈ s, b l ⊗ₜ slice (b.coord l) (v T a) = v T a by
    obtain ⟨c, k⟩ := eq_repr_basis_left b (v T a)
    refine (eventually_ge_atTop c.support).mono fun s l => .trans (Finset.sum_congr rfl fun l _ => congrArg _ ?_) ((c.sum_of_support_subset l _ (by simp)).symm.trans k)
    simp +contextual [← k, Finsupp.sum, Finsupp.single_apply]).exists
  refine ⟨fun T a => ∑ l ∈ s, b l ⊗ₜ w a l T, fun T _ => ⟨fun a _ => sum_mem fun l _ => Submodule.tmul_mem_baseChange_of_mem _ (mem ..), trivial⟩, funext₂ fun T a => ?_⟩
  rw [← sum]; simp only [← e, tmul_sum]; rw [Finset.sum_comm]
  simp [Jets.kos_apply, Finset.sum_mul, Finset.smul_sum, mul_comm, -zsmul_eq_mul]

variable (S)

@[irreducible] def _root_.GaussianVarieties.Blocks.room : ℕ := ((eventually_ge_atTop (S.width + 4)).and <| S.eventually_divides.and <| (eventually_detects S).and <| (eventually_keeps S).and <|
  eventually_ge_atTop (Jets.exists_coefficients (S.var Qbar)).choose).exists.choose

theorem room_spec : S.width + 4 ≤ S.room ∧ S.Divides S.room ∧ (∀ δ ∈ Set.Ioc 0 1, Detects S S.room δ (·.mark) (·.dual δ)) ∧ (∀ δ ∈ Set.Ioc 0 1, Keeps S S.room δ) ∧
    (Jets.exists_coefficients (S.var Qbar)).choose ≤ S.room := by
  unfold Blocks.room; generalize_proofs; exact Exists.choose_spec ‹∃ r, S.width + 4 ≤ r ∧ _›

theorem _root_.GaussianVarieties.Blocks.divides_room : S.Divides S.room := (room_spec S).2.1

instance : NeZero S.room := ⟨by have := (room_spec S).1; omega⟩

end GaussianVarieties.Omega
