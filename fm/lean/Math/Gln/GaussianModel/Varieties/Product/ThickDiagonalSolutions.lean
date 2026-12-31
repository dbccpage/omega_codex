import Gln.GaussianModel.Varieties.Product.RowsAndColumns
import Gln.GaussianModel.Varieties.Product.ThickDiagonalApproximation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent Filter Topology TensorProduct Function Marked Module Jets
open Omega (rows axis mul)
open Fintype (card)

variable {S T : Blocks} {F R α β : Type} [OpField F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] {n : ℕ} {g h : S.ι → ℤ} {J : Ideal (S.Ring ⊗[Qbar] S.Ring)}

theorem sol_inl (W : Problem S R α) {u} (pos : ∀ i, 0 < u i) (g) : (W.inl T).sol u g = ((Frame.prod S T R).pi α).times (g ∘ .inr) (W.sol (u ∘ .inl) (g ∘ .inl)) := Submodule.ext fun t => by
  classical
  simp only [mem_sol, Problem.inl, Set.forall_mem_image, mem_mark, map_sum, prod_mul, sections_eq, Frame.mem_times, Blocks.Mark.sum, Prod.map, id, Frame.pi_c, funext_iff,
    Blocks.Mark.map_zero (S := T) (u := u ∘ .inr) fun _ => pos _, Ideal.mem_bot, forall_eq, map_zero, true_imp_iff]
  exact ⟨fun h φ => ⟨⟨(h.1 · φ |>.1), fun _ m => h.2 m φ⟩, fun z a => (h.1 a φ).2 z⟩, fun h => ⟨fun a φ => ⟨(h φ).1.1 a, ((h φ).2 · a)⟩, fun _ m φ => (h φ).1.2 _ m⟩⟩

open Classical in
variable (F α) in
def diagonal (s : Set S.Spot) : Problem (S.prod S) F α := .range fun k : s × α => (k.1.1.mark.sum (k.1.1.dual 1), fun a => if a = k.2 then 1 else 0)

variable (R α) in
def inside (U : Submodule Qbar (S.Ring ⊗[Qbar] S.Ring)) : Submodule R (α → R ⊗[Qbar] (S.prod S).Ring) := .pi .univ fun _ => tens R R (U.map (iso S S).toLinearMap)

theorem mem_inside {U t} : t ∈ inside (S := S) R α U ↔ ∀ a μ, (iso S S).symm (left μ (t a)) ∈ U :=
  Set.mem_univ_pi.trans (forall_congr' fun _ => mem_tens.trans (forall_congr' fun _ => Submodule.mem_map_equiv (e := (iso S S).toLinearEquiv) U))

variable (J h) in
def thickDiagonalProduct (A : Submodule R (α → R ⊗[Qbar] S.Ring)) := ((Frame.prod S S R).pi α).times h A ⊓ inside R α (J.restrictScalars Qbar)

instance (A : Submodule R (α → R ⊗[Qbar] S.Ring)) [FinDim R A] : FinDim R (thickDiagonalProduct h J A) := finDim_inf

theorem sol_diagonal (W : Problem S R α) (pos : 0 < n) (s : Finset S.Spot) (g) : Problem.sol (W.inl S ∪ diagonal R α s) ((S.prod S).units n) g =
    thickDiagonalProduct (g ∘ .inr) (⨅ p ∈ s, pairIdeal (S.var Qbar) 1 (S.units n) p) (W.sol (S.units n) (g ∘ .inl)) := Submodule.ext fun t => by
  classical
  erw [thickDiagonalProduct, ← sol_inl W ((S.prod S).units_pos pos)]
  simp only [Submodule.mem_inf, mem_sol, Set.mem_union, or_imp, forall_and, and_assoc, diagonal, Set.forall_mem_range, ite_tmul, mul_ite, mul_zero, Fintype.sum_ite_eq', ← Algebra.TensorProduct.one_def, mul_one]
  have (p : S.Spot) (x) : x ∈ ((S.prod S).marked R ((S.prod S).units n)).mark (p.mark.sum (p.dual 1)) ↔ ∀ μ, (iso S S).symm (left μ x) ∈ pairIdeal (S.var Qbar) 1 (S.units n) p :=
    (mem_tens (R := R)).trans (forall_congr' fun μ => .trans (by rw [AlgEquiv.apply_symm_apply]; rfl) (iso_mem_mark (m := p.mark.sum (p.dual 1)) (u := (S.prod S).units n)))
  simp only [this, mem_inside]
  exact and_congr_right' (and_congr_right' ⟨fun h a μ => Ideal.mem_iInf.2 fun p => Ideal.mem_iInf.2 fun m => h (⟨p, m⟩, a) μ, fun h k μ => Ideal.mem_iInf.1 (Ideal.mem_iInf.1 (h k.2 μ) _) k.1.2⟩)

theorem rdim_inf_sub_rdim_inf_le {V : Type} [AddCommGroup V] [Module R V] {A B : Submodule R V} [FinDim R B] (l : A ≤ B) (C) : rdim R ↥(B ⊓ C) - rdim R ↥(A ⊓ C) ≤ rdim R B - rdim R A := by
  rw [← excess_of_ge₃ l]
  have := excess_mono₄ (A' := B ⊓ C) (A := B) inf_le_left (le_refl A)
  rwa [exc, inf_right_comm, inf_of_le_right l] at this

theorem thickDiagonalProduct_sub {A B : Submodule R (α → R ⊗[Qbar] S.Ring)} [FinDim R A] [FinDim R B] (l : A ≤ B) :
    rdim R (thickDiagonalProduct h J B) - rdim R (thickDiagonalProduct h J A) ≤ finrank Qbar (S.sections h) * (rdim R B - rdim R A) := by
  rw [mul_sub, ← ((Frame.prod S S R).pi α).rdim_times_eq_finrank_mul, ← ((Frame.prod S S R).pi α).rdim_times_eq_finrank_mul]
  exact rdim_inf_sub_rdim_inf_le (by exact iInf_mono fun _ => inf_le_inf_right _ (Submodule.comap_mono l)) _

theorem thickDiagonalProduct_excess (W : Problem S R α) {J'} (l : J ≤ J') (u) : letI D := Submodule.map₂ (mk ..) (S.sections g) (S.sections h)
    rdim R (thickDiagonalProduct h J' (W.sol u g)) - rdim R (thickDiagonalProduct h J (W.sol u g)) ≤ card α * (finrank Qbar ↥(D ⊓ J'.restrictScalars Qbar) - finrank Qbar ↥(D ⊓ J.restrictScalars Qbar) : ℝ) := by
  set D := Submodule.map₂ (mk ..) (S.sections g) (S.sections h)
  have : FiniteDimensional Qbar D := Module.Finite.iff_fg.2 (((S.var Qbar).prod (S.var Qbar)).fg_deg (g, h))
  have fin (U) : FinDim R (inside R α (D ⊓ U)) := inferInstanceAs (FinDim R (Submodule.pi ..))
  have this (J) : thickDiagonalProduct h J (W.sol u g) = inside R α (D ⊓ J.restrictScalars Qbar) ⊓ ((Frame.prod S S R).pi α).times h (W.sol u g) :=
    le_antisymm (fun t m => ⟨mem_inside.2 fun a μ => ⟨(Submodule.mem_map_equiv (e := (iso S S).toLinearEquiv) D).1 ((sections_prod (Sum.elim g h)).le ((mem_tens (R := R)).1
      ((sections_eq _).ge ((Frame.mem_times ..).2 fun φ => ((Frame.mem_times ..).1 m.1 φ).imp (·.1 a trivial) fun k z => congrFun (k z) a)) μ)), mem_inside.1 m.2 a μ⟩, m.1⟩)
      fun t m => ⟨m.2, mem_inside.2 (mem_inside.1 m.1 · · |>.2)⟩
  rw [this, this]
  refine (rdim_inf_sub_rdim_inf_le (A := inside R α (D ⊓ J.restrictScalars Qbar)) (B := inside R α (D ⊓ J'.restrictScalars Qbar)) (by exact fun t m => mem_inside.2 fun a μ => (mem_inside.1 m a μ).imp_right (l ·)) _).trans_eq ?_
  have this (U) : rdim R (inside R α (D ⊓ U)) = card α * finrank Qbar ↥(D ⊓ U) := by
    rw [inside, GaussianVarieties.rdim_pi_univ_eq_sum, rdim_tens_eq_finrank_mul, ← (iso S S).toLinearEquiv.finrank_map_eq (D ⊓ U)]; simp
  rw [this, this, mul_sub]

local notation "𝕏" => Blocks.var S Qbar

theorem exists_syzygy (P : Jets.GradedSubspaceAction (fun g => ((𝕏).deg g : Set (𝕏).A)) R (α → R ⊗[Qbar] S.Ring)) (act : P.act = mul R α (A := S.Ring)) (J) : ∃ N, IsSyzygy (X := 𝕏) J P N ∧
    (∀ d, rlen R (N.deg d) = rdim R (thickDiagonalProduct d.2 J (P.deg d.1))) ∧ ∀ {σ : Type} [LinearOrder σ] (x : σ → _) w d,
      N.defect x (fun _ => w) d = Omega.hom (fun j => mul R α (iso S S (x j))) fun U => thickDiagonalProduct (d + U.card • w).2 J (P.deg (d + U.card • w).1) := by
  classical
  let Φ := (Frame.prod S S R).pi α
  obtain ⟨j, hj⟩ : ∃ j : (α → R ⊗[Qbar] S.Ring) ⊗[Qbar] S.Ring ≃ₗ[R] _, ∀ v y, j (v ⊗ₜ y) = Φ.ins y v :=
    ⟨({ piLeft Qbar S.Ring fun _ : α => R ⊗[Qbar] S.Ring with map_smul' r z := z.inductionOn (by simp [smul_tmul', funext_iff]) (by simp +contextual) } : _ ≃ₗ[R] _) ≪≫ₗ
      .piCongrRight fun _ => AlgebraTensorModule.assoc Qbar Qbar R .. ≪≫ₗ (iso S S).toLinearEquiv.baseChange .., fun v y => funext fun a => by
        simp [Φ, Frame.pi]; exact (v a).inductionOn (by simp) (by simp +contextual [add_tmul])⟩
  have key (a b v y) : mul R α (iso S S (a ⊗ₜ b)) (Φ.ins y v) = Φ.ins (b * y) (mul R α a v) := funext fun k => by
    simp [Φ, Frame.pi]; exact (v k).inductionOn (by simp [← map_mul, mul_comm]) (by simp +contextual [add_mul])
  have span (h A) : Φ.times h A = .span R (.image2 (fun v y => Φ.ins y v) A (S.sections h)) := le_antisymm (by
    rw [Φ.times_eq]; rintro _ ⟨v, m, rfl⟩; rw [Frame.emb, LinearMap.sum_apply]
    exact sum_mem fun p _ => Submodule.subset_span ⟨_, m p trivial, _, (S.basis h p).2, rfl⟩) <| Submodule.span_le.2 <| Set.image2_subset_iff.2 fun v m y k =>
      (Φ.mem_times h).2 fun φ => by rw [Φ.coeff_insert_eq_smul]; exact ⟨A.smul_of_tower_mem _ m, fun z => by rw [z y k, zero_smul]⟩
  have ideal (f t) (h : f ∈ J ∨ t ∈ inside R α (J.restrictScalars Qbar)) : mul R α (iso S S f) t ∈ inside R α (J.restrictScalars Qbar) := mem_inside.2 fun a μ => by
    rw [Omega.mul_apply, show left μ (t a * 1 ⊗ₜ iso S S f) = left μ (t a) * iso S S f from (t a).inductionOn (by simp) (by simp +contextual [add_mul]), map_mul, AlgEquiv.symm_apply_apply]
    exact h.elim (J.mul_mem_left _) (J.mul_mem_right _ <| mem_inside.1 · a μ)
  let N : Jets.GradedSubspaceAction (fun g => (((𝕏).prod 𝕏).deg g : Set ((𝕏).prod 𝕏).A)) R _ := {
    deg d := (thickDiagonalProduct d.2 J (P.deg d.1)).map j.symm.toLinearMap
    act := j.symm.conjRingEquiv.toRingHom.comp ((mul R α).comp (iso S S).toRingHom)
    act_mem := by
      rintro g h f _ k ⟨t, m, rfl⟩
      refine ⟨mul R α (iso S S f) t, ⟨?_, ideal _ _ (.inr m.2)⟩, congrArg (j.symm <| mul R α _ ·) (j.apply_symm_apply t).symm⟩
      refine Omega.prod_induction (p := fun f => mul R α (iso S S f) t ∈ Φ.times _ _) k (by simp) (fun a b u v => ?_) (by simp +contextual [add_mem])
      refine (Submodule.span_le (p := (Φ.times (g + h).2 (P.deg (g + h).1)).comap (mul R α (iso S S (a ⊗ₜ b))))).2 (Set.image2_subset_iff.2 fun x m y k => ?_) ((span ..).le m.1)
      exact (span ..).ge (Submodule.subset_span ⟨_, act ▸ P.act_mem u m, _, (𝕏).mul_mem v k (add_comm ..), (key ..).symm⟩)
    finite d := have := FinDim.mk (P.finite d.1); FinDim.ne_top }
  have hN (f : ((𝕏).prod 𝕏).A) (z) : j (N.act f z) = mul R α (iso S S f) (j z) := j.apply_symm_apply _
  refine ⟨N, ⟨fun a b m y => j.injective (by erw [hN, hj, hj, key, act]; rfl), fun c m => act ▸ funext fun a => (congrArg (m a * ·)
    (Algebra.TensorProduct.algebraMap_apply' c).symm).trans (mul_const ..), fun g h => (Submodule.map_inf _ j.symm.injective).trans (congrArg₂ _ ?_ (le_antisymm ?_ ?_))⟩, fun d => (realModuleDim_congr (j.symm.submoduleMap _)).symm,
    fun x w d => (defect_eq_hom ..).trans (Omega.hom_map j.symm.injective (fun i v => j.injective (by erw [hN]; simp)) _)⟩
  · erw [span, Submodule.map_span, Set.image_image2]; simp [← hj]; rfl
  · rw [Submodule.map_le_iff_le_comap, inside, ← Submodule.iSup_map_single]
    refine iSup_le fun a => ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine z.inductionOn ?_ fun _ _ a b => by simpa only [map_add] using add_mem a b
    rintro r ⟨_, f, m, rfl⟩
    refine Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem m ⟨j.symm (Pi.single a (r ⊗ₜ 1)), j.injective (funext fun b => ?_)⟩)
    erw [hN]; by_cases e : b = a <;> simp [e]
  · exact iSup₂_le fun f m => Set.range_subset_iff.2 fun z => ⟨_, ideal f (j z) (.inl m), j.symm_apply_eq.2 (hN ..).symm⟩

variable (n) in
abbrev thickDiagonalSolutions (W : Problem S R α) (d : (S.prod S).ι → ℤ) := thickDiagonalProduct (d ∘ .inr) ((S.embedded Qbar).thick (S.units n)) (W.sol (S.units n) (d ∘ .inl))

variable (n) in
def thickDiagonalHom (W : Problem S R α) (d : (S.prod S).ι → ℤ) : ℝ :=
  Omega.hom (mul R α <| axis (S.prod S) n ·) fun U => thickDiagonalSolutions n W fun k => d k + U.card * ((S.prod S).units n k : ℕ)

set_option maxHeartbeats 800000 in
variable (S R) in
theorem thickDiagonalHom_le : ∀ᶠ c : ℕ in atTop, ∀ B : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ n > 0, ∀ {α : Type} [Fintype α] (W : Problem S R α) (g : S.ι → ℤ) ε,
    (∀ q ≤ m, W.homology (S.units n) (fun k => g k + q * (S.units n k : ℕ)) ≤ ε) → ∀ h ∈ Set.Icc (S.degree n c) (S.degree n B),
      thickDiagonalHom n W (Sum.elim (fun k => g k + c * (S.units n k : ℕ)) h) ≤ C * S.volume n * ε := by
  classical
  obtain ⟨c, H⟩ := defect_syzygy 𝕏
  filter_upwards [eventually_ge_atTop c] with t l B
  obtain ⟨t, rfl⟩ := exists_add_of_le l
  let σ := Fin (S.width + 1) ×ₗ Fin (S.width + 1)
  let r := card (Fin ((S.prod S).width + 1)) + card σ + (card σ + card (Fin (S.width + 1)))
  obtain ⟨m, C, H⟩ := H (B + r)
  refine ⟨t + r + m, loss σ 1 * 2 ^ card (Fin ((S.prod S).width + 1)) * 4 ^ card σ * (2 * loss (Fin (S.width + 1)) 1) * C, fun n pos α _ W g ε small h k => ?_⟩
  replace k := Omega.exists_natural k
  obtain ⟨w, k, rfl⟩ := k
  obtain ⟨N, syz, -, eq⟩ := exists_syzygy (module W (S.units n)) rfl ((S.embedded Qbar).thick (S.units n))
  let U := (S.embedded Qbar).unit (S.units n)
  let G : (𝕏).G := g
  have hx (j) : N.Raises (U, 0) (((𝕏).fst 𝕏).ring (axis S n j)) := N.raises (((𝕏).fst 𝕏).map_mem (((S.embedded Qbar).axes (S.units n)).mem j))
  have hy (j) : N.Raises (0, U) (((𝕏).snd 𝕏).ring (axis S n j)) := N.raises (((𝕏).snd 𝕏).map_mem (((S.embedded Qbar).axes (S.units n)).mem j))
  let z := (Embedded.prod (e := S.embedded Qbar) (e' := S.embedded Qbar)).axes ((S.prod S).units n)
  replace eq := eq z.val z.deg (G + (c + t) • U, (S.embedded Qbar).unit w)
  simp only [show ∀ j, iso S S (z.val j) = axis (S.prod S) n j from fun _ => iso_reduce _] at eq
  refine eq.ge.trans
    ((N.defect_le (c := 1) (fun j : σ => (hx (ofLex j).1).mul (hy (ofLex j).2)) (N.raises <| z.mem ·) (fun j => ?_) fun T q l =>
      N.defect_segre (ε := C * S.volume n * ε) hx hy ofLex.surjective fun a la b lb => ?_).trans_eq (by ring))
  · obtain ⟨i, e⟩ := (exists_axes S S).2 (ofLex j).1 (ofLex j).2
    exact ⟨i, 1, N.raises ((congrArg ((𝕏).prod 𝕏).deg (show (0 : (𝕏).G × (𝕏).G) = 1 • ((U, 0) + (0, U)) - (U, U) by simp)).le ((𝕏).prod 𝕏).one_mem), by
      rw [pow_one, mul_one]; exact (iso S S).injective ((map_mul ..).trans ((e n).symm.trans (iso_reduce _).symm))⟩
  have := T.card_le_univ
  have H := H ⟨_, _, S.units_pos pos, le_rfl⟩ _ _ _ N syz (G + (c + t + T.card + q + a) • U) ε (fun p l => ((defect_module ..).trans (congrArg (W.homology _ ·)
    (show _ = G + (t + T.card + q + a + p) • U by module))).trans_le (small _ (by omega))) (w + (T.card + q + b) • S.units n)
    ⟨le_add_right (.trans (fun _ => Nat.mul_le_mul_right _ le_self_add) k.1), add_smul B r (S.units n) ▸ add_le_add k.2 fun _ => Nat.mul_le_mul_right _ (by omega)⟩
  rw [show (_ + _ + _ + _ + _ : ((𝕏).prod 𝕏).G) = (G + (c + t + T.card + q + a) • U, (S.embedded Qbar).unit (w + (T.card + q + b) • S.units n)) by
    rw [Finset.sum_const, Class.unit_add, Class.unit_nsmul]
    exact Prod.ext (show G + _ + T.card • U + q • (U + 0) + a • U + b • 0 = _ by module) (show _ + T.card • U + q • (0 + U) + a • 0 + b • U = _ + _ • U by module)]
  simpa only [Size.vol, Blocks.cast_units, ← S.cast_volume] using! H

theorem defect_image {A G σ V V' : Type} [CommRing A] [AddCommGroup G] [Fintype σ] [LinearOrder σ] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {forms : G → Set A}
    (P K : Jets.GradedSubspaceAction forms R V) (Q : Jets.GradedSubspaceAction forms R V') (φ : V →ₗ[R] V') (comm : ∀ f v, φ (P.act f v) = Q.act f (φ v)) (act : K.act = P.act)
    (ker : ∀ d, K.deg d = P.deg d ⊓ φ.ker) (im : ∀ d, Q.deg d = (P.deg d).map φ) {x : σ → A} {u} (h : ∀ j, P.Raises u (x j)) (g) :
    Q.defect x (fun _ => u) g ≤ P.defect x (fun _ => u) g + K.defect x (fun _ => u) g := by
  have := fun d => FinDim.mk (P.finite d)
  have := (Omega.homology_three (d := kos (P.act <| x ·)) (d' := kos (Q.act <| x ·)) (g := φ.compLeft _) (B := .pi .univ fun T => P.deg (g + T.card • u))
    (fun v _ => (kos_comp (fun _ => comm _) v).symm) (by intros; exact kos_kos (fun _ _ => P.commute ..) _) (by
      rintro _ ⟨v, m, rfl⟩ T -
      rw [kos_apply]
      exact Submodule.sum_mem _ fun j k => zsmul_mem ((h j).mem (m _ trivial) (by rw [← Finset.card_erase_add_one k, succ_nsmul, add_assoc])) _)).2
  simp only [defect_eq_hom, act, ker, im]
  rwa [map_pi, show _ ⊓ (φ.compLeft _).ker = Submodule.pi .univ fun T : Finset σ => P.deg (g + T.card • u) ⊓ φ.ker by ext; simp [funext_iff, forall_and]] at this

set_option maxHeartbeats 400000 in
variable (S R) in
theorem thick_exact : ∀ᶠ c : ℕ in atTop, ∀ B : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ n > 0, ∀ {α β : Type} [Fintype α] [Fintype β] (W : Problem S R α) (W' : Problem S R β) u (g : S.ι → ℤ) ε,
    (∀ q ≤ m, letI d (k) := g k + q * (S.units n k : ℕ); Problem.homology (W ∪ W'.comap u) (S.units n) d + Problem.homology (W ∪ .ker u) (S.units n) d ≤ ε) →
    ∀ h ∈ Set.Icc (S.degree n c) (S.degree n B), letI d (k) := g k + c * (S.units n k : ℕ)
      rdim R (thickDiagonalSolutions n (W ∪ .ker u) (Sum.elim d h)) + rdim R (thickDiagonalSolutions n W' (Sum.elim d h)) - rdim R (thickDiagonalSolutions n (W ∪ W'.comap u) (Sum.elim d h)) ≤ C * S.volume n * ε +
        finrank Qbar (S.sections h) * (rdim R (Problem.sol (W ∪ .ker u) (S.units n) d) + rdim R (W'.sol (S.units n) d) - rdim R (Problem.sol (W ∪ W'.comap u) (S.units n) d)) := by
  classical
  obtain ⟨c, H⟩ := exact_syzygy 𝕏
  filter_upwards [eventually_ge_atTop c] with t l B
  obtain ⟨t, rfl⟩ := exists_add_of_le l
  obtain ⟨m, C, H⟩ := H B
  refine ⟨t + m, C, fun n pos α β _ _ W W' u g ε small h k => ?_⟩
  replace k := Omega.exists_natural k
  obtain ⟨w, k, rfl⟩ := k
  let U := (S.embedded Qbar).unit (S.units n)
  let G : (𝕏).G := g
  let P := module (W ∪ W'.comap u) (S.units n)
  have comm (f : S.Ring) (v) : Omega.times S u (mul R α f v) = mul R β f (Omega.times S u v) := funext fun _ => by
    simp only [Omega.times_apply, Omega.mul_apply, Finset.sum_mul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let Q : Jets.GradedSubspaceAction (fun g => ((𝕏).deg g : Set (𝕏).A)) R _ := ⟨fun d => (P.deg d).map (Omega.times S u), mul R β (A := S.Ring),
    by rintro _ _ _ _ k ⟨v, m, rfl⟩; exact ⟨_, P.act_mem k m, comm ..⟩, fun d => have := FinDim.mk (P.finite d); FinDim.ne_top⟩
  have ker (d) : Problem.sol (W ∪ .ker u) (S.units n) d = P.deg d ⊓ (Omega.times S u).ker := by
    rw [Omega.sol_ker _ _ (S.units_pos pos), show P.deg d = _ from Omega.sol_comap .., inf_assoc (W.sol _ d), inf_of_le_right (LinearMap.ker_le_comap _)]
  obtain ⟨N', a, da, -⟩ := exists_syzygy (module (W ∪ .ker u) (S.units n)) rfl ((S.embedded Qbar).thick (S.units n))
  obtain ⟨N, b, db, -⟩ := exists_syzygy P rfl ((S.embedded Qbar).thick (S.units n))
  obtain ⟨N'', e, de, -⟩ := exists_syzygy Q rfl ((S.embedded Qbar).thick (S.units n))
  replace H := H ⟨_, _, S.units_pos pos, le_rfl⟩ _ _ _ _ _ _ _ _ _ a b e _ rfl comm ker (fun _ => rfl) (G + (c + t) • U) ε (fun q l => ?_) w ⟨.trans (fun _ => Nat.mul_le_mul_right _ le_self_add) k.1, k.2⟩
  · simp only [da, db, de, Size.vol, Blocks.cast_units, ← S.cast_volume] at H
    have := FinDim.mk (P.finite (G + (c + t) • U))
    have A := thickDiagonalProduct_sub (h := (w ·)) (J := (S.embedded Qbar).thick (S.units n)) (A := (P.deg (G + (c + t) • U)).map (Omega.times S u)) (B := W'.sol (S.units n) (G + (c + t) • U))
      (Submodule.map_le_iff_le_comap.2 ((Omega.sol_comap ..).trans_le inf_le_right))
    have B := realModuleDim_inf_ker_add_map (Omega.times S u) (P.deg (G + (c + t) • U))
    rw [← ker] at B
    exact (by intros; subst_vars; linarith : ∀ {a b c d e f x y z t : ℝ}, a + d ≤ c + e → b - d ≤ f * (y - t) → x + t = z → a + b - c ≤ e + f * (x + y - z)) H A B
  have s := small (t + q) (by omega)
  rw [show G + (c + t) • U - c • _ + q • _ = G + (t + q) • U by module]
  refine ⟨(defect_module ..).trans_le (le_of_add_le_of_nonneg_right s Problem.homology_nonneg), (defect_module ..).trans_le (le_of_add_le_of_nonneg_left s Problem.homology_nonneg), .trans ?_ s⟩
  exact (defect_image P (module (W ∪ .ker u) (S.units n)) Q (Omega.times S u) comm rfl ker (fun _ => rfl) (P.raises <| ((S.embedded Qbar).axes (S.units n)).mem ·) _).trans_eq
    (congrArg₂ _ (defect_module ..) (defect_module ..))

end GaussianVarieties.Product
