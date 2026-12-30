import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.OpenLattices

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite

variable {K : Lin} [Tensor K] [ValuedField K] {ι α β : Type} {S : Set Site} {t : ℝ} {u w : α → Bop K} {v : ι → α → Bop K}

protected theorem IsOff.zero : IsOff S (0 : α → Bop K) := fun _ => .zero

protected theorem IsOff.add (h : IsOff S u) (k : IsOff S w) : IsOff S (u + w) := fun a => (h a).add (k a)

protected theorem IsOff.neg (h : IsOff S u) : IsOff S (-u) := fun a => (h a).neg

protected theorem IsOff.smul (h : IsOff S u) {c : Bop K} (o : c.On Sᶜ) : IsOff S (op c • u) := fun a => (h a).mul o

variable [Datum] {N N' N₀ N₁ : Submodule (UnitBallSubring₆ K) (α → Bop K)} {P : Submodule (UnitBallSubring₆ K) (β → Bop K)} {f : (α → Bop K) →ₗ[UnitBallSubring₆ K] β → Bop K}

theorem isOff_colMap [Fintype ι] (o : ∀ k, IsOff S (v k)) {c} (p : IsOff S c) : IsOff S (colMap v c) := fun a => by
  rw [colMap_apply]; exact .sum fun k _ => (o k a).mul (p k)

theorem isOff_mulPower : IsOff S (mulPower K _ t w) ↔ IsOff S w := by
  refine ⟨fun h => ?_, fun h => h.smul (Bop.on_power ..)⟩
  have := h.smul ((Bop.on_power Sᶜ t).of_mul_eq_one (Bop.power K t).mul_inv)
  rwa [mulPower_apply, ← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul] at this

theorem exists_isKernel_off [Fintype ι] (c : S.Countable) (o : ∀ k, IsOff S (v k)) : ∃ e, (∀ j, IsOff S (e j)) ∧ IsKernel (K := K) v e := by
  have k (d : ι → Bop K) : (column d).range ≤ ⨅ a, (matMap fun k (_ : Unit) => v k a).ker ↔ colMap v d = 0 := by
    rw [le_iInf_iff, funext_iff]
    refine forall_congr' fun a => ?_
    rw [← Lin.Map.image_le_iff, ← Lin.Map.image_comp, ← column_colMap, ← mem_cols_sub, Lax.map_bot, cols_bot, Submodule.mem_bot, funext_iff]
    simp only [colMap_apply, Pi.zero_apply, forall_const]
  obtain ⟨e, p, a, b, d⟩ := exists_proj_matrix c (X := ⨅ a, (matMap fun k (_ : Unit) => v k a).ker)
    (on_iInf fun a => Class.relPreimage _ (on_matMap fun k _ => o k a) (Class.bot _))
  simp only [k] at b d
  exact ⟨e, p, a, b, d⟩

theorem exists_coeff_off [Fintype ι] (c : S.Countable) (o : ∀ k, IsOff S (v k)) (p : IsOff S w) (m : w ∈ Submodule.span (UnitBallSubring₆ K) (.range v)) :
    ∃ d, IsOff S d ∧ (∀ k, ‖d k‖ ≤ 1) ∧ colMap v d = w := by
  obtain ⟨d, l, k⟩ := (map_comb v).ge m
  obtain ⟨e, q, h⟩ := exists_isKernel_off c (v := Sum.elim v fun _ : Unit => -w) (Sum.forall.2 ⟨o, fun _ => p.neg⟩)
  have i (d) : colMap e (Sum.elim d 1) = Sum.elim d 1 ↔ colMap v d = w := by
    refine Iff.trans ⟨fun k => ?_, h.fixed _⟩ (by rw [comb_elim, comb_apply fun _ : Unit => -w]; simp [add_neg_eq_zero])
    rw [← k, apply_comb, funext h.zero]; simp
  obtain ⟨g, a, b⟩ := Bop.exists_perm_off c (Function.uncurry e) (fun j => q j.1 j.2) d
  refine ⟨fun k => g • d k, b, by simpa using mem_cols_zero.1 l, (i _).1 (funext fun j => ?_)⟩
  have r (j) : Sum.elim (fun k => g • d k) (1 : Unit → Bop K) j = g • Sum.elim d 1 j := by cases j <;> simp
  rw [r, ← congrFun ((i d).2 k) j, colMap_apply, colMap_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_mul', r]; exact congrArg (· * _) (a (k, j)).symm

theorem IsOff.exists_colMap (p : IsOff S w) (c : S.Countable) {T : Set (α → Bop K)} (o : ∀ v ∈ T, IsOff S v) (m : w ∈ Submodule.span (UnitBallSubring₆ K) T) :
    ∃ (n : ℕ) (v : Fin n → α → Bop K) (d : _), (∀ k, v k ∈ T) ∧ IsOff S d ∧ (∀ k, ‖d k‖ ≤ 1) ∧ colMap v d = w := by
  obtain ⟨n, d, v, e⟩ := Submodule.mem_span_set'.1 m
  obtain ⟨d, h⟩ := exists_coeff_off c (fun k => o _ (v k).2) p ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨d, e⟩)
  exact ⟨n, _, d, fun k => (v k).2, h⟩

theorem offLat_openLat [Finite ι] {v : ι → α → Bop K} (o : ∀ k, IsOff S (v k)) : OffLat S (openLat K v) :=
  let ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  ⟨n, v ∘ e.symm, fun _ => o _, by rw [openLat, e.symm.surjective.range_comp]; rfl⟩

theorem mulPower_mem_openLat (p : 0 < t) (k) : mulPower K _ t (v k) ∈ openLat K v := deep_le_latticeInterior p (Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩))

private theorem isOff_apply (o : ∀ k, IsOff S (v k)) (h : ∀ w ∈ openLat K v, IsOff S w → IsOff S (f w)) (k) : IsOff S (f (v k)) := by
  rw [← isOff_mulPower (t := 1), mulPower_apply, ← integral_linear_map_smul_operator]; exact h _ (mulPower_mem_openLat one_pos k) (isOff_mulPower.2 (o k))

namespace OffLat

theorem isLat : OffLat S N → IsLat N := fun ⟨_, v, _, e⟩ => e ▸ isLat_openLat v

theorem genOff (h : OffLat S N) : GenOff S N := by
  obtain ⟨n, v, o, rfl⟩ := h
  refine iSup_le fun t => (Submodule.map_span ..).trans_le (Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨mulPower_mem_openLat t.2 k, isOff_mulPower.2 (o k)⟩

protected theorem bot : OffLat S (⊥ : Submodule (UnitBallSubring₆ K) (α → Bop K)) := ⟨0, 0, nofun, by simp [openLat, Set.range_eq_empty]⟩

protected theorem sup (h : OffLat S N) (k : OffLat S N') : OffLat S (N ⊔ N') := by
  obtain ⟨⟨_, v, o, rfl⟩, _, w, p, rfl⟩ := And.intro h k
  rw [← openLat_elim]; exact offLat_openLat (Sum.forall.2 ⟨o, p⟩)

protected theorem map (h : OffLat S N) (o : ∀ v ∈ N, IsOff S v → IsOff S (f v)) : OffLat S (N.map f) := by
  obtain ⟨n, v, p, rfl⟩ := h
  exact ⟨n, _, isOff_apply p o, (map_openLat f v).symm⟩

protected theorem deep (h : OffLat S N) (t) : OffLat S (deep t N) := h.map fun _ _ => isOff_mulPower.2

theorem inf_comap (c : S.Countable) (h : OffLat S N) (k : OffLat S P) (o : ∀ v ∈ N, IsOff S v → IsOff S (f v)) : OffLat S (N ⊓ P.comap f) := by
  obtain ⟨⟨_, v, p, rfl⟩, _, w, q, rfl⟩ := And.intro h k
  obtain ⟨e, r, h⟩ := exists_isKernel_off c (v := Sum.elim (fun k => f (v k)) w) (Sum.forall.2 ⟨isOff_apply p o, q⟩)
  rw [openLat, openLat, comap_latticeInterior, ← submoduleInterior_inf, h.inf_comap]
  exact offLat_openLat fun j => isOff_colMap p fun _ => r j _

theorem inf_ker (c : S.Countable) (h : OffLat S N) (o : ∀ v ∈ N, IsOff S v → IsOff S (f v)) : OffLat S (N ⊓ LinearMap.ker f) := h.inf_comap c .bot o

protected theorem inf (c : S.Countable) (h : OffLat S N) (k : OffLat S N') : OffLat S (N ⊓ N') := h.inf_comap (f := .id) c k fun _ _ o => o

theorem exists_cols [Fintype α] : OffLat S N → ∃ Y : K.Mod α, Lies Sᶜ Y ∧ Y ≲ ball 0 ∧ opn (cols Y) = N := fun ⟨_, v, o, e⟩ =>
  ⟨_, Lies.act (lies_ball _ 0) (on_matMap o), matMap_within v .rfl, by rwa [← span_eq_cols]⟩

end OffLat

theorem offLat_cols [Fintype α] (c : S.Countable) {Y : K.Mod α} (o : Lies Sᶜ Y) (b : Y ≲ ball 0) : OffLat S (opn (cols Y)) := by
  obtain ⟨v, o, rfl⟩ := exists_matMap_off c o b
  rw [← span_eq_cols]; exact offLat_openLat ‹_›

theorem OffPair.exists_finite (c : S.Countable) (h : OffPair S N₀ N₁) : ∃ (n : ℕ) (v : Fin n → α → Bop K) (P₀ P₁ : _), (∀ k, IsOff S (v k)) ∧
    OffPair S P₀ P₁ ∧ P₀.map (colMap v) = N₀ ∧ P₀ ⊓ N₁.comap (colMap v) = P₁ := by
  obtain ⟨n, v, o, e⟩ := h.top
  have p := offLat_cols c (Y := (ball 0 : K.Mod (Fin n))) (lies_ball ..) .rfl
  rw [openLat, ← map_comb, ← map_latticeInterior] at e
  exact ⟨n, v, _, _, o, ⟨p, p.inf_comap c h.bot fun _ _ => isOff_colMap o, inf_le_left, .inf (.of_le le_rfl) (shallow_map.1 (e ▸ h.shallow))⟩, e, rfl⟩

end SteinbergRankThree.Bundles
