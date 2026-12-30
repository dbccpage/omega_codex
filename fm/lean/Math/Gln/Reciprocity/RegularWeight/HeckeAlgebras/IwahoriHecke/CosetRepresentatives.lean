import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.PowerSubgroupFixedVectors

section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

theorem mem_fixedVectors_iff_forall {J : Subgroup 𝒢} {x : N} : x ∈ fixedVectors₂ ρ J ↔ ∀ u ∈ J, ρ u x = x := by
  simp [fixedVectors₂, Submodule.mem_iInf, sub_eq_zero]

theorem fixedVectors_le_of_le {J J' : Subgroup 𝒢} (h : J ≤ J') : fixedVectors₂ ρ J' ≤ fixedVectors₂ ρ J := fun _ hx =>
  (mem_fixedVectors_iff_forall ρ).2 fun u hu => (mem_fixedVectors_iff_forall ρ).1 hx u (h hu)

def IsDoubleCosetTransversal₄ (U V : Subgroup 𝒢) (g : 𝒢) (X : Finset 𝒢) : Prop :=
  (∀ x ∈ X, x ∈ U) ∧ ∀ u ∈ U, ∃! x, x ∈ X ∧ g⁻¹ * (x⁻¹ * u) * g ∈ V

variable {U V : Subgroup 𝒢} {g : 𝒢} {X : Finset 𝒢}

theorem term_eq {x : N} (hx : x ∈ fixedVectors₂ ρ V) (y z : U) (h : y⁻¹ * z ∈ TameTaylorWilesSystems.cap U V g) :
    ρ ((z : 𝒢) * g) x = ρ ((y : 𝒢) * g) x := by
  have hk := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h
  have e : (z : 𝒢) * g = ((y : 𝒢) * g) * (g⁻¹ * ((y⁻¹ * z : U) : 𝒢) * g) := by
    simp [mul_assoc]
  rw [e, map_mul, Module.End.mul_apply, (mem_fixedVectors_iff_forall ρ).1 hx _ hk]

theorem fin_of_reps (hX : IsDoubleCosetTransversal₄ U V g X) : Finite (U ⧸ TameTaylorWilesSystems.cap U V g) := by
  refine Finite.of_surjective (fun x : X => (QuotientGroup.mk (⟨x, hX.1 x x.2⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g)) ?_
  intro c
  induction c using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 u u.2
  exact ⟨⟨x, hxX⟩, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 (by simpa using hx))⟩

theorem heckeOperator_eq_sum_out [Fintype (U ⧸ TameTaylorWilesSystems.cap U V g)] (x : N) :
    hkG ρ U V g x = ∑ c : U ⧸ TameTaylorWilesSystems.cap U V g, ρ ((c.out : 𝒢) * g) x := by
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem heckeOperator_eq_sum_of_isDoubleCosetTransversal (hX : IsDoubleCosetTransversal₄ U V g X) {x : N} (hx : x ∈ fixedVectors₂ ρ V) :
    hkG ρ U V g x = ∑ y ∈ X, ρ (y * g) x := by
  have := fin_of_reps hX
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [heckeOperator_eq_sum_out]
  symm
  refine Finset.sum_bij (fun y hy => (QuotientGroup.mk (⟨y, hX.1 y hy⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x1 h1 x2 h2 e
    have e' := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 (QuotientGroup.eq.1 e)
    obtain ⟨y, -, hy⟩ := hX.2 x2 (hX.1 x2 h2)
    have a1 := hy x1 ⟨h1, by simpa [mul_assoc] using e'⟩
    have a2 := hy x2 ⟨h2, by simpa using V.one_mem⟩
    rw [a1, a2]
  · intro c _
    induction c using QuotientGroup.induction_on with | H u => ?_
    obtain ⟨y, ⟨hyX, hy⟩, -⟩ := hX.2 u u.2
    exact ⟨y, hyX, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 (by simpa using hy))⟩
  · intro y hy
    exact (term_eq ρ hx ⟨y, hX.1 y hy⟩ (Quotient.out (QuotientGroup.mk (⟨y, hX.1 y hy⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g))
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)).symm

theorem heckeOperator_apply_mem_fixed [Finite (U ⧸ TameTaylorWilesSystems.cap U V g)] {x : N} (hx : x ∈ fixedVectors₂ ρ V) : hkG ρ U V g x ∈ fixedVectors₂ ρ U := by
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  let F : U → N := fun y => ρ ((y : 𝒢) * g) x
  have hF : ∀ y z : U, (QuotientGroup.mk y : U ⧸ TameTaylorWilesSystems.cap U V g) = QuotientGroup.mk z → F z = F y :=
    fun y z e => term_eq ρ hx y z (QuotientGroup.eq.1 e)
  rw [mem_fixedVectors_iff_forall]; intro u hu
  rw [heckeOperator_eq_sum_out, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) _ _ fun c => ?_
  have e1 : F ((MulAction.toPerm (⟨u, hu⟩ : U) c).out) = F (⟨u, hu⟩ * c.out) := by
    apply hF
    rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have e3 : ρ u (ρ ((c.out : 𝒢) * g) x) = F (⟨u, hu⟩ * c.out) := by
    simp only [F, Subgroup.coe_mul, mul_assoc, map_mul (f := ρ) u, Module.End.mul_apply]
  rw [e3, ← e1]

theorem reps_in {L : Subgroup 𝒢} (hLU : L ≤ U) (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g))
    (hfac : ∀ u ∈ U, ∃ x ∈ L, g⁻¹ * (x⁻¹ * u) * g ∈ V) :
    ∃ X : Finset 𝒢, IsDoubleCosetTransversal₄ U V g X ∧ ∀ x ∈ X, x ∈ L := by
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  choose nf hnN hnI using fun c : U ⧸ TameTaylorWilesSystems.cap U V g => hfac _ c.out.2
  have hout : ∀ (c : U ⧸ TameTaylorWilesSystems.cap U V g) (u : 𝒢) (hu : u ∈ U), c = QuotientGroup.mk ⟨u, hu⟩ →
      g⁻¹ * ((c.out : 𝒢)⁻¹ * u) * g ∈ V := by
    intro c u hu hc
    have h := QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans hc)
    have := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h
    simpa [mul_assoc] using this
  refine ⟨Finset.univ.image nf, ⟨fun x hx => ?_, fun u hu => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hLU (hnN c)
  · obtain ⟨c, hc⟩ : ∃ c : U ⧸ TameTaylorWilesSystems.cap U V g, c = QuotientGroup.mk ⟨u, hu⟩ := ⟨_, rfl⟩
    refine ⟨nf c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
    · have e : g⁻¹ * ((nf c)⁻¹ * u) * g =
          (g⁻¹ * ((nf c)⁻¹ * c.out) * g) * (g⁻¹ * ((c.out : 𝒢)⁻¹ * u) * g) := by group
      rw [e]; exact V.mul_mem (hnI c) (hout c u hu hc)
    · rintro x ⟨hx, hxu⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hx
      have : c' = c := by
        rw [hc, ← QuotientGroup.out_eq' c']
        refine QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)
        have e : g⁻¹ * ((c'.out : 𝒢)⁻¹ * u) * g =
            (g⁻¹ * ((nf c')⁻¹ * c'.out) * g)⁻¹ * (g⁻¹ * ((nf c')⁻¹ * u) * g) := by group
        have h := V.mul_mem (V.inv_mem (hnI c')) hxu
        rw [← e] at h
        simpa [mul_assoc] using h
      rw [this]
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hnN c

theorem reps_ex (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) : ∃ X : Finset 𝒢, IsDoubleCosetTransversal₄ U V g X := by
  obtain ⟨X, hX, -⟩ := reps_in (L := U) (V := V) (g := g) le_rfl hfin
    fun u hu => ⟨u, hu, by simpa using V.one_mem⟩
  exact ⟨X, hX⟩

theorem fin_iff {U V : Subgroup 𝒢} {g : 𝒢} : Finite (U ⧸ TameTaylorWilesSystems.cap U V g) ↔
    (V.map (MulAut.conj g).toMonoidHom).relIndex U ≠ 0 := by
  rw [Subgroup.relIndex, Subgroup.index_ne_zero_iff_finite]; rfl

end gen

section prod
variable {T ι : Type} [CommRing T] [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] {N : Type} [AddCommGroup N]
  [Module T N] (ρ : Representation T (∀ i, G i) N)

def locR (i : ι) : Representation T (G i) N := MonoidHom.comp ρ (MonoidHom.mulSingle G i)

theorem reps_pi {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} {X : ∀ i, Finset (G i)}
    (hX : ∀ i, IsDoubleCosetTransversal₄ (J i) (J' i) (g i) (X i)) :
    IsDoubleCosetTransversal₄ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g (Fintype.piFinset X) := by
  refine ⟨fun x hx i _ => (hX i).1 _ (Fintype.mem_piFinset.1 hx i), fun u hu => ?_⟩
  choose y hy hy' using fun i => (hX i).2 (u i) (hu i (Set.mem_univ i))
  refine ⟨y, ⟨Fintype.mem_piFinset.2 fun i => (hy i).1, fun i _ => (hy i).2⟩, ?_⟩
  rintro z ⟨hz, hzu⟩
  funext i
  exact hy' i _ ⟨Fintype.mem_piFinset.1 hz i, hzu i (Set.mem_univ i)⟩

theorem fin_pi {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} (h : ∀ i, Finite (J i ⧸ TameTaylorWilesSystems.cap (J i) (J' i) (g i))) :
    Finite (Subgroup.pi Set.univ J ⧸ TameTaylorWilesSystems.cap (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g) := by
  choose X hX using fun i => reps_ex (h i)
  exact fin_of_reps (reps_pi hX)

theorem heckeOperator_pi_eq_sum_transversals {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} {X : ∀ i, Finset (G i)}
    (hX : ∀ i, IsDoubleCosetTransversal₄ (J i) (J' i) (g i) (X i)) {x : N} (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ J')) :
    hkG ρ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g x = ∑ f ∈ Fintype.piFinset X, ρ (f * g) x :=
  heckeOperator_eq_sum_of_isDoubleCosetTransversal ρ (reps_pi hX) hx

theorem reps_self {G₀ : Type} [Group G₀] (U : Subgroup G₀) : IsDoubleCosetTransversal₄ U U 1 ({1} : Finset G₀) := by
  refine ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact U.one_mem, fun u hu => ⟨1, ⟨by simp, by simpa using hu⟩, ?_⟩⟩
  rintro y ⟨hy, -⟩
  exact Finset.mem_singleton.1 hy

theorem heckeOperator_pi_product_formula {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i}
    (hf : ∀ i, Finite (J i ⧸ TameTaylorWilesSystems.cap (J i) (J' i) (g i))) (i₀ : ι) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ J')) :
    hkG ρ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g x =
      hkG (locR ρ i₀) (J i₀) (J' i₀) (g i₀)
        (hkG ρ (Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (Subgroup.pi Set.univ J')
          (Function.update g i₀ 1) x) := by
  choose X hX using fun i => reps_ex (hf i)
  have hX' : ∀ i, IsDoubleCosetTransversal₄ (Function.update J i₀ (J' i₀) i) (J' i) (Function.update g i₀ 1 i)
      (Function.update X i₀ {1} i) := by
    intro i
    by_cases h : i = i₀
    · subst h; simpa using reps_self (J' i)
    · simpa [Function.update_of_ne h] using hX i
  have hfin := fin_of_reps (reps_pi hX')
  have hy := heckeOperator_apply_mem_fixed ρ hx (U := Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (g := Function.update g i₀ 1)
  have hy' : hkG ρ (Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (Subgroup.pi Set.univ J')
      (Function.update g i₀ 1) x ∈ fixedVectors₂ (locR ρ i₀) (J' i₀) := by
    refine (mem_fixedVectors_iff_forall _).2 fun u hu => (mem_fixedVectors_iff_forall ρ).1 hy _ fun i _ => ?_
    by_cases h : i = i₀
    · subst h; simpa using hu
    · simpa [Pi.mulSingle_eq_of_ne h] using Subgroup.one_mem _
  rw [heckeOperator_eq_sum_of_isDoubleCosetTransversal _ (hX i₀) hy', heckeOperator_pi_eq_sum_transversals ρ hX hx, heckeOperator_pi_eq_sum_transversals ρ hX' hx]
  simp only [map_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ => (f i₀, Function.update f i₀ 1)) (fun p _ => Function.update p.2 i₀ p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro f hf'
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hf' i₀, Fintype.mem_piFinset.2 fun i => ?_⟩
    by_cases h : i = i₀
    · subst h; simp
    · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.1 hf' i
  · rintro ⟨a, f⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases h : i = i₀
    · subst h; simpa using h1
    · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.1 h2 i
  · intro f _; simp
  · rintro ⟨a, f⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h3 : f i₀ = 1 := by simpa using Fintype.mem_piFinset.1 h2 i₀
    refine Prod.ext (by simp) ?_
    funext i
    by_cases h : i = i₀
    · subst h; simp [h3]
    · simp [Function.update_of_ne h]
  · intro f _
    simp only [locR, MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

end prod

section kone
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem mem_iwahori_iff_valuation {x : Gv v m} : x ∈ IwahoriSubgroup₃ v m ↔ (∀ i j, Valued.v (x.val i j) ≤ 1 ∧
    Valued.v ((x⁻¹).val i j) ≤ 1) ∧ ∀ i j : Fin m, j < i → Valued.v (x.val i j) < 1 :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx

theorem diag_one {y : Gv v m} (hy : y ∈ IwahoriSubgroup₃ v m) (j : Fin m) : Valued.v (y.val j j) = 1 :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.diag_unit TameTaylorWilesSystems.finIdx hy j

theorem valued_mul_lt_one_of_le_one_of_lt_one {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_mul_left ha _).trans_lt (by rwa [one_mul])

theorem valued_mul_lt_one_of_lt_one_of_le_one {a b : Fv v} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) < 1 := by
  rw [mul_comm]; exact valued_mul_lt_one_of_le_one_of_lt_one hb ha

theorem valued_add_lt_one₂ {a b : Fv v} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

theorem diag_mul {x y : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (hy : y ∈ IwahoriSubgroup₃ v m) (i : Fin m) :
    Valued.v ((x * y).val i i - x.val i i * y.val i i) < 1 := by
  have hx' := mem_iwahori_iff_valuation.1 hx
  have hy' := mem_iwahori_iff_valuation.1 hy
  have e : (x * y).val i i - x.val i i * y.val i i = ∑ k ∈ Finset.univ.erase i, x.val i k * y.val k i := by
    rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h | h
  · exact valued_mul_lt_one_of_lt_one_of_le_one (hx'.2 i k h) (hy'.1 k i).1
  · exact valued_mul_lt_one_of_le_one_of_lt_one (hx'.1 i k).1 (hy'.2 k i h)

theorem diag_inv {x : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (i : Fin m) :
    Valued.v ((x⁻¹).val i i * x.val i i - 1) < 1 := by
  have h := diag_mul ((IwahoriSubgroup₃ v m).inv_mem hx) hx i
  rw [inv_mul_cancel] at h
  have e : (1 : Gv v m).val i i = 1 := by simp
  rw [e, ← Valuation.map_neg] at h
  simpa using h

def IsDiagonalPowerModMaximal (M : ℕ) (g : Gv v m) : Prop := ∀ i, ∃ y : Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1

theorem dp_congr {g h : Gv v m} (hg : IsDiagonalPowerModMaximal M g) (e : ∀ i, Valued.v (h.val i i - g.val i i) < 1) : IsDiagonalPowerModMaximal M h := by
  intro i
  obtain ⟨y, hy, hy'⟩ := hg i
  refine ⟨y, hy, ?_⟩
  have := valued_add_lt_one₂ (e i) hy'
  simpa using this

theorem dp_one : IsDiagonalPowerModMaximal M (1 : Gv v m) := fun i => ⟨1, by simp, by simp⟩

theorem dp_mul {g h : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (hh : h ∈ IwahoriSubgroup₃ v m) (a : IsDiagonalPowerModMaximal M g) (b : IsDiagonalPowerModMaximal M h) : IsDiagonalPowerModMaximal M (g * h) := by
  intro i
  obtain ⟨y, hy, hy'⟩ := a i
  obtain ⟨z, hz, hz'⟩ := b i
  refine ⟨y * z, by rw [map_mul, hy, hz, one_mul], ?_⟩
  have e : (g * h).val i i - (y * z) ^ M = ((g * h).val i i - g.val i i * h.val i i) +
      (g.val i i * (h.val i i - z ^ M) + (g.val i i - y ^ M) * z ^ M) := by rw [mul_pow]; ring
  rw [e]
  refine valued_add_lt_one₂ (diag_mul hg hh i) (valued_add_lt_one₂ (valued_mul_lt_one_of_le_one_of_lt_one (diag_one hg i).le hz') (valued_mul_lt_one_of_lt_one_of_le_one hy' ?_))
  rw [map_pow, hz, one_pow]

theorem dp_inv {g : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (a : IsDiagonalPowerModMaximal M g) : IsDiagonalPowerModMaximal M g⁻¹ := by
  intro i
  obtain ⟨y, hy, hy'⟩ := a i
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  refine ⟨y⁻¹, by rw [map_inv₀, hy, inv_one], ?_⟩
  have hc : y ^ M * y⁻¹ ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
  have e : (g⁻¹).val i i - y⁻¹ ^ M = y⁻¹ ^ M * (((g⁻¹).val i i * g.val i i - 1) -
      (g⁻¹).val i i * (g.val i i - y ^ M)) := by
    linear_combination (-(g⁻¹).val i i) * hc
  have h1 : Valued.v (y⁻¹ ^ M) ≤ 1 := by rw [map_pow, map_inv₀, hy, inv_one, one_pow]
  rw [e, sub_eq_add_neg]
  exact valued_mul_lt_one_of_le_one_of_lt_one h1 (valued_add_lt_one₂ (diag_inv hg i) (by
    rw [Valuation.map_neg]; exact valued_mul_lt_one_of_le_one_of_lt_one ((mem_iwahori_iff_valuation.1 ((IwahoriSubgroup₃ v m).inv_mem hg)).1 i i).1 hy'))

theorem mem_iwahoriPowerSubgroup_iff_isDiagonalPower {g : Gv v m} : g ∈ IwahoriPowerSubgroup v m M ↔ g ∈ IwahoriSubgroup₃ v m ∧ IsDiagonalPowerModMaximal M g := by
  constructor
  · intro h
    refine Subgroup.closure_induction (p := fun g _ => g ∈ IwahoriSubgroup₃ v m ∧ IsDiagonalPowerModMaximal M g) (fun x hx => hx)
      ⟨(IwahoriSubgroup₃ v m).one_mem, dp_one⟩ (fun x y _ _ hx hy => ⟨(IwahoriSubgroup₃ v m).mul_mem hx.1 hy.1, dp_mul hx.1 hy.1 hx.2 hy.2⟩)
      (fun x _ hx => ⟨(IwahoriSubgroup₃ v m).inv_mem hx.1, dp_inv hx.1 hx.2⟩) h.2
  · exact fun h => ⟨h.1, Subgroup.subset_closure ⟨h.1, h.2⟩⟩

theorem iwahoriPowerSubgroup_le : IwahoriPowerSubgroup v m M ≤ IwahoriSubgroup₃ v m := inf_le_left

theorem iwahori_conj_mem_iwahoriPowerSubgroup {u g : Gv v m} (hu : u ∈ IwahoriSubgroup₃ v m) (hg : g ∈ IwahoriPowerSubgroup v m M) : u * g * u⁻¹ ∈ IwahoriPowerSubgroup v m M := by
  obtain ⟨hI, hD⟩ := mem_iwahoriPowerSubgroup_iff_isDiagonalPower.1 hg
  have hui := (IwahoriSubgroup₃ v m).inv_mem hu
  have hug := (IwahoriSubgroup₃ v m).mul_mem hu hI
  refine mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hug hui, dp_congr hD fun i => ?_⟩
  have e : (u * g * u⁻¹).val i i - g.val i i = ((u * g * u⁻¹).val i i - (u * g).val i i * (u⁻¹).val i i) +
      (((u * g).val i i - u.val i i * g.val i i) * (u⁻¹).val i i +
        g.val i i * ((u⁻¹).val i i * u.val i i - 1)) := by ring
  rw [e]
  exact valued_add_lt_one₂ (diag_mul hug hui i) (valued_add_lt_one₂ (valued_mul_lt_one_of_lt_one_of_le_one (diag_mul hu hI i) ((mem_iwahori_iff_valuation.1 hui).1 i i).1)
    (valued_mul_lt_one_of_le_one_of_lt_one (diag_one hI i).le (diag_inv hu i)))

theorem mem_iwahoriPowerSubgroup_of_sub_one_lt {g : Gv v m} (h : ∀ i j, Valued.v ((g.val - 1) i j) < 1) : g ∈ IwahoriPowerSubgroup v m M := by
  have hI : g ∈ IwahoriSubgroup₃ v m := by
    show g ∈ TameTaylorWilesSystems.Par v _
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.near_one h
  refine mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨hI, fun i => ⟨1, by simp, ?_⟩⟩
  simpa using h i i

theorem iwahori_le_integralGL₄ : IwahoriSubgroup₃ v m ≤ Kx v m := fun x hx => by
  rw [(TameTaylorWilesSystems.finIdx F v m (fun _ => 0) (fun _ => 0) 1).2.1 x]
  exact ⟨(mem_iwahori_iff_valuation.1 hx).1, fun i j h => absurd h (lt_irrefl _)⟩

theorem res_fin : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem res_eq {a b : v.adicCompletionIntegers F} (h : IsLocalRing.residue _ b = IsLocalRing.residue _ a) :
    Valued.v ((a : Fv v) - b) < 1 := by
  have h2 : a - b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
    (IsLocalRing.residue_eq_zero_iff _).1 (by rw [map_sub, h, sub_self])
  have h3 := (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Fv v) _)) (a := a - b)).1 h2
  simpa using h3

theorem inv_mul_mem_iwahoriPowerSubgroup₂ {x y : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (hy : y ∈ IwahoriSubgroup₃ v m)
    (h : ∀ i, Valued.v (y.val i i - x.val i i) < 1) : x⁻¹ * y ∈ IwahoriPowerSubgroup v m M := by
  have hxi := (IwahoriSubgroup₃ v m).inv_mem hx
  refine mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hxi hy, fun i => ⟨1, by simp, ?_⟩⟩
  have e2 : (x⁻¹ * y).val i i - 1 ^ M = ((x⁻¹ * y).val i i - (x⁻¹).val i i * y.val i i) +
      ((x⁻¹).val i i * (y.val i i - x.val i i) + ((x⁻¹).val i i * x.val i i - 1)) := by
    rw [one_pow]; ring
  rw [e2]
  exact valued_add_lt_one₂ (diag_mul hxi hy i) (valued_add_lt_one₂ (valued_mul_lt_one_of_le_one_of_lt_one ((mem_iwahori_iff_valuation.1 hxi).1 i i).1 (h i)) (diag_inv hx i))

def diagonalResidue (x : IwahoriSubgroup₃ v m) (i : Fin m) : IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  IsLocalRing.residue _ ⟨(x : Gv v m).val i i, ((mem_iwahori_iff_valuation.1 x.2).1 i i).1⟩

theorem valuation_sub_lt_one_of_diagonalResidue_eq {x y : IwahoriSubgroup₃ v m} {i : Fin m} (h : diagonalResidue x i = diagonalResidue y i) :
    Valued.v ((y : Gv v m).val i i - (x : Gv v m).val i i) < 1 :=
  res_eq (a := ⟨(y : Gv v m).val i i, ((mem_iwahori_iff_valuation.1 y.2).1 i i).1⟩)
    (b := ⟨(x : Gv v m).val i i, ((mem_iwahori_iff_valuation.1 x.2).1 i i).1⟩) h

theorem iwahoriPowerSubgroup_relIndex_iwahori_ne_zero : (IwahoriPowerSubgroup v m M).relIndex (IwahoriSubgroup₃ v m) ≠ 0 := by
  have := res_fin (v := v)
  have h : Finite (IwahoriSubgroup₃ v m ⧸ (IwahoriPowerSubgroup v m M).subgroupOf (IwahoriSubgroup₃ v m)) :=
    TameTaylorWilesSystems.ParahoricHeckeTheory.finite_quot _ (diagonalResidue (v := v) (m := m)) fun x y e => Subgroup.mem_subgroupOf.2
      (inv_mul_mem_iwahoriPowerSubgroup₂ x.2 y.2 fun i => valuation_sub_lt_one_of_diagonalResidue_eq (congrFun e i))
  exact Subgroup.index_ne_zero_iff_finite.2 h

theorem loc_fin {J J' : Subgroup (Gv v m)} (hJ : J ≤ Kx v m) (hJ' : IwahoriPowerSubgroup v m M ≤ J') (g : Gv v m) :
    Finite (J ⧸ TameTaylorWilesSystems.cap J J' g) := by
  rw [fin_iff]
  have h1 := fin_iff.1 (TameTaylorWilesSystems.finIdx F v m (fun _ => 0) (fun i => i.val) g).1
  have h2 : ((IwahoriPowerSubgroup v m M).map (MulAut.conj g).toMonoidHom).relIndex
      ((IwahoriSubgroup₃ v m).map (MulAut.conj g).toMonoidHom) ≠ 0 := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
    exact iwahoriPowerSubgroup_relIndex_iwahori_ne_zero
  have h3 := Subgroup.relIndex_ne_zero_trans h2 h1
  intro h4
  refine h3 (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.map_mono hJ') ?_)
  exact Subgroup.relIndex_eq_zero_of_le_right hJ h4

end kone
end NormFunctor.PowerSubgroupFixedVectors

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.IwahoriNormalityHecke
open NormFunctor.PowerSubgroupFixedVectors

section grp
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem iwahori_eq_parahoric_val : IwahoriSubgroup₃ v m = TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun i : Fin m => i.val) := TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _

theorem diagonal_units_mem_iwahori {t : Fin m → (Fv v)ˣ} (ht : ∀ i, Valued.v (t i : Fv v) = 1) : TameTaylorWilesSystems.ParahoricHeckeTheory.dg t ∈ IwahoriSubgroup₃ v m := by
  rw [iwahori_eq_parahoric_val]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 ht

theorem diagonalUnitAt_eq_diagonal_mulSingle (u : (Fv v)ˣ) (l : Fin m) : diagonalUnitAt u l = TameTaylorWilesSystems.ParahoricHeckeTheory.dg (Pi.mulSingle l u) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [diagonalUnitAt, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, Matrix.diagonal_apply, Pi.mulSingle_apply,
    Finset.mem_singleton]
  split_ifs <;> simp_all

theorem unit_v {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (l j : Fin m) :
    Valued.v (((Pi.mulSingle l u : Fin m → (Fv v)ˣ) j : (Fv v)ˣ) : Fv v) = 1 := by
  rw [Pi.mulSingle_apply]; split_ifs <;> simp [hu]

theorem diagonalUnitAt_mem_iwahori {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (l : Fin m) : diagonalUnitAt u l ∈ IwahoriSubgroup₃ v m := by
  rw [diagonalUnitAt_eq_diagonal_mulSingle]; exact diagonal_units_mem_iwahori (unit_v hu l)

theorem diagonal_pow_mem_iwahoriPowerSubgroup {t : Fin m → (Fv v)ˣ} (ht : ∀ i, Valued.v (t i : Fv v) = 1) :
    TameTaylorWilesSystems.ParahoricHeckeTheory.dg t ^ M ∈ IwahoriPowerSubgroup v m M := by
  refine mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨pow_mem (diagonal_units_mem_iwahori ht) M, fun j => ⟨(t j : Fv v), ht j, ?_⟩⟩
  rw [← map_pow, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, Matrix.diagonal_apply_eq]
  simp

theorem diU_mul_inv_pow_mem_iwahoriPowerSubgroup {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (l l' : Fin m) :
    (diagonalUnitAt u l * (diagonalUnitAt u l')⁻¹) ^ M ∈ IwahoriPowerSubgroup v m M := by
  rw [diagonalUnitAt_eq_diagonal_mulSingle, diagonalUnitAt_eq_diagonal_mulSingle, ← map_inv, ← map_mul]
  refine diagonal_pow_mem_iwahoriPowerSubgroup fun j => ?_
  simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
    unit_v hu, inv_one, mul_one]

theorem diagonalUnitAt_mul_inv_mem_iwahori {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (l l' : Fin m) :
    diagonalUnitAt u l * (diagonalUnitAt u l')⁻¹ ∈ IwahoriSubgroup₃ v m :=
  (IwahoriSubgroup₃ v m).mul_mem (diagonalUnitAt_mem_iwahori hu l) ((IwahoriSubgroup₃ v m).inv_mem (diagonalUnitAt_mem_iwahori hu l'))

theorem exists_perm_monomial_conj_diag {h : Gv v m} (hh : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h) : ∃ π : Equiv.Perm (Fin m), ∀ (x : Gv v m) j,
    (h⁻¹ * x * h).val j j = x.val (π j) (π j) := by
  obtain ⟨π, hπ⟩ := hh
  have key : ∀ j c, (h⁻¹).val j (π c) * h.val (π c) c = if j = c then 1 else 0 := by
    intro j c
    have e := congrFun (congrFun h.inv_mul j) c
    rw [Matrix.mul_apply, Finset.sum_eq_single (π c) (fun b _ hb => by rw [hπ b c hb, mul_zero])
      (by simp)] at e
    rw [e, Matrix.one_apply]
  have hinv : ∀ j a, a ≠ π j → (h⁻¹).val j a = 0 := by
    intro j a ha
    obtain ⟨c, rfl⟩ := π.surjective a
    have hcj : j ≠ c := fun e => ha (by rw [e])
    have h1 := key j c
    have h2 := key c c
    rw [if_neg hcj] at h1
    rw [if_pos rfl] at h2
    have hne : h.val (π c) c ≠ 0 := fun e => by rw [e, mul_zero] at h2; exact zero_ne_one h2
    exact (mul_eq_zero.1 h1).resolve_right hne
  refine ⟨π, fun x j => ?_⟩
  have e1 : (h⁻¹ * x * h).val j j = ((h⁻¹).val * x.val) j (π j) * h.val (π j) j := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_eq_single (π j) (fun b _ hb => by rw [hπ b j hb, mul_zero]) (by simp)
  have e2 : ((h⁻¹).val * x.val) j (π j) = (h⁻¹).val j (π j) * x.val (π j) (π j) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_single (π j) (fun a _ ha => by rw [hinv j a ha, zero_mul]) (by simp)
  have h3 := key j j
  rw [if_pos rfl] at h3
  rw [e1, e2]
  linear_combination (x.val (π j) (π j)) * h3

theorem exists_perm_monomial_conj_diagonalUnitAt {h : Gv v m} (hh : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h) : ∃ π : Equiv.Perm (Fin m), ∀ (u : (Fv v)ˣ) l,
    h * diagonalUnitAt u l * h⁻¹ = diagonalUnitAt u (π l) := by
  obtain ⟨π, hπ⟩ := hh.conj
  refine ⟨π, fun u l => ?_⟩
  have e := hπ fun j => (((Pi.mulSingle (π l) u : Fin m → (Fv v)ˣ) j : (Fv v)ˣ) : Fv v)
  have e2 : ((fun j => (((Pi.mulSingle (π l) u : Fin m → (Fv v)ˣ) j : (Fv v)ˣ) : Fv v)) ∘ π) =
      fun j => (((Pi.mulSingle l u : Fin m → (Fv v)ˣ) j : (Fv v)ˣ) : Fv v) := by
    funext j; simp only [Function.comp, Pi.mulSingle_apply, π.apply_eq_iff_eq]
  rw [e2] at e
  have d1 : (diagonalUnitAt u l).val = Matrix.diagonal fun j => (((Pi.mulSingle l u : Fin m → (Fv v)ˣ) j : (Fv v)ˣ) : Fv v) := by
    rw [diagonalUnitAt_eq_diagonal_mulSingle, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂]
  have d2 : (diagonalUnitAt u (π l)).val = Matrix.diagonal fun j => (((Pi.mulSingle (π l) u : Fin m → (Fv v)ˣ) j : (Fv v)ˣ) : Fv v) := by
    rw [diagonalUnitAt_eq_diagonal_mulSingle, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, d1, d2, ← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_inv,
    Matrix.one_mul, Matrix.mul_assoc, h.mul_inv, Matrix.mul_one]

theorem monomial_conj_mem_iwahoriPowerSubgroup {h k : Gv v m} (hh : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h) (hk : k ∈ IwahoriPowerSubgroup v m M) (hi : h⁻¹ * k * h ∈ IwahoriSubgroup₃ v m) :
    h⁻¹ * k * h ∈ IwahoriPowerSubgroup v m M := by
  obtain ⟨π, hπ⟩ := exists_perm_monomial_conj_diag hh
  refine mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨hi, fun j => ?_⟩
  simp only [hπ]
  exact (mem_iwahoriPowerSubgroup_iff_isDiagonalPower.1 hk).2 (π j)

theorem commutator_mem_iwahoriPowerSubgroup {a b : Gv v m} (ha : a ∈ IwahoriSubgroup₃ v m) (hb : b ∈ IwahoriSubgroup₃ v m) :
    (b * a)⁻¹ * (a * b) ∈ IwahoriPowerSubgroup v m M := by
  have hba := (IwahoriSubgroup₃ v m).mul_mem hb ha
  have hab := (IwahoriSubgroup₃ v m).mul_mem ha hb
  have hi := (IwahoriSubgroup₃ v m).inv_mem hba
  refine mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hi hab, dp_congr (dp_one (M := M)) fun i => ?_⟩
  have e : ((b * a)⁻¹ * (a * b)).val i i - (1 : Gv v m).val i i =
      (((b * a)⁻¹ * (a * b)).val i i - ((b * a)⁻¹).val i i * (a * b).val i i) +
      (((b * a)⁻¹).val i i * (((a * b).val i i - a.val i i * b.val i i) -
        ((b * a).val i i - b.val i i * a.val i i)) +
       (((b * a)⁻¹).val i i * (b * a).val i i - 1)) := by
    rw [Units.val_one, Matrix.one_apply_eq]; ring
  rw [e]
  refine valued_add_lt_one₂ (diag_mul hi hab i) (valued_add_lt_one₂ (valued_mul_lt_one_of_le_one_of_lt_one ((mem_iwahori_iff_valuation.1 hi).1 i i).1 ?_) (diag_inv hba i))
  rw [sub_eq_add_neg]
  exact valued_add_lt_one₂ (diag_mul ha hb i) (by rw [Valuation.map_neg]; exact diag_mul hb ha i)

end grp

section repM
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)

theorem iwahori_apply_mem_fixed_iwahoriPowerSubgroup {d : Gv v m} (hd : d ∈ IwahoriSubgroup₃ v m) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    ρ d x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M) := by
  refine (mem_fixedVectors_iff_forall ρ).2 fun k hk => ?_
  have h1 := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) ((IwahoriSubgroup₃ v m).inv_mem hd) hk
  rw [inv_inv] at h1
  have e : k * d = d * (d⁻¹ * k * d) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, (mem_fixedVectors_iff_forall ρ).1 hx _ h1]

theorem rho_comm {a b : Gv v m} (ha : a ∈ IwahoriSubgroup₃ v m) (hb : b ∈ IwahoriSubgroup₃ v m) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) : ρ (a * b) x = ρ (b * a) x := by
  have e : a * b = (b * a) * ((b * a)⁻¹ * (a * b)) := by group
  rw [e, map_mul, Module.End.mul_apply, (mem_fixedVectors_iff_forall ρ).1 hx _ (commutator_mem_iwahoriPowerSubgroup ha hb)]

theorem iso_eq {U : Subgroup (Gv v m)} : TameTaylorWilesSystems.Iso ρ U 1 = fixedVectors₂ ρ U := by
  simp [TameTaylorWilesSystems.Iso, fixedVectors₂]

theorem fin_k (g : Gv v m) : Finite (IwahoriPowerSubgroup v m M ⧸ TameTaylorWilesSystems.cap (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g) :=
  loc_fin (iwahoriPowerSubgroup_le.trans iwahori_le_integralGL₄) le_rfl g

theorem heckeOperator_iwahoriPower_eq_sum_cosets (g : Gv v m) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g x = ∑ γ ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g, ρ γ.out x := by
  have h := TameTaylorWilesSystems.ParahoricHeckeTheory.heckeOperator_eq_sum_cosetOrbitFinset (ρ := ρ) (fin_k (M := M) g) (m := x) (by rwa [iso_eq])
  have e : hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g = TameTaylorWilesSystems.hkR ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) 1 g := by
    simp [hkG, TameTaylorWilesSystems.hkR]
  rw [e, h]; rfl

def iwahoriRightMul (s : Gv v m) (hs : s ∈ IwahoriSubgroup₃ v m) : Gv v m ⧸ IwahoriPowerSubgroup v m M → Gv v m ⧸ IwahoriPowerSubgroup v m M :=
  Quotient.map' (· * s) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) ((IwahoriSubgroup₃ v m).inv_mem hs) hab
    rw [inv_inv] at this
    simpa [mul_assoc] using this

theorem rK_mk (s : Gv v m) (hs : s ∈ IwahoriSubgroup₃ v m) (a : Gv v m) :
    iwahoriRightMul (M := M) s hs (a : Gv v m ⧸ IwahoriPowerSubgroup v m M) = ((a * s : Gv v m) : Gv v m ⧸ IwahoriPowerSubgroup v m M) := rfl

theorem rK_smul (s : Gv v m) (hs : s ∈ IwahoriSubgroup₃ v m) (g : Gv v m) (c : Gv v m ⧸ IwahoriPowerSubgroup v m M) :
    iwahoriRightMul s hs (g • c) = g • iwahoriRightMul s hs c := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [MulAction.Quotient.smul_mk, rK_mk, rK_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul,
    mul_assoc]

theorem rK_rK (s s' : Gv v m) (hs : s ∈ IwahoriSubgroup₃ v m) (hs' : s' ∈ IwahoriSubgroup₃ v m) (c : Gv v m ⧸ IwahoriPowerSubgroup v m M) :
    iwahoriRightMul s hs (iwahoriRightMul s' hs' c) = iwahoriRightMul (s' * s) ((IwahoriSubgroup₃ v m).mul_mem hs' hs) c := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [rK_mk, rK_mk, rK_mk, mul_assoc]

theorem rK_one (c : Gv v m ⧸ IwahoriPowerSubgroup v m M) : iwahoriRightMul 1 (IwahoriSubgroup₃ v m).one_mem c = c := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [rK_mk, mul_one]

theorem rho_rK {s : Gv v m} (hs : s ∈ IwahoriSubgroup₃ v m) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M))
    (c : Gv v m ⧸ IwahoriPowerSubgroup v m M) : ρ (iwahoriRightMul s hs c).out x = ρ (c.out * s) x := by
  have hm : x ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  have e : iwahoriRightMul s hs c = ((c.out * s : Gv v m) : Gv v m ⧸ IwahoriPowerSubgroup v m M) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.rb_coset_eq_apply hm _

theorem heckeOperator_iwahoriPower_mul_left {d : Gv v m} (hd : d ∈ IwahoriSubgroup₃ v m) (h : Gv v m) {y : N} (hy : y ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) (d * h) y = ρ d (hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) h y) := by
  have hm : y ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  rw [heckeOperator_iwahoriPower_eq_sum_cosets ρ _ hy, heckeOperator_iwahoriPower_eq_sum_cosets ρ _ hy, map_sum]
  refine Finset.sum_nbij' (d⁻¹ • ·) (d • ·) ?_ ?_ (fun _ _ => smul_inv_smul d _)
    (fun _ _ => inv_smul_smul d _) ?_
  · intro γ hγ
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    have hk' := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) ((IwahoriSubgroup₃ v m).inv_mem hd) hk
    rw [inv_inv] at hk'
    refine (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨d⁻¹ * k * d, hk', ?_⟩
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
    congr 1; group
  · intro γ hγ
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    have hk' := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) hd hk
    refine (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨d * k * d⁻¹, hk', ?_⟩
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
    congr 1; group
  · intro γ _
    show TameTaylorWilesSystems.ParahoricHeckeTheory.rb ρ _ y γ = ρ d (TameTaylorWilesSystems.ParahoricHeckeTheory.rb ρ _ y (d⁻¹ • γ))
    rw [← TameTaylorWilesSystems.ParahoricHeckeTheory.cosetTranslate_smul hm, smul_inv_smul]

theorem heckeOperator_iwahoriPower_mul_right {d : Gv v m} (hd : d ∈ IwahoriSubgroup₃ v m) (h : Gv v m) {y : N} (hy : y ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) (h * d) y = hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) h (ρ d y) := by
  have hdi := (IwahoriSubgroup₃ v m).inv_mem hd
  rw [heckeOperator_iwahoriPower_eq_sum_cosets ρ _ hy, heckeOperator_iwahoriPower_eq_sum_cosets ρ _ (iwahori_apply_mem_fixed_iwahoriPowerSubgroup ρ hd hy)]
  refine Finset.sum_nbij' (iwahoriRightMul d⁻¹ hdi) (iwahoriRightMul d hd) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    refine (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨k, hk, ?_⟩
    rw [rK_smul, rK_mk, mul_inv_cancel_right]
  · intro γ hγ
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    exact (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨k, hk, by rw [rK_smul, rK_mk]⟩
  · intro γ _; rw [rK_rK]
    simp only [inv_mul_cancel]
    exact rK_one γ
  · intro γ _; rw [rK_rK]
    simp only [mul_inv_cancel]
    exact rK_one γ
  · intro γ _
    rw [rho_rK ρ hdi (iwahori_apply_mem_fixed_iwahoriPowerSubgroup ρ hd hy), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

theorem heckeOperator_monomial_mem_norms {h : Gv v m} (hh : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h) {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) {z : N}
    (hz : z ∈ ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u)) :
    hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) h z ∈ ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u) := by
  obtain ⟨π, hπ⟩ := exists_perm_monomial_conj_diagonalUnitAt hh
  have := fin_k (M := M) h
  refine Submodule.span_induction (p := fun z _ => hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) h z ∈
    ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u)) ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hz
  rintro _ ⟨l, l', y, hy, rfl⟩
  rw [map_sum]
  refine Submodule.subset_span ⟨π l, π l', hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) h y, heckeOperator_apply_mem_fixed ρ hy, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (diagonalUnitAt u l * (diagonalUnitAt u l')⁻¹) ^ i ∈ IwahoriSubgroup₃ v m := pow_mem (diagonalUnitAt_mul_inv_mem_iwahori hu l l') i
  have e : h * (diagonalUnitAt u l * (diagonalUnitAt u l')⁻¹) ^ i = (diagonalUnitAt u (π l) * (diagonalUnitAt u (π l'))⁻¹) ^ i * h := by
    rw [← hπ u l, ← hπ u l', show h * diagonalUnitAt u l * h⁻¹ * (h * diagonalUnitAt u l' * h⁻¹)⁻¹ =
      h * (diagonalUnitAt u l * (diagonalUnitAt u l')⁻¹) * h⁻¹ by group, conj_pow]
    group
  rw [← heckeOperator_iwahoriPower_mul_right ρ hi h hy, e, heckeOperator_iwahoriPower_mul_left ρ (pow_mem (diagonalUnitAt_mul_inv_mem_iwahori hu _ _) i) h hy]

end repM
end NormFunctor.IwahoriNormalityHecke
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.CyclicResidueUnitSums

theorem cyc_sum {α N : Type} [Finite α] [AddCommGroup N] (f : α → α) (hf : Function.Injective f)
    (W : α → N) (E : N →+ N) (M : ℕ) (hW : ∀ a, W (f a) = E (W a)) (hE : ∀ a, (⇑E)^[M] (W a) = W a)
    (hM : ∀ a, M ∣ Function.minimalPeriod f a) (P : AddSubgroup N)
    (hP : ∀ a, ∑ b ∈ Finset.range M, (⇑E)^[b] (W a) ∈ P) (S : Finset α) (hS : ∀ a ∈ S, f a ∈ S) :
    ∑ a ∈ S, W a ∈ P := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [Finset.sum_empty]; exact P.zero_mem
  set p := Function.minimalPeriod f z with hp
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts z)
  have hiter : ∀ j, f^[j] z ∈ S := by
    intro j
    induction j with
    | zero => simpa using hz
    | succ j ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hWit : ∀ j, W (f^[j] z) = (⇑E)^[j] (W z) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hW, ih, Function.iterate_succ_apply']
  set C := (Finset.range p).image fun j => f^[j] z with hC
  have hCS : C ⊆ S := by
    intro a ha; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha; exact hiter j
  have hCsum : ∑ a ∈ C, W a = ∑ j ∈ Finset.range p, (⇑E)^[j] (W z) := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun j _ => hWit j
    · intro i hi j hj e
      exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) e
  obtain ⟨c, hc⟩ := hM z
  have hfix : ∀ t, (⇑E)^[M * t] (W z) = W z := by
    intro t
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (hE z) t
  have hblk : ∀ t, ∑ j ∈ Finset.range (M * t), (⇑E)^[j] (W z) =
      t • ∑ b ∈ Finset.range M, (⇑E)^[b] (W z) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [add_comm, Function.iterate_add_apply, hfix]
  have hCP : ∑ a ∈ C, W a ∈ P := by
    rw [hCsum, hp, hc, hblk]; exact P.nsmul_mem (hP z) c
  have hzC : z ∈ C := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp0, rfl⟩
  have hst : ∀ a ∈ S \ C, f a ∈ S \ C := by
    intro a ha
    rw [Finset.mem_sdiff] at ha ⊢
    refine ⟨hS a ha.1, fun hfa => ha.2 ?_⟩
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hfa
    rcases j with _ | j
    · have e2 : f (f^[p - 1] z) = f a := by
        rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hp0,
          Function.iterate_minimalPeriod, ← e]; rfl
      rw [← hf e2]
      exact Finset.mem_image.2 ⟨p - 1, Finset.mem_range.2 (by omega), rfl⟩
    · rw [Function.iterate_succ_apply'] at e
      rw [← hf e]
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by rw [Finset.mem_range] at hj; omega), rfl⟩
  have hlt : (S \ C).card < n := by
    rw [← hn]; exact Finset.card_lt_card (Finset.sdiff_ssubset hCS ⟨z, hzC⟩)
  rw [← Finset.sum_sdiff hCS]
  exact P.add_mem (ih _ hlt (S \ C) hst rfl) hCP

theorem dvd_of_gen {k : Type} [Field k] [Finite k] {M : ℕ} (hM : M ∣ Nat.card kˣ) (u0 : kˣ)
    (gen : ∀ c : kˣ, ∃ a : ℕ, ∃ y : kˣ, c = u0 ^ a * y ^ M) {n : ℕ} (hn : u0 ^ n = 1) : M ∣ n := by
  obtain ⟨kk, hkk⟩ := hM
  have hpos : 0 < Nat.card kˣ := Nat.card_pos
  have hkk0 : 0 < kk := by
    rcases Nat.eq_zero_or_pos kk with h | h
    · rw [h, mul_zero] at hkk; omega
    · exact h
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, zero_mul] at hkk; omega
    · exact h
  set w := u0 ^ kk with hw
  have hrange : (powMonoidHom kk : kˣ →* kˣ).range ≤ Subgroup.zpowers w := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, y, rfl⟩ := gen c
    refine ⟨(a : ℤ), ?_⟩
    simp only [powMonoidHom_apply, zpow_natCast, mul_pow, ← pow_mul]
    rw [show M * kk = Nat.card kˣ from hkk.symm, pow_card_eq_one', mul_one, hw, ← pow_mul, mul_comm]
  have hc := IsCyclic.card_powMonoidHom_range kˣ kk
  rw [hkk, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hkk0] at hc
  have hle := Subgroup.card_le_of_le hrange
  rw [hc, Nat.card_zpowers] at hle
  have hdM : orderOf w ∣ M := orderOf_dvd_of_pow_eq_one (by
    rw [hw, ← pow_mul, mul_comm, ← hkk, pow_card_eq_one'])
  have hdn : orderOf w ∣ n := orderOf_dvd_of_pow_eq_one (by
    rw [hw, ← pow_mul, mul_comm, pow_mul, hn, one_pow])
  have e : orderOf w = M := le_antisymm (Nat.le_of_dvd hM0 hdM) hle
  rwa [e] at hdn

section loc
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

def toCompletionIntegers (x : Fv v) (hx : Valued.v x ≤ 1) : v.adicCompletionIntegers F :=
  ⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hx⟩

theorem res_iff {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) :
    IsLocalRing.residue _ (toCompletionIntegers a ha) = IsLocalRing.residue _ (toCompletionIntegers b hb) ↔ Valued.v (a - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Fv v) _)) (a := toCompletionIntegers a ha - toCompletionIntegers b hb)

theorem toCompletionIntegers_mul {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) (hab : Valued.v (a * b) ≤ 1) :
    toCompletionIntegers (a * b) hab = toCompletionIntegers a ha * toCompletionIntegers b hb := rfl

theorem lftO_pow {a : Fv v} (ha : Valued.v a ≤ 1) (n : ℕ) (h : Valued.v (a ^ n) ≤ 1) :
    toCompletionIntegers (a ^ n) h = toCompletionIntegers a ha ^ n := by
  refine Subtype.ext ?_
  simp [toCompletionIntegers]

theorem res_ne {a : Fv v} (ha : Valued.v a = 1) : IsLocalRing.residue _ (toCompletionIntegers a ha.le) ≠ 0 := by
  intro h
  have h2 := (res_iff ha.le (b := 0) (by simp)).1 (by rw [h]; exact (map_zero _).symm)
  rw [sub_zero, ha] at h2
  exact lt_irrefl _ h2

def unitResidue₃ (a : Fv v) (ha : Valued.v a = 1) : (IsLocalRing.ResidueField (v.adicCompletionIntegers F))ˣ :=
  Units.mk0 _ (res_ne ha)

theorem card_units_res : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F))ˣ =
    Ideal.absNorm v.asIdeal - 1 := by
  have := NormFunctor.PowerSubgroupFixedVectors.res_fin (v := v)
  rw [Nat.card_units, AutomorphyLiftingStatement.card_res]

theorem tw_dvd {M : ℕ} {ϖ u : (Fv v)ˣ} (hT : NormFunctor.TaylorWilesLocalData₂ M ϖ u) {n : ℕ}
    (hn : Valued.v ((u : Fv v) ^ n - 1) < 1) : M ∣ n := by
  have := NormFunctor.PowerSubgroupFixedVectors.res_fin (v := v)
  have hv1 : ∀ (a : Fv v), Valued.v a = 1 → ∀ j : ℕ, Valued.v (a ^ j) = 1 := fun a ha j => by
    rw [map_pow, ha, one_pow]
  refine dvd_of_gen (by rw [card_units_res]; exact hT.dvd) (unitResidue₃ (u : Fv v) hT.unit) ?_ (n := n) ?_
  · intro c
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (c : IsLocalRing.ResidueField (v.adicCompletionIntegers F))
    have hx1 : Valued.v (x : Fv v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 x.2
    have hx2 : Valued.v (x : Fv v) = 1 := by
      refine le_antisymm hx1 (not_lt.1 fun hlt => c.ne_zero ?_)
      rw [← hx]
      have := (res_iff hx1 (b := 0) (by simp)).2 (by rwa [sub_zero])
      rw [show toCompletionIntegers (x : Fv v) hx1 = x from rfl] at this
      rw [this]; exact map_zero _
    obtain ⟨a, y, hy, hxy⟩ := hT.gen _ hx2
    refine ⟨a, unitResidue₃ y hy, Units.ext ?_⟩
    have hq : Valued.v ((u : Fv v) ^ a * y ^ M) = 1 := by rw [map_mul, hv1 _ hT.unit, hv1 _ hy, one_mul]
    have e := (res_iff hx1 hq.le).2 hxy
    rw [show toCompletionIntegers (x : Fv v) hx1 = x from rfl, hx] at e
    rw [e, toCompletionIntegers_mul (hv1 _ hT.unit a).le (hv1 _ hy M).le, map_mul, lftO_pow hT.unit.le, lftO_pow hy.le,
      map_pow, map_pow]
    rfl
  · refine Units.ext ?_
    have e := (res_iff (hv1 _ hT.unit n).le (b := 1) (by simp)).2 hn
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    rw [lftO_pow hT.unit.le] at e
    rw [map_pow] at e
    refine e.trans ?_
    rw [show toCompletionIntegers (1 : Fv v) (by simp) = 1 from rfl, map_one]

end loc
end NormFunctor.CyclicResidueUnitSums
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.CosetPairsTwist
open NormFunctor.PowerSubgroupFixedVectors NormFunctor.IwahoriNormalityHecke

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

variable (v m M) in
abbrev IwahoriPowerCoset : Type := Gv v m ⧸ IwahoriPowerSubgroup v m M
variable (v m) in
abbrev IwahoriCoset : Type := Gv v m ⧸ IwahoriSubgroup₃ v m

def projIwahoriCoset : IwahoriPowerCoset v m M → IwahoriCoset v m :=
  Quotient.map' id fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢; exact iwahoriPowerSubgroup_le h

theorem projIwahoriCoset_mk (a : Gv v m) : projIwahoriCoset (M := M) (a : IwahoriPowerCoset v m M) = (a : IwahoriCoset v m) := rfl

theorem projIwahoriCoset_smul (g : Gv v m) (c : IwahoriPowerCoset v m M) : projIwahoriCoset (g • c) = g • projIwahoriCoset c := by
  induction c using QuotientGroup.induction_on with | H a => rfl

theorem projIwahoriCoset_iwahoriRightMul {s : Gv v m} (hs : s ∈ IwahoriSubgroup₃ v m) (c : IwahoriPowerCoset v m M) : projIwahoriCoset (iwahoriRightMul s hs c) = projIwahoriCoset c := by
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [rK_mk, projIwahoriCoset_mk, projIwahoriCoset_mk, QuotientGroup.eq]
  simpa using (IwahoriSubgroup₃ v m).inv_mem hs

theorem smul_mem_iwahoriPower_cosetOrbit {g k : Gv v m} (hk : k ∈ IwahoriPowerSubgroup v m M) {γ : IwahoriPowerCoset v m M}
    (hγ : γ ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g) : k • γ ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g := by
  obtain ⟨k', hk', rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
  exact (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨k * k', mul_mem hk hk', mul_smul _ _ _⟩

theorem smul_mem_iwahoriPower_cosetOrbit_iff {g k : Gv v m} (hk : k ∈ IwahoriPowerSubgroup v m M) {γ : IwahoriPowerCoset v m M} :
    k • γ ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g ↔ γ ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g := by
  refine ⟨fun h => ?_, smul_mem_iwahoriPower_cosetOrbit hk⟩
  have := smul_mem_iwahoriPower_cosetOrbit (inv_mem hk) h
  rwa [inv_smul_smul] at this

variable (M) in
def pairs (g g' : Gv v m) : Finset (IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) :=
  (TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g).biUnion fun α =>
    (TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g').image fun β => (α, α.out • β)

theorem mem_pairs {g g' : Gv v m} {p : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M} : p ∈ pairs M g g' ↔
    p.1 ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g ∧ p.1.out⁻¹ • p.2 ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g' := by
  simp only [pairs, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, by simpa using hy⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, _, h2, by simp⟩

theorem mem_pairs_mk {g g' a c : Gv v m} : ((a : IwahoriPowerCoset v m M), (c : IwahoriPowerCoset v m M)) ∈ pairs M g g' ↔
    (a : IwahoriPowerCoset v m M) ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g ∧
      ((a⁻¹ * c : Gv v m) : IwahoriPowerCoset v m M) ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g' := by
  rw [mem_pairs]
  obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (IwahoriPowerSubgroup v m M) a
  have e2 : (a : IwahoriPowerCoset v m M).out⁻¹ • (c : IwahoriPowerCoset v m M) = (κ : Gv v m)⁻¹ • ((a⁻¹ * c : Gv v m) : IwahoriPowerCoset v m M) := by
    simp only [e, MulAction.Quotient.smul_mk, smul_eq_mul, mul_inv_rev, mul_assoc]
  rw [e2, smul_mem_iwahoriPower_cosetOrbit_iff (inv_mem κ.2)]

theorem pairs_K {g g' k : Gv v m} (hk : k ∈ IwahoriPowerSubgroup v m M) {z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M} (hz : z ∈ pairs M g g') :
    k • z ∈ pairs M g g' := by
  obtain ⟨α, γ⟩ := z
  induction α using QuotientGroup.induction_on with | H a => ?_
  induction γ using QuotientGroup.induction_on with | H c => ?_
  rw [mem_pairs_mk] at hz
  rw [Prod.smul_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, mem_pairs_mk]
  refine ⟨?_, by simpa [mul_assoc] using hz.2⟩
  rw [← MulAction.Quotient.smul_mk]; exact smul_mem_iwahoriPower_cosetOrbit hk hz.1

theorem z0_mem (g g' : Gv v m) : ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)) ∈ pairs M g g' := by
  rw [mem_pairs_mk]
  refine ⟨(TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨1, one_mem _, one_smul _ _⟩,
    (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨1, one_mem _, ?_⟩⟩
  rw [one_smul, inv_mul_cancel_left]

structure TwistedActionConditions (g g' t : Gv v m) : Prop where
  mem : t ∈ IwahoriSubgroup₃ v m
  m1 : g⁻¹ * t⁻¹ * g ∈ IwahoriSubgroup₃ v m
  m2 : (g * g')⁻¹ * t⁻¹ * (g * g') ∈ IwahoriSubgroup₃ v m

variable {g g' t t' : Gv v m}

theorem TwistedActionConditions.mul (h : TwistedActionConditions g g' t) (h' : TwistedActionConditions g g' t') : TwistedActionConditions g g' (t * t') := by
  refine ⟨mul_mem h.mem h'.mem, ?_, ?_⟩
  · have e : g⁻¹ * (t * t')⁻¹ * g = (g⁻¹ * t'⁻¹ * g) * (g⁻¹ * t⁻¹ * g) := by group
    rw [e]; exact mul_mem h'.m1 h.m1
  · have e : (g * g')⁻¹ * (t * t')⁻¹ * (g * g') =
        ((g * g')⁻¹ * t'⁻¹ * (g * g')) * ((g * g')⁻¹ * t⁻¹ * (g * g')) := by group
    rw [e]; exact mul_mem h'.m2 h.m2

theorem TwistedActionConditions.one : TwistedActionConditions g g' (1 : Gv v m) := ⟨one_mem _, by simpa using one_mem _, by simpa using one_mem _⟩

theorem TwistedActionConditions.pow (h : TwistedActionConditions g g' t) : ∀ n : ℕ, TwistedActionConditions g g' (t ^ n)
  | 0 => by rw [pow_zero]; exact TwistedActionConditions.one
  | n + 1 => by rw [pow_succ']; exact h.mul (h.pow n)

theorem TwistedActionConditions.inv (h : TwistedActionConditions g g' t) : TwistedActionConditions g g' t⁻¹ := by
  refine ⟨inv_mem h.mem, ?_, ?_⟩
  · have e : g⁻¹ * t⁻¹⁻¹ * g = (g⁻¹ * t⁻¹ * g)⁻¹ := by group
    rw [e]; exact inv_mem h.m1
  · have e : (g * g')⁻¹ * t⁻¹⁻¹ * (g * g') = ((g * g')⁻¹ * t⁻¹ * (g * g'))⁻¹ := by group
    rw [e]; exact inv_mem h.m2

variable (M) in
def twAct (h : TwistedActionConditions g g' t) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M :=
  (t • iwahoriRightMul _ h.m1 z.1, t • iwahoriRightMul _ h.m2 z.2)

theorem tw_mk (h : TwistedActionConditions g g' t) (a c : Gv v m) : twAct M h ((a : IwahoriPowerCoset v m M), (c : IwahoriPowerCoset v m M)) =
    (((t * a * (g⁻¹ * t⁻¹ * g) : Gv v m) : IwahoriPowerCoset v m M),
      ((t * c * ((g * g')⁻¹ * t⁻¹ * (g * g')) : Gv v m) : IwahoriPowerCoset v m M)) := by
  simp only [twAct, rK_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]

theorem tw_mul (h : TwistedActionConditions g g' t) (h' : TwistedActionConditions g g' t') (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) :
    twAct M (h.mul h') z = twAct M h (twAct M h' z) := by
  obtain ⟨α, γ⟩ := z
  induction α using QuotientGroup.induction_on with | H a => ?_
  induction γ using QuotientGroup.induction_on with | H c => ?_
  rw [tw_mk, tw_mk, tw_mk]
  refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;> group

theorem tw_one (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : twAct M (TwistedActionConditions.one (g := g) (g' := g')) z = z := by
  obtain ⟨α, γ⟩ := z
  induction α using QuotientGroup.induction_on with | H a => ?_
  induction γ using QuotientGroup.induction_on with | H c => ?_
  rw [tw_mk]
  refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;> group

theorem tw_congr (h : TwistedActionConditions g g' t) (h' : TwistedActionConditions g g' t') (e : t = t') (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) :
    twAct M h z = twAct M h' z := by
  subst e; rfl

theorem tw_pow (h : TwistedActionConditions g g' t) (n : ℕ) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) :
    twAct M (h.pow n) z = (twAct M h)^[n] z := by
  induction n with
  | zero => exact tw_one z
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, ← tw_mul]
    exact tw_congr _ _ (pow_succ' t n) z

theorem tw_inj (h : TwistedActionConditions g g' t) : Function.Injective (twAct M h) := by
  intro z z' e
  have e2 := congrArg (twAct M h.inv) e
  rw [← tw_mul, ← tw_mul] at e2
  have e3 : ∀ w, twAct M (h.inv.mul h) w = w := fun w => by
    have : twAct M (h.inv.mul h) w = twAct M (TwistedActionConditions.one (g := g) (g' := g')) w := by
      obtain ⟨α, γ⟩ := w
      induction α using QuotientGroup.induction_on with | H a => ?_
      induction γ using QuotientGroup.induction_on with | H c => ?_
      rw [tw_mk, tw_mk]
      refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;> group
    rw [this, tw_one]
  rwa [e3, e3] at e2

theorem tw_z0 (h : TwistedActionConditions g g' t) :
    twAct M h ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)) =
      ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)) := by
  rw [tw_mk]
  refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;> group

theorem projIwahoriCoset_twistedAction_fst (h : TwistedActionConditions g g' t) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : projIwahoriCoset (twAct M h z).1 = t • projIwahoriCoset z.1 := by
  simp only [twAct, projIwahoriCoset_smul, projIwahoriCoset_iwahoriRightMul]

theorem projIwahoriCoset_twistedAction_snd (h : TwistedActionConditions g g' t) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : projIwahoriCoset (twAct M h z).2 = t • projIwahoriCoset z.2 := by
  simp only [twAct, projIwahoriCoset_smul, projIwahoriCoset_iwahoriRightMul]

theorem tw_pairs (h : TwistedActionConditions g g' t) {z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M} (hz : z ∈ pairs M g g') :
    twAct M h z ∈ pairs M g g' := by
  obtain ⟨α, γ⟩ := z
  induction α using QuotientGroup.induction_on with | H a => ?_
  induction γ using QuotientGroup.induction_on with | H c => ?_
  rw [mem_pairs_mk] at hz
  rw [tw_mk, mem_pairs_mk]
  obtain ⟨k, hk, e1⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).1 hz.1
  obtain ⟨k', hk', e2⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).1 hz.2
  constructor
  · refine (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨t * k * t⁻¹, iwahori_conj_mem_iwahoriPowerSubgroup h.mem hk, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at e1 ⊢
    rw [QuotientGroup.eq] at e1 ⊢
    have e : (t * k * t⁻¹ * g)⁻¹ * (t * a * (g⁻¹ * t⁻¹ * g)) =
        (g⁻¹ * t⁻¹ * g)⁻¹ * ((k * g)⁻¹ * a) * (g⁻¹ * t⁻¹ * g) := by group
    rw [e]
    have := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) (inv_mem h.m1) e1
    rwa [inv_inv] at this
  · set s1 := g⁻¹ * t⁻¹ * g
    set s2 := (g * g')⁻¹ * t⁻¹ * (g * g')
    have hs1 := h.m1
    have hk2 := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) (inv_mem hs1) hk'
    rw [inv_inv] at hk2
    refine (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨s1⁻¹ * k' * s1, hk2, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at e2 ⊢
    rw [QuotientGroup.eq] at e2 ⊢
    have e : (s1⁻¹ * k' * s1 * g')⁻¹ * ((t * a * s1)⁻¹ * (t * c * s2)) =
        s2⁻¹ * ((k' * g')⁻¹ * (a⁻¹ * c)) * s2 := by
      simp only [s1, s2]; group
    rw [e]
    have := iwahori_conj_mem_iwahoriPowerSubgroup (M := M) (inv_mem h.m2) e2
    rwa [inv_inv] at this

end NormFunctor.CosetPairsTwist
end
end
section

open scoped Classical NumberField Matrix
open IsDedekindDomain Matrix
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.DiagonalOrderFixedPair
open NormFunctor.PowerSubgroupFixedVectors NormFunctor.IwahoriNormalityHecke NormFunctor.CosetPairsTwist

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem mem_parahoric_of_mem_iwahori {x : Gv v m} (h : x ∈ IwahoriSubgroup₃ v m) : x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun i : Fin m => i.val) := by
  rw [← iwahori_eq_parahoric_val]; exact h
theorem mem_iwahori_of_mem_parahoric {x : Gv v m} (h : x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun i : Fin m => i.val)) : x ∈ IwahoriSubgroup₃ v m := by
  rw [iwahori_eq_parahoric_val]; exact h

theorem diagonalUnitAt_pow_val (u : (Fv v)ˣ) (i : Fin m) (n : ℕ) :
    (diagonalUnitAt u i ^ n).val = 1 + ((u : Fv v) ^ n - 1) • diagonal (Pi.single i 1) := by
  rw [diagonalUnitAt_eq_diagonal_mulSingle, ← map_pow, ← Pi.mulSingle_pow, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂]
  ext j k
  by_cases e : j = k
  · subst e
    by_cases e' : j = i
    · subst e'; simp
    · simp [e', Pi.mulSingle_apply]
  · simp [e, Matrix.one_apply_ne e]

theorem not_df_fix {a : Gv v m} (H : ¬ TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) a) (u : (Fv v)ˣ) :
    ∃ i, ∀ n : ℕ, a⁻¹ * diagonalUnitAt u i ^ n * a ∈ IwahoriSubgroup₃ v m → Valued.v ((u : Fv v) ^ n - 1) < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a⁻¹.val * diagonal (Pi.single i 1) * a.val ∉
      TameTaylorWilesSystems.ParahoricHeckeTheory.Rb Valued.v (fun i : Fin m => i.val) := by
    by_contra e; push Not at e; exact H (TameTaylorWilesSystems.ParahoricHeckeTheory.df_of_single e)
  refine ⟨i, fun n hn => ?_⟩
  by_contra hv
  have hv' : Valued.v ((u : Fv v) ^ n - 1) ≥ 1 := not_lt.1 hv
  have h1 := (mem_parahoric_of_mem_iwahori hn).1
  have h2 := (TameTaylorWilesSystems.ParahoricHeckeTheory.Rb Valued.v (fun i : Fin m => i.val)).sub_mem h1
    (TameTaylorWilesSystems.ParahoricHeckeTheory.Rb Valued.v (fun i : Fin m => i.val)).one_mem
  have e : (a⁻¹ * diagonalUnitAt u i ^ n * a).val - 1 =
      ((u : Fv v) ^ n - 1) • (a⁻¹.val * diagonal (Pi.single i 1) * a.val) := by
    rw [Units.val_mul, Units.val_mul, diagonalUnitAt_pow_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, a.inv_mul,
      add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
  rw [e] at h2
  have h0 : (u : Fv v) ^ n - 1 ≠ 0 := fun e0 => by
    rw [e0, map_zero] at hv'; exact not_le.2 zero_lt_one hv'
  refine hi ?_
  have := TameTaylorWilesSystems.ParahoricHeckeTheory.smul_mem_parahoricOrder (c := ((u : Fv v) ^ n - 1)⁻¹) ?_ h2
  · rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
  · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hv'

theorem df_out {a : Gv v m} (h : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) (a : IwahoriPowerCoset v m M).out) :
    TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) a := by
  obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (IwahoriPowerSubgroup v m M) a
  rw [e] at h
  have := h.mul (mem_parahoric_of_mem_iwahori (iwahoriPowerSubgroup_le (inv_mem κ.2)))
  rwa [mul_inv_cancel_right] at this

theorem eq_z0 {g g' : Gv v m} (hg : Mon g) (hg' : Mon g') {z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M}
    (hz : z ∈ pairs M g g') (h1 : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) z.1.out)
    (h2 : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) z.2.out) :
    z = ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)) := by
  have hgm : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g := hg
  have hgm' : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g' := hg'
  obtain ⟨α, γ⟩ := z
  induction α using QuotientGroup.induction_on with | H a => ?_
  induction γ using QuotientGroup.induction_on with | H c => ?_
  have ha := df_out h1
  have hc := df_out h2
  rw [mem_pairs_mk] at hz
  obtain ⟨k, hk, e1⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).1 hz.1
  obtain ⟨k', hk', e2⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).1 hz.2
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at e1 e2
  have hkg : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) (k * g) := by
    have := ha.mul (mem_parahoric_of_mem_iwahori (iwahoriPowerSubgroup_le (inv_mem e1)))
    have e : a * ((k * g)⁻¹ * a)⁻¹ = k * g := by group
    rwa [e] at this
  have u1 := QuotientGroup.eq.1 (TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.uniq (mem_parahoric_of_mem_iwahori (iwahoriPowerSubgroup_le hk)) hgm hkg)
  have hI1 : g⁻¹ * k * g ∈ IwahoriSubgroup₃ v m := by
    have := inv_mem (mem_iwahori_of_mem_parahoric u1); simpa [mul_assoc] using this
  have hK1 := monomial_conj_mem_iwahoriPowerSubgroup hgm hk hI1
  have ea : g⁻¹ * a ∈ IwahoriPowerSubgroup v m M := by
    have e : g⁻¹ * a = (g⁻¹ * k * g) * ((k * g)⁻¹ * a) := by group
    rw [e]; exact mul_mem hK1 e1
  have hc2 : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) (g * ((g⁻¹ * a) * k' * g')) := by
    have := hc.mul (mem_parahoric_of_mem_iwahori (iwahoriPowerSubgroup_le (inv_mem e2)))
    have e : c * ((k' * g')⁻¹ * (a⁻¹ * c))⁻¹ = g * ((g⁻¹ * a) * k' * g') := by group
    rwa [e] at this
  have hc3 := TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.conjDiagonalMemOrder_of_monomial_mul hgm hc2
  have u2 := QuotientGroup.eq.1 (TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.uniq (mem_parahoric_of_mem_iwahori (iwahoriPowerSubgroup_le (mul_mem ea hk'))) hgm' hc3)
  have hI2 : g'⁻¹ * ((g⁻¹ * a) * k') * g' ∈ IwahoriSubgroup₃ v m := by
    have := inv_mem (mem_iwahori_of_mem_parahoric u2); simpa [mul_assoc] using this
  have hK2 := monomial_conj_mem_iwahoriPowerSubgroup hgm' (mul_mem ea hk') hI2
  refine Prod.ext ?_ ?_
  · exact (QuotientGroup.eq.2 ea).symm
  · show ((c : Gv v m) : IwahoriPowerCoset v m M) = ((g * g' : Gv v m) : IwahoriPowerCoset v m M)
    refine (QuotientGroup.eq.2 ?_).symm
    have e : (g * g')⁻¹ * c = (g'⁻¹ * ((g⁻¹ * a) * k') * g') * ((k' * g')⁻¹ * (a⁻¹ * c)) := by group
    rw [e]; exact mul_mem hK2 e2

variable (M) in
def qPos (u : (Fv v)ˣ) (i : Fin m) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : Prop :=
  ∀ n : ℕ, (diagonalUnitAt u i ^ n • projIwahoriCoset z.1 = projIwahoriCoset z.1 ∧ diagonalUnitAt u i ^ n • projIwahoriCoset z.2 = projIwahoriCoset z.2) →
    Valued.v ((u : Fv v) ^ n - 1) < 1

theorem fix_conj {a d : Gv v m} (e : d • (a : IwahoriCoset v m) = a) : a⁻¹ * d * a ∈ IwahoriSubgroup₃ v m := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at e
  have := inv_mem e
  simpa [mul_assoc] using this

theorem iwahoriProjection_eq_mk_out (c : IwahoriPowerCoset v m M) : projIwahoriCoset c = ((c.out : Gv v m) : IwahoriCoset v m) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

theorem exists_Q {g g' : Gv v m} (hg : Mon g) (hg' : Mon g') (u : (Fv v)ˣ) {z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M}
    (hz : z ∈ pairs M g g') (hne : z ≠ ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M))) :
    ∃ i, qPos M u i z := by
  by_cases h1 : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) z.1.out
  · by_cases h2 : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) z.2.out
    · exact absurd (eq_z0 hg hg' hz h1 h2) hne
    · obtain ⟨i, hi⟩ := not_df_fix h2 u
      refine ⟨i, fun n hn => hi n (fix_conj ?_)⟩
      rw [← iwahoriProjection_eq_mk_out]; exact hn.2
  · obtain ⟨i, hi⟩ := not_df_fix h1 u
    refine ⟨i, fun n hn => hi n (fix_conj ?_)⟩
    rw [← iwahoriProjection_eq_mk_out]; exact hn.1

theorem diagonalUnitAt_comm (u : (Fv v)ˣ) (i j : Fin m) : diagonalUnitAt u i * diagonalUnitAt u j = diagonalUnitAt u j * diagonalUnitAt u i := by
  rw [diagonalUnitAt_eq_diagonal_mulSingle, diagonalUnitAt_eq_diagonal_mulSingle, ← map_mul, ← map_mul, mul_comm]

theorem qPos_twistedAction_iff {g g' : Gv v m} (u : (Fv v)ˣ) (i j : Fin m) (h : TwistedActionConditions g g' (diagonalUnitAt u j))
    (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : qPos M u i (twAct M h z) ↔ qPos M u i z := by
  have hc : ∀ n (β : IwahoriCoset v m), diagonalUnitAt u i ^ n • diagonalUnitAt u j • β = diagonalUnitAt u j • diagonalUnitAt u i ^ n • β := by
    intro n β
    rw [smul_smul, smul_smul, ((Commute.pow_left (diagonalUnitAt_comm u i j) n))]
  unfold qPos
  simp only [projIwahoriCoset_twistedAction_fst, projIwahoriCoset_twistedAction_snd, hc, smul_left_cancel_iff]

end NormFunctor.DiagonalOrderFixedPair
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.TwistedFibreSums
open NormFunctor.PowerSubgroupFixedVectors NormFunctor.IwahoriNormalityHecke NormFunctor.CosetPairsTwist NormFunctor.DiagonalOrderFixedPair

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)

theorem exists_perm_monomial_inv_conj_diagonalUnitAt {h : Gv v m} (hh : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h) : ∃ π : Equiv.Perm (Fin m), ∀ (u : (Fv v)ˣ) l,
    h⁻¹ * diagonalUnitAt u l * h = diagonalUnitAt u (π l) := by
  obtain ⟨π, hπ⟩ := exists_perm_monomial_conj_diagonalUnitAt hh
  refine ⟨π.symm, fun u l => ?_⟩
  have e := hπ u (π.symm l)
  rw [Equiv.apply_symm_apply] at e
  rw [← e]; group

theorem twistedActionConditions_diagonalUnitAt {g g' : Gv v m} (hg : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g) (hg' : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g') {u : (Fv v)ˣ}
    (hu : Valued.v (u : Fv v) = 1) (i : Fin m) : TwistedActionConditions g g' (diagonalUnitAt u i) := by
  obtain ⟨π, hπ⟩ := exists_perm_monomial_inv_conj_diagonalUnitAt hg
  obtain ⟨π', hπ'⟩ := exists_perm_monomial_inv_conj_diagonalUnitAt (hg.mul hg')
  refine ⟨diagonalUnitAt_mem_iwahori hu i, ?_, ?_⟩
  · have e : g⁻¹ * (diagonalUnitAt u i)⁻¹ * g = (g⁻¹ * diagonalUnitAt u i * g)⁻¹ := by group
    rw [e, hπ]; exact inv_mem (diagonalUnitAt_mem_iwahori hu _)
  · have e : (g * g')⁻¹ * (diagonalUnitAt u i)⁻¹ * (g * g') = ((g * g')⁻¹ * diagonalUnitAt u i * (g * g'))⁻¹ := by group
    rw [e, hπ']; exact inv_mem (diagonalUnitAt_mem_iwahori hu _)

variable (M) in
def pairsOverIwahoriCoset (g g' h : Gv v m) : Finset (IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) :=
  (pairs M g g').filter fun z => projIwahoriCoset z.2 = (h : IwahoriCoset v m)

def translatedPairTerm (h : Gv v m) (x : N) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : N := ρ h⁻¹ (ρ z.2.out x)

theorem inv_mul_out_mem_iwahori {h : Gv v m} {c : IwahoriPowerCoset v m M} (hc : projIwahoriCoset c = (h : IwahoriCoset v m)) : h⁻¹ * c.out ∈ IwahoriSubgroup₃ v m := by
  rw [iwahoriProjection_eq_mk_out, QuotientGroup.eq] at hc
  have := inv_mem hc
  simpa using this

theorem translatedPairTerm_eq (h : Gv v m) (x : N) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : translatedPairTerm ρ h x z = ρ (h⁻¹ * z.2.out) x := by
  rw [translatedPairTerm, map_mul, Module.End.mul_apply]

theorem translatedPairTerm_mem_fixed {h : Gv v m} {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) {z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M}
    (hz : projIwahoriCoset z.2 = (h : IwahoriCoset v m)) : translatedPairTerm ρ h x z ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M) := by
  rw [translatedPairTerm_eq]; exact iwahori_apply_mem_fixed_iwahoriPowerSubgroup ρ (inv_mul_out_mem_iwahori hz) hx

theorem translatedPairTerm_twistedAction {g g' h t : Gv v m} (htk : TwistedActionConditions g g' t) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) {z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M} (hz : projIwahoriCoset z.2 = (h : IwahoriCoset v m)) :
    translatedPairTerm ρ h x (twAct M htk z) = ρ ((h⁻¹ * t * h) * ((g * g')⁻¹ * t⁻¹ * (g * g'))) (translatedPairTerm ρ h x z) := by
  have hm : x ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  have hi0 := inv_mul_out_mem_iwahori hz
  have L : translatedPairTerm ρ h x (twAct M htk z) =
      ρ ((h⁻¹ * t * h) * ((h⁻¹ * z.2.out) * ((g * g')⁻¹ * t⁻¹ * (g * g')))) x := by
    show ρ h⁻¹ (ρ (t • iwahoriRightMul _ htk.m2 z.2).out x) = _
    rw [show ρ (t • iwahoriRightMul _ htk.m2 z.2).out x = ρ t (ρ (iwahoriRightMul _ htk.m2 z.2).out x) from TameTaylorWilesSystems.ParahoricHeckeTheory.cosetTranslate_smul hm t _,
      rho_rK ρ htk.m2 hx, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2; group
  rw [L, translatedPairTerm_eq, ← Module.End.mul_apply, ← map_mul, map_mul, Module.End.mul_apply,
    rho_comm ρ hi0 htk.m2 hx, ← Module.End.mul_apply, ← map_mul]
  congr 2; group

variable (M) in
def qSet (u : (Fv v)ˣ) (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : Finset (Fin m) :=
  Finset.univ.filter fun i => qPos M u i z

theorem qSet_twistedAction {g g' : Gv v m} (u : (Fv v)ˣ) (j : Fin m) (h : TwistedActionConditions g g' (diagonalUnitAt u j))
    (z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M) : qSet M u (twAct M h z) = qSet M u z :=
  Finset.filter_congr fun i _ => qPos_twistedAction_iff u i j h z

theorem erase_sum {g g' h : Gv v m} (hg : Mon g) (hg' : Mon g') (hh : Mon h) {ϖ u : (Fv v)ˣ}
    (hT : TaylorWilesLocalData₂ M ϖ u) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    ∑ z ∈ (pairsOverIwahoriCoset M g g' h).erase ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)), translatedPairTerm ρ h x z ∈
      ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u) := by
  have hgm : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g := hg
  have hgm' : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g' := hg'
  have hhm : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h := hh
  set z0 := ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)) with hz0
  set S' := (pairsOverIwahoriCoset M g g' h).erase z0 with hS'
  rw [← Finset.sum_fiberwise S' (qSet M u) (translatedPairTerm ρ h x)]
  refine Submodule.sum_mem _ fun Q _ => ?_
  set C := S'.filter fun z => qSet M u z = Q with hC
  have memC : ∀ z, z ∈ C ↔ z ≠ z0 ∧ z ∈ pairs M g g' ∧ projIwahoriCoset z.2 = (h : IwahoriCoset v m) ∧ qSet M u z = Q := by
    intro z; simp [hC, hS', pairsOverIwahoriCoset, and_assoc]
  rcases Q.eq_empty_or_nonempty with rfl | ⟨i, hiQ⟩
  · have hCe : C = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hne, hp, -, hq⟩ := (memC z).1 hz
      obtain ⟨i, hi⟩ := exists_Q hg hg' u hp hne
      have : i ∈ qSet M u z := by simp [qSet, hi]
      rw [hq] at this; simp at this
    rw [hCe, Finset.sum_empty]; exact Submodule.zero_mem _
  have htk := twistedActionConditions_diagonalUnitAt hgm hgm' hT.unit i
  obtain ⟨πh, hπh⟩ := exists_perm_monomial_inv_conj_diagonalUnitAt hhm
  obtain ⟨π2, hπ2⟩ := exists_perm_monomial_inv_conj_diagonalUnitAt (hgm.mul hgm')
  have ha : h⁻¹ * diagonalUnitAt u i * h ∈ IwahoriSubgroup₃ v m := by rw [hπh]; exact diagonalUnitAt_mem_iwahori hT.unit _
  have he : (h⁻¹ * diagonalUnitAt u i * h) * ((g * g')⁻¹ * (diagonalUnitAt u i)⁻¹ * (g * g')) =
      diagonalUnitAt u (πh i) * (diagonalUnitAt u (π2 i))⁻¹ := by
    rw [hπh, show (g * g')⁻¹ * (diagonalUnitAt u i)⁻¹ * (g * g') = ((g * g')⁻¹ * diagonalUnitAt u i * (g * g'))⁻¹ by group, hπ2]
  have stab : ∀ z ∈ C, twAct M htk z ∈ C := by
    intro z hz
    obtain ⟨hne, hp, hf, hq⟩ := (memC z).1 hz
    refine (memC _).2 ⟨fun e => hne (tw_inj htk (e.trans (tw_z0 htk).symm)), tw_pairs htk hp, ?_,
      by rw [qSet_twistedAction]; exact hq⟩
    rw [projIwahoriCoset_twistedAction_snd, hf, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have := inv_mem ha
    simpa [mul_assoc] using this
  let f : C → C := fun a => ⟨twAct M htk a.1, stab a.1 a.2⟩
  have hf : Function.Injective f := fun a b e => Subtype.ext (tw_inj htk (congrArg Subtype.val e))
  have hiter : ∀ (k : ℕ) (a : C), (f^[k] a).1 = (twAct M htk)^[k] a.1 := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  let E : N →+ N := (ρ (diagonalUnitAt u (πh i) * (diagonalUnitAt u (π2 i))⁻¹)).toAddMonoidHom
  have hEit : ∀ (k : ℕ) (w : N), (⇑E)^[k] w = ρ ((diagonalUnitAt u (πh i) * (diagonalUnitAt u (π2 i))⁻¹) ^ k) w := by
    intro k w
    rw [map_pow, Module.End.pow_apply]; rfl
  have key := NormFunctor.CyclicResidueUnitSums.cyc_sum f hf (fun a => translatedPairTerm ρ h x a.1) E M
    (fun a => by
      have hf2 := ((memC _).1 a.2).2.2.1
      show translatedPairTerm ρ h x (twAct M htk a.1) = _
      rw [translatedPairTerm_twistedAction ρ htk hx hf2, he]; rfl)
    (fun a => by
      rw [hEit]
      exact (mem_fixedVectors_iff_forall ρ).1 (translatedPairTerm_mem_fixed ρ hx ((memC _).1 a.2).2.2.1) _ (diU_mul_inv_pow_mem_iwahoriPowerSubgroup hT.unit _ _))
    (fun a => by
      have hp := Function.iterate_minimalPeriod (f := f) (x := a)
      have e1 := congrArg Subtype.val hp
      rw [hiter, ← tw_pow htk] at e1
      obtain ⟨-, -, -, hq⟩ := (memC _).1 a.2
      have hQ : qPos M u i a.1 := by
        have : i ∈ qSet M u a.1 := by rw [hq]; exact hiQ
        simpa [qSet] using this
      refine NormFunctor.CyclicResidueUnitSums.tw_dvd hT (hQ _ ⟨?_, ?_⟩)
      · rw [← projIwahoriCoset_twistedAction_fst (htk.pow _), e1]
      · rw [← projIwahoriCoset_twistedAction_snd (htk.pow _), e1])
    (ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u)).toAddSubgroup
    (fun a => by
      simp only [hEit]
      exact Submodule.subset_span ⟨πh i, π2 i, translatedPairTerm ρ h x a.1, translatedPairTerm_mem_fixed ρ hx ((memC _).1 a.2).2.2.1, rfl⟩)
    Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_coe_sort C (fun z => translatedPairTerm ρ h x z)] at key
  exact key

theorem fib_sum {g g' h : Gv v m} (hg : Mon g) (hg' : Mon g') (hh : Mon h) {ϖ u : (Fv v)ˣ}
    (hT : TaylorWilesLocalData₂ M ϖ u) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    ∑ z ∈ pairsOverIwahoriCoset M g g' h, translatedPairTerm ρ h x z -
      (if ((g * g' : Gv v m) : IwahoriCoset v m) = (h : IwahoriCoset v m) then ρ (h⁻¹ * (g * g')) x else 0) ∈
      ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u) := by
  have hm : x ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  have key := erase_sum ρ hg hg' hh hT hx
  set z0 := ((g : IwahoriPowerCoset v m M), ((g * g' : Gv v m) : IwahoriPowerCoset v m M)) with hz0
  by_cases e : ((g * g' : Gv v m) : IwahoriCoset v m) = (h : IwahoriCoset v m)
  · have hz : z0 ∈ pairsOverIwahoriCoset M g g' h := Finset.mem_filter.2 ⟨z0_mem g g', by rw [hz0, projIwahoriCoset_mk]; exact e⟩
    rw [if_pos e, ← Finset.add_sum_erase _ _ hz]
    have : translatedPairTerm ρ h x z0 = ρ (h⁻¹ * (g * g')) x := by
      show ρ h⁻¹ (ρ ((g * g' : Gv v m) : IwahoriPowerCoset v m M).out x) = _
      rw [show ρ ((g * g' : Gv v m) : IwahoriPowerCoset v m M).out x = ρ (g * g') x from TameTaylorWilesSystems.ParahoricHeckeTheory.rb_coset_eq_apply hm _,
        ← Module.End.mul_apply, ← map_mul]
    rw [this, add_sub_cancel_left]; exact key
  · have hz : z0 ∉ pairsOverIwahoriCoset M g g' h := fun hz => e (by
      have := (Finset.mem_filter.1 hz).2; rwa [hz0, projIwahoriCoset_mk] at this)
    rw [if_neg e, sub_zero, ← Finset.erase_eq_of_notMem hz]
    exact key

end NormFunctor.TwistedFibreSums
end
end
