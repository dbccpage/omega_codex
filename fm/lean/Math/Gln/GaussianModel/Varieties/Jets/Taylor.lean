import Gln.GaussianModel.Varieties.Jets.Regularity
import Gln.GaussianModel.Varieties.Jets.EtaleChart
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function TensorProduct
open MvPolynomial (aeval)

variable {k : Type} [CommRing k] {X Y : Variety k} {S : Blocks}

@[elab_as_elim] theorem box_induction {C : (X.prod Y).A → Prop} (mul : ∀ a b, C ((X.snd Y).ring b * (X.fst Y).ring a))
    (add : ∀ r s, C r → C s → C (r + s)) (r) : C r :=
  TensorProduct.inductionOn (R := k) (M := X.A) (N := Y.A) r (fun a b => (show (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] Y.A) = a ⊗ₜ b by simp) ▸ mul a b) add

theorem exists_cancel {A : Type} [CommRing A] [IsNoetherianRing A] (f : A) : ∃ C : ℕ, ∀ (n : ℕ) a, f ^ n * a = 0 → f ^ C * a = 0 :=
  (LinearMap.mulLeft A f).eventually_iSup_ker_pow_eq.exists.imp fun C h n a z => by
    simpa using h.le (Submodule.mem_iSup_of_mem n (show a ∈ _ by simpa))

abbrev Multi (S : Blocks) := ∀ i, Fin (S.factor i).d → ℕ

def Multi.ord (α : Multi S) (i : S.ι) : ℕ := ∑ r, α i r

def boundedMultiIndices (t : S.ι → ℕ) : Finset (Multi S) := Fintype.piFinset fun i => (range (t i)).biUnion (Nat.antidiagonalTuple _)

theorem mem_boundedMultiIndices {t} {α : Multi S} : α ∈ boundedMultiIndices t ↔ ∀ i, α.ord i < t i := by simp [boundedMultiIndices, Nat.mem_antidiagonalTuple, Multi.ord]

abbrev Charts (S : Blocks) := ∀ i, Chart (S.factor i)

variable (X) in
structure FirstVariableOperator where
  hom : (X.prod X).A →+ X.A
  map_mul (a r) : hom ((X.snd X).ring a * r) = a * hom r

def FirstVariableOperator.Kills (D : FirstVariableOperator X) (J : Ideal (X.prod X).A) : Prop := ∀ r ∈ J, D.hom r = 0

theorem FirstVariableOperator.Kills.iSup {D : FirstVariableOperator X} {ι : Type} {J : ι → Ideal _} (h : ∀ i, D.Kills (J i)) : D.Kills (⨆ i, J i) := fun _ m =>
  Submodule.iSup_induction J (motive := (D.hom · = 0)) m h (map_zero _) (by simp +contextual)

variable (e : Embedded X S) (χ : Charts S) {t : S.ι → ℕ}

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

def mon (j : ∀ i, (S.factor i).Var) (v : S.ι → ℕ) : X.A := ∏ i, (e.system i).val (j i) ^ v i

theorem mon_add (j v w) : mon e j (v + w) = mon e j v * mon e j w := by simp [mon, pow_add, prod_mul_distrib]

theorem mon_smul (j v) (c : ℕ) : mon e j (c • v) = mon e j v ^ c := by simp [mon, pow_mul', prod_pow]

theorem axes_val (u j) : (e.axes u).val j = mon e (S.axis j) u := by simp [Embedded.axes, Blocks.axes, mon, Embedded.system]

theorem mon_mem (j v) : mon e j v ∈ X.deg (e.unit v) := by obtain ⟨j, rfl⟩ := S.axis_surjective j; exact axes_val e v j ▸ (e.axes v).mem j

def diff (i : S.ι) (p : (S.factor i).Var) : (X.prod X).A := 𝔵 ((e.system i).val p) - 𝔶 ((e.system i).val p)

def affine (i : S.ι) : Ideal (X.prod X).A := .span (.range (diff e i))

theorem diff_mem (i p) : diff e i p ∈ affine e i := Ideal.subset_span ⟨p, rfl⟩

theorem minor_eq (i p q) : e.minor i p q = 𝔶 ((e.system i).val q) * diff e i p - 𝔶 ((e.system i).val p) * diff e i q := by
  simp only [Embedded.minor, diff]; ring

theorem minor_mem_diag (i p q) : e.minor i p q ∈ e.diag i := Ideal.subset_span ⟨(p, q), rfl⟩

theorem diag_le_affine (i) : e.diag i ≤ affine e i := Ideal.span_le.2 <| Set.range_subset_iff.2 fun _ =>
  minor_eq e .. ▸ sub_mem (Ideal.mul_mem_left _ _ (diff_mem e i _)) (Ideal.mul_mem_left _ _ (diff_mem e i _))

def den (i : S.ι) : X.A := aeval (e.system i).val (χ i).f

variable {e χ} in
theorem axis_dvd_den (i) : (e.system i).val (χ i).axis ∣ den e χ i := by simpa using! map_dvd (MvPolynomial.aeval (e.system i).val) (χ i).axis_dvd

def mono (α : Multi S) : (X.prod X).A := ∏ i, ∏ r, diff e i ((χ i).free r) ^ α i r

def zeta (α : Multi S) : (X.prod X).A := ∏ i, ∏ r, e.minor i ((χ i).free r) (χ i).axis ^ α i r

theorem zeta_mem (α) : zeta e χ α ∈ (X.prod X).deg (e.unit α.ord, e.unit α.ord) := by
  refine (X.prod X).O.mem_of_eq (SetLike.prod_mem_graded (X.prod X).deg _ _ fun i _ =>
    SetLike.prod_pow_mem_graded (X.prod X).deg _ _ (α i) fun r _ => e.minor_mem i _ _) ?_
  have : e.unit α.ord = ∑ i, α.ord i • (e.system i).deg := by
    simp only [← e.unit_single, ← e.unit_times]
    exact (congrArg e.unitHom (by ext; simp [Pi.single_apply])).trans (map_sum ..)
  simp only [this, Multi.ord, sum_smul, prod_mk_sum]; rfl

theorem map_aeval_int {A L σ : Type} [CommRing A] [CommRing L] {_ : Algebra ℤ A} {_ : Algebra ℤ L} (φ : A →+* L) (y : σ → A) (g : MvPolynomial σ ℤ) :
    aeval (fun p => φ (y p)) g = φ (aeval y g) := by induction g using MvPolynomial.induction_on <;> simp [*]

theorem aeval_map_system_eqs_eq_zero {L : Type} [CommRing L] {_ : Algebra ℤ L} (φ : X.A →+* L) (i) : ∀ g ∈ (S.factor i).eqs, aeval (fun p => φ ((e.system i).val p)) g = 0 :=
  fun g m => (map_aeval_int φ _ g).trans ((congrArg φ (e.aeval_system i g m)).trans φ.map_zero)

theorem exists_expand (t r) : ∃ g : Multi S → X.A,
    𝔶 (∏ i, den e χ i ^ (2 * t i)) * r - ∑ α ∈ boundedMultiIndices t, 𝔶 (g α) * mono e χ α ∈ ⨆ i, affine e i ^ t i ⊔ .span {diff e i (χ i).axis} := by
  suffices ∀ (L : Type) [CommRing L] (π : (X.prod X).A →+* L), (∀ i, affine e i ^ t i ⊔ .span {diff e i (χ i).axis} ≤ RingHom.ker π) →
      ∃ g : Multi S → X.A, π (𝔶 (∏ i, den e χ i ^ (2 * t i)) * r) = π (∑ α ∈ boundedMultiIndices t, 𝔶 (g α) * mono e χ α) from
    (this _ (Ideal.Quotient.mk _) (iSup_le_iff.1 Ideal.mk_ker.ge)).imp fun _ => Ideal.Quotient.eq.1
  intro L _ π ker
  let := (π.comp 𝔶).toAlgebra
  have alg (a) : algebraMap X.A L a = π (𝔶 a) := rfl
  let w (i p) := π (diff e i p)
  have hw (i p) : algebraMap X.A L ((e.system i).val p) + w i p = π (𝔵 ((e.system i).val p)) := by simp only [alg, w, diff, map_sub]; ring
  have nil (i) : Ideal.span (.range (w i)) ^ t i = ⊥ := by
    rw [← (Ideal.map_eq_bot_iff_le_ker π).2 (le_sup_left.trans (ker i)), Ideal.map_pow, affine, Ideal.map_span, ← Set.range_comp]; rfl
  let N := Algebra.adjoin X.A (.range fun r : Σ i, Fin (S.factor i).d => w r.1 ((χ _).free r.2))
  have key (s : Finset S.ι) : ∀ m ∈ s.sup fun i => Algebra.adjoin X.A (.range (w i)), (∏ i ∈ s, den e χ i ^ (2 * t i)) • m ∈ N := by
    induction s using Finset.induction with
    | empty => exact fun m h => N.smul_mem (bot_le (a := N) h) _
    | insert i s n ih =>
      rw [sup_insert, prod_insert n]
      refine fun m h => Submodule.mul_induction_on ((Subalgebra.mul_toSubmodule ..).ge h) (fun a ha b hb => ?_) (by simp +contextual [add_mem])
      rw [← smul_mul_smul_comm]
      exact N.mul_mem ((χ i).poles (w := w i) (e.aeval_system i) (by simp only [hw]; exact aeval_map_system_eqs_eq_zero e (π.comp 𝔵) i)
        (ker i (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (nil i) (N := N) (fun r => by exact Algebra.subset_adjoin ⟨⟨i, r⟩, rfl⟩) ha) (ih b hb)
  have span : N.toSubmodule ≤ .span X.A ((fun α => π (mono e χ α)) '' boundedMultiIndices t) := (Algebra.adjoin_toSubmodule_le _).2 fun m h => by
    obtain ⟨α, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 h
    rw [Fintype.prod_sigma]
    by_cases! h : ∀ i, ∑ r, α ⟨i, r⟩ < t i
    · exact Submodule.subset_span ⟨fun i r => α ⟨i, r⟩, mem_boundedMultiIndices.2 h, by simp [mono, w]⟩
    obtain ⟨i, h⟩ := h
    rw [prod_eq_zero (mem_univ i) ((nil i).le (Ideal.pow_le_pow_right h ?_))]
    · exact zero_mem _
    rw [← prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun r _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self _)) _
  have all : π r ∈ univ.sup fun i => Algebra.adjoin X.A (.range (w i)) := by
    refine box_induction (e.surjective.forall.2 fun a b => ?_) (by simp +contextual [add_mem]) r
    refine map_mul π .. ▸ mul_mem (Subalgebra.algebraMap_mem _ b) ?_
    induction a using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.algHom_C, Map.Linear.commutes, ← Map.Linear.commutes (f := X.snd X), ← alg]; exact Subalgebra.algebraMap_mem ..
    | add _ _ a b => simpa only [map_add] using add_mem a b
    | mul_X a v h =>
      simp only [map_mul]
      exact mul_mem h (Set.mem_of_eq_of_mem (hw v.1 v.2).symm (Subalgebra.add_mem _ (Subalgebra.algebraMap_mem ..)
        (le_sup (f := fun i => Algebra.adjoin X.A (.range (w i))) (mem_univ v.1) (Algebra.subset_adjoin ⟨_, rfl⟩))))
  refine ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 (span (key _ _ all))).imp fun g h => ?_
  simpa only [map_sum, map_mul, Algebra.smul_def, alg] using h.symm

theorem coeff_eq_zero {σ ι B : Type} [CommRing B] [Fintype ι] {f : ι → σ} (inj : Injective f) (n : ℕ) :
    ∀ P ∈ Ideal.span (.range fun r => (.X (f r) : MvPolynomial σ B)) ^ n, ∀ m : σ →₀ ℕ, ∑ r, m (f r) < n → P.coeff m = 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine fun P h m l => Submodule.mul_induction_on h (fun P h a ha => ?_) (by simp +contextual)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
    rw [mul_sum, MvPolynomial.coeff_sum]
    refine sum_eq_zero fun r _ => ?_
    rw [← mul_assoc, MvPolynomial.coeff_mul_X', ite_eq_right_iff]
    refine fun p => ih _ (Ideal.mul_mem_right _ _ h) _ ((sum_lt_sum (by simp) ⟨r, mem_univ _, ?_⟩).trans_le (Nat.le_of_lt_succ l))
    simpa [Nat.pos_iff_ne_zero] using p

theorem exists_coeff {B : Type} [CommRing B] [Algebra k B] (φ : X.A →ₐ[k] B) (unit : ∀ i, IsUnit (φ (den e χ i))) (t) :
    ∃ δ : Multi S → (X.prod X).A →+ B, ∀ α ∈ boundedMultiIndices t, (∀ a r, δ α (𝔶 a * r) = φ a * δ α r) ∧
      (∀ i, ∀ r ∈ affine e i ^ (α.ord i + 1) ⊔ .span {diff e i (χ i).axis}, δ α r = 0) ∧ ∀ β, δ α (mono e χ β) = if α = β then 1 else 0 := by
  let P := MvPolynomial (Σ i, Fin (S.factor i).d) B
  let Z (i) : Ideal P := .span (.range fun r => .X ⟨i, r⟩)
  obtain ⟨L, _, _, π, onto, ker⟩ : ∃ (L : Type) (_ : CommRing L) (_ : Algebra k L) (π : P →ₐ[k] L), Surjective π ∧ ∀ p, π p = 0 ↔ p ∈ ⨆ i, Z i ^ t i :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  let ψ := π.comp ((IsScalarTower.toAlgHom k B P).comp φ)
  choose x near free eqs using fun i => (χ i).exists_lift (aeval_map_system_eqs_eq_zero e ψ.toRingHom i)
    ((map_aeval_int ψ.toRingHom _ _).symm ▸ ((unit i).map MvPolynomial.C).map π) (N := (Z i).map π) (n := t i)
    (by rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; exact fun p m => (ker p).2 (Ideal.mem_iSup_of_mem i m))
    (Option.elim · 0 fun r => ⟨_, Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r, rfl⟩)⟩)
  let τ : (X.prod X).A →+* L := (Algebra.TensorProduct.productMap
    (e.desc (aeval fun v : S.Var => x v.1 v.2) (Blocks.ideal_le_ker (by simpa using eqs))) ψ).toRingHom
  have τy (a) : τ (𝔶 a) = π (.C (φ a)) := Algebra.TensorProduct.productMap_right_apply ..
  have τd (i p) : τ (diff e i p) = x i p - ψ.toRingHom ((e.system i).val p) :=
    (map_sub ..).trans (congrArg₂ _ ((Algebra.TensorProduct.productMap_left_apply ..).trans ((e.desc_reduce ..).trans (MvPolynomial.aeval_X ..))) (τy _))
  let m (α : Multi S) := Finsupp.equivFunOnFinite.symm fun r : Σ i, Fin (S.factor i).d => α r.1 r.2
  have low (α i n) (l : Multi.ord α i < n) (p) (h : p ∈ Z i ^ n) : p.coeff (m α) = 0 := coeff_eq_zero sigma_mk_injective n p h _ l
  have ex (α) (h : α ∈ boundedMultiIndices t) : ∃ c : L →+ B, ∀ p, c (π p) = p.coeff (m α) :=
    ⟨π.toAddMonoidHom.liftOfSurjective onto ⟨(MvPolynomial.lcoeff B (m α)).toAddMonoidHom, fun p z =>
      Submodule.iSup_induction _ (motive := fun p : P => p.coeff (m α) = 0) ((ker p).1 z) (fun i => low α i _ (mem_boundedMultiIndices.1 h i)) (by simp)
        fun _ _ a b => (congrArg₂ (· + ·) a b).trans (add_zero 0)⟩,
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  choose! c hc using ex
  refine ⟨fun α => (c α).comp τ, fun α h => ⟨fun a r => ?_, fun i r hr => ?_, fun β => ?_⟩⟩
  all_goals simp only [show ∀ r, (c α).comp (τ : _ →+ L) r = c α (τ r) from fun _ => rfl]
  · obtain ⟨p, q⟩ := onto (τ r)
    rw [map_mul, τy, ← q, ← map_mul, hc α h, hc α h, MvPolynomial.coeff_C_mul]
  · suffices affine e i ^ (α.ord i + 1) ⊔ .span {diff e i (χ i).axis} ≤ ((Z i ^ (α.ord i + 1)).map π).comap τ by
      obtain ⟨p, l, q⟩ := (Ideal.mem_map_iff_of_surjective π onto).1 (this hr)
      rw [← q, hc α h, low α i _ (Nat.lt_succ_self _) p l]
    refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · rw [Ideal.map_pow]
      exact (Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun p => Ideal.mem_comap.2 (τd i p ▸ near i p))) _).trans (Ideal.le_comap_pow ..)
    · rw [Ideal.mem_comap, τd, free]; exact zero_mem _
  · have : τ (mono e χ β) = π (.monomial (m β) 1) := by
      simp only [mono, map_prod, map_pow, τd, free]
      simp [MvPolynomial.monomial_eq, Fintype.prod_sigma, m]
    have i : m β = m α ↔ α = β := ⟨fun h => funext₂ fun i r => DFunLike.congr_fun h.symm ⟨i, r⟩, fun h => h ▸ rfl⟩
    simp only [this, hc α h, MvPolynomial.coeff_monomial, i]

structure Taylor (t : S.ι → ℕ) (w : X.A) (D : Multi S → FirstVariableOperator X) : Prop where
  kills : ∀ α ∈ boundedMultiIndices t, ∀ i, (D α).Kills (affine e i ^ (α.ord i + 1) ⊔ .span {diff e i (χ i).axis})
  dual : ∀ α ∈ boundedMultiIndices t, ∀ β, (D α).hom (mono e χ β) = if α = β then w else 0
  expand (r) : 𝔶 w * r - ∑ α ∈ boundedMultiIndices t, 𝔶 ((D α).hom r) * mono e χ α ∈ ⨆ i, affine e i ^ t i ⊔ .span {diff e i (χ i).axis}

theorem exists_taylor [IsNoetherianRing k] : ∃ C, ∀ t, ∃ D, Taylor e χ t (∏ i, den e χ i ^ (C + 2 * t i)) D := by
  let f := ∏ i, den e χ i
  refine (exists_cancel f).imp fun C cancel t => ?_
  let φ := IsScalarTower.toAlgHom k X.A (Localization.Away f)
  have inj {a b} (h : φ a = φ b) : f ^ C * a = f ^ C * b := by
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq f h
    linear_combination cancel n (a - b) (by linear_combination h)
  obtain ⟨δ, hδ⟩ := exists_coeff e χ φ (fun i => IsLocalization.Away.isUnit_of_dvd f (dvd_prod_of_mem _ (mem_univ i))) t
  choose g hg using exists_expand e χ t
  rw [show ∏ i, den e χ i ^ (C + 2 * t i) = f ^ C * ∏ i, den e χ i ^ (2 * t i) by simp [f, pow_add, prod_mul_distrib, prod_pow]]
  generalize ∏ i, den e χ i ^ (2 * t i) = w at hg
  have key (α) (h : α ∈ boundedMultiIndices t) (r) : φ (g r α) = φ w * δ α r := by
    have ⟨a, b, c⟩ := hδ α h
    have := Submodule.iSup_induction _ (motive := (δ α · = 0)) (hg r)
      (fun i r m => b i r (sup_le_sup_right (α := Ideal _) (Ideal.pow_le_pow_right (I := affine e i) (mem_boundedMultiIndices.1 h i)) _ m)) (map_zero _) (by simp +contextual)
    simp only [map_sub, map_sum, a, c, sub_eq_zero] at this
    simp [this, h]
  have ex (α) (h : α ∈ boundedMultiIndices t) : ∃ D : FirstVariableOperator X, ∀ r, D.hom r = f ^ C * g r α :=
    ⟨⟨.mk' (f ^ C * g · α) fun _ _ => (inj (by simp only [map_add, key α h, mul_add])).trans (mul_add ..),
      fun _ _ => (inj (by simp only [map_mul, key α h, (hδ α h).1]; ring)).trans (mul_left_comm ..)⟩, fun _ => rfl⟩
  have : Nonempty (FirstVariableOperator X) := ⟨0, by simp⟩
  choose! D hD using ex
  refine ⟨D, fun α h i r m => ?_, fun α h β => ?_, fun r => ?_⟩
  · rw [hD α h, inj (b := 0) (by simp [key α h, (hδ α h).2.1 i r m]), mul_zero]
  · rw [hD α h, ← mul_ite_zero]
    exact inj (by simp [key α h, (hδ α h).2.2, apply_ite φ])
  · convert Ideal.mul_mem_left _ (𝔶 (f ^ C)) (hg r) using 1
    simp +contextual only [hD, map_mul, mul_sub, mul_sum, mul_assoc]

theorem exists_rescale {L : Type} [CommRing L] [Algebra k L] (π : (X.prod X).A →ₐ[k] L) (j) (unit : IsUnit (π (𝔵 (mon e j 1) * 𝔶 (mon e j 1)))) :
    ∃ θ : (X.prod X).A →+* L, (∀ a, θ (𝔶 a) = π (𝔶 a)) ∧ (∀ b, ∀ a ∈ X.deg (e.unit b), π (𝔵 (mon e j b)) * θ (𝔵 a) = π (𝔶 (mon e j b) * 𝔵 a)) ∧
      ∀ i, IsUnit (π (𝔵 ((e.system i).val (j i)))) ∧ ∀ p, π (𝔵 ((e.system i).val (j i))) * θ (diff e i p) = π (e.minor i p (j i)) := by
  simp only [mon, map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_univ_iff, Pi.one_apply, pow_one] at unit
  let χ : AddChar X.G L := ⟨fun g => (∏ i, ((unit.2 i).unit / (unit.1 i).unit) ^ e.degree.symm g i : Lˣ), by simp, by simp [zpow_add, prod_mul_distrib]⟩
  let θ : (X.prod X).A →+* L := (Algebra.TensorProduct.productMap (scale (π.comp (X.fst X).alg) χ) (π.comp (X.snd X).alg)).toRingHom
  have θy (a) : θ (𝔶 a) = π (𝔶 a) := Algebra.TensorProduct.productMap_right_apply ..
  have θx (b a) (h : a ∈ X.deg (e.unit b)) : π (𝔵 (mon e j b)) * θ (𝔵 a) = π (𝔶 (mon e j b) * 𝔵 a) := by
    rw [show θ (𝔵 a) = _ * π (𝔵 a) from (Algebra.TensorProduct.productMap_left_apply ..).trans (scale_apply _ χ h), ← mul_assoc, map_mul]
    have : (∏ i, (unit.1 i).unit ^ b i) * ∏ i, ((unit.2 i).unit / (unit.1 i).unit) ^ e.degree.symm (e.unit b) i = ∏ i, (unit.2 i).unit ^ b i := by
      simp [Embedded.unit, div_pow]
    refine congrArg (· * _) (.trans (congrArg (· * _) ?_) ((congrArg Units.val this).trans ?_)) <;> simp only [mon, map_prod, map_pow, Units.coe_prod] <;> rfl
  refine ⟨θ, θy, θx, fun i => ⟨unit.1 i, fun p => ?_⟩⟩
  have := θx _ _ (e.unit_single i ▸ (e.system i).mem p)
  rw [show mon e j (Pi.single i 1) = (e.system i).val (j i) by simp [mon, Pi.single_apply]] at this
  simp only [diff, Embedded.minor, map_sub, map_mul, mul_sub, this, θy]; ring

abbrev Charts.axis (i : S.ι) := (χ i).axis

theorem exists_pow_mem {A : Type} [CommRing A] [Algebra k A] {f a : A} {J : Ideal A}
    (h : ∀ (L : Type) [CommRing L] [Algebra k L] (π : A →ₐ[k] L), IsUnit (π f) → (∀ r ∈ J, π r = 0) → π a = 0) : ∃ n : ℕ, f ^ n * a ∈ J := by
  let L := Localization.Away (Ideal.Quotient.mk J f)
  obtain ⟨⟨_, n, rfl⟩, q⟩ := (IsLocalization.map_eq_zero_iff (.powers (Ideal.Quotient.mk J f)) L _).1 <|
    h L ((IsScalarTower.toAlgHom k _ L).comp (Ideal.Quotient.mkₐ k J)) (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk J f))
      fun r m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using q)⟩

def basic (b : S.ι → ℕ) (α : Multi S) : (X.prod X).A := 𝔵 (mon e χ.axis (b - α.ord)) * zeta e χ α

variable {e χ} in
theorem Taylor.form {w D b a} (T : Taylor e χ t w D) (le : t ≤ b + 1) (h : a ∈ X.deg (e.unit b)) : ∃ n : ℕ, (𝔵 (mon e χ.axis 1) * 𝔶 (mon e χ.axis 1)) ^ n *
    (𝔶 (w * mon e χ.axis b) * 𝔵 a - ∑ α ∈ boundedMultiIndices t, 𝔶 ((D α).hom (𝔵 a)) * basic e χ b α) ∈ e.thick t := exists_pow_mem (k := k) fun L _ _ π unit ker => by
  obtain ⟨θ, θy, θx, θd⟩ := exists_rescale e π _ unit
  have z : ⨆ i, affine e i ^ t i ⊔ .span {diff e i (χ i).axis} ≤ RingHom.ker θ := iSup_le fun i => by
    refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).2 ((θd i).1.mul_right_eq_zero.1 (((θd i).2 _).trans (by simp [Embedded.minor]))))
    rw [← Ideal.map_eq_bot_iff_le_ker, ← le_bot_iff, ← (Ideal.map_eq_bot_iff_le_ker π).2 fun r m => ker r (Ideal.mem_iSup_of_mem i m), Ideal.map_pow, Ideal.map_pow]
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun p => ?_))) _
    exact (Ideal.unit_mul_mem_iff_mem _ (θd i).1).1 ((θd i).2 p ▸ Ideal.mem_map_of_mem π (minor_mem_diag e i p _))
  have m (α) (h : α ∈ boundedMultiIndices t) : π (basic e χ b α) = π (𝔵 (mon e χ.axis b)) * θ (mono e χ α) := by
    conv_rhs => rw [← tsub_add_cancel_of_le (show α.ord ≤ b from fun i => Nat.le_of_lt_succ ((mem_boundedMultiIndices.1 h i).trans_le (le i))), mon_add]
    simp only [basic, map_mul, mul_assoc]
    congr 1
    simp only [zeta, mono, mon, map_prod, map_pow, ← (θd _).2, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Multi.ord]
  replace z := congrArg (π (𝔵 (mon e χ.axis b)) * ·) (z (T.expand (𝔵 a)))
  simp only [map_sub, map_sum, map_mul, θy, mul_sub, mul_sum, mul_left_comm (π (𝔵 _)), θx b a h, mul_zero] at z
  simpa +contextual only [map_sub, map_sum, map_mul, m, mul_assoc] using z

theorem exists_conormal (i p q) : ∃ n : ℕ, (𝔵 ((e.system i).val (χ i).axis) * 𝔶 (den e χ i)) ^ n * e.minor i p q ∈
    Ideal.span (.range fun r => e.minor i ((χ i).free r) (χ i).axis) ⊔ e.diag i ^ 2 := exists_pow_mem (k := k) fun L _ _ π unit ker => by
  rw [map_mul, IsUnit.mul_iff] at unit
  have u := unit.1
  let v := (isUnit_of_dvd_unit (map_dvd π (map_dvd 𝔶 (axis_dvd_den i))) unit.2).unit / u.unit
  let θ := scale (π.comp (X.fst X).alg) ⟨fun g => (v ^ e.degree.symm g i : Lˣ), by simp, by simp [zpow_add]⟩
  let w (p) := θ ((e.system i).val p) - π (𝔶 ((e.system i).val p))
  have θd (p) : π (𝔵 ((e.system i).val (χ i).axis)) * w p = π (e.minor i p (χ i).axis) := by
    have a : θ ((e.system i).val p) = v * π (𝔵 ((e.system i).val p)) := (scale_apply _ _ ((e.system i).mem p)).trans (congrArg (· * _) (by simp [Embedded.system]))
    have b : π (𝔵 ((e.system i).val (χ i).axis)) * v = π (𝔶 ((e.system i).val (χ i).axis)) := congrArg Units.val (mul_div_cancel u.unit _)
    simp only [w, a, Embedded.minor, map_sub, map_mul, ← b]; ring
  have z (p) : π (e.minor i p (χ i).axis) = 0 := by
    have := (χ i).generates (A := L) (w := w) (W := ⊥) (aeval_map_system_eqs_eq_zero e (π.toRingHom.comp 𝔶) i)
      (fun g m => .trans (by congr 2; ext; exact add_sub_cancel ..) (aeval_map_system_eqs_eq_zero e θ.toRingHom i g m))
      (u.mul_right_eq_zero.1 ((θd _).trans (by simp [Embedded.minor]))) (fun p q => (u.mul u).mul_right_eq_zero.1 <| by
        rw [mul_mul_mul_comm, θd, θd, ← map_mul]
        exact ker _ (Ideal.mem_sup_right (sq (e.diag i) ▸ Ideal.mul_mem_mul (minor_mem_diag e i _ _) (minor_mem_diag e i _ _)))) (by simp) p
    rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun r => u.mul_right_eq_zero.1 ((θd _).trans (ker _ (Ideal.mem_sup_left (Ideal.subset_span ⟨r, rfl⟩))))),
      sup_idem, map_aeval_int] at this
    rw [← θd, unit.2.mul_right_eq_zero.1 this, mul_zero]
  have a := z p
  have b := z q
  refine u.mul_right_eq_zero.1 ?_
  simp only [Embedded.minor, map_sub, map_mul] at a b ⊢
  linear_combination π (𝔵 ((e.system i).val q)) * a - π (𝔵 ((e.system i).val p)) * b

end GaussianVarieties.Jets
