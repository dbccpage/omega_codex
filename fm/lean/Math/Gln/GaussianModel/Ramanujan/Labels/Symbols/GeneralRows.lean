import Gln.GaussianModel.Ramanujan.Labels.Symbols.GeneralPosition
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Group.Pi.Units

noncomputable section

namespace RamanujanBound.Labels

open TensorProduct Filter Topology MeasureTheory

variable {F K R B : Type} [Field F] [CommRing K] [Algebra F K] [Ring R] [Algebra F R] [Ring B] [Algebra F B]

theorem coef_baseChange (f : K →ₗ[F] F) (φ : R →ₗ[F] B) (x : K ⊗[F] R) : coef f (φ.baseChange K x) = φ (coef f x) := by
  induction x <;> simp_all

theorem HasCommutingMatrixRings.exists_row {T G ι : Type} {K : T → Type} [∀ l, CommRing (K l)] [∀ l, Nontrivial (K l)] [∀ l, Algebra F (K l)] [AddCommMonoid G]
    {ν : RankFn B} (h : HasCommutingMatrixRings ν .univ) (t : Finset T) (π : T → G →+ R →ₗ[F] B) (left : ∀ z g, ∃ g', ∀ l x, π l g' x = z * π l g x)
    (right : ∀ y g, ∃ g', ∀ l x, π l g' x = π l g (y * x)) (s : T → Finset ι) (φ : ∀ l, ι → K l ⊗[F] R) (x : T → R)
    (inv : ∀ l, ∃ ψ : ι → K l ⊗[F] R, ∑ i ∈ s l, ψ i * φ l i = 1 ⊗ₜ x l) (g₀ : T → G) {δ : ℝ} (pos : 0 < δ) :
    ∃ g : ι → G, ∀ l ∈ t, NearUnit ν (ν (π l (g₀ l) (x l) - 1) + δ) (∑ i ∈ s l, (π l (g i)).baseChange (K l) (φ l i)) := by
  classical
  refine h.exists_general t (G := ι → G) (fun l => ⟨⟨fun g => ∑ i ∈ s l, (π l (g i)).baseChange (K l) (φ l i), by simp⟩, by simp [Finset.sum_add_distrib]⟩)
    (fun z _ g => ?_) _ (fun l _ => ⟨(π l (g₀ l)).baseChange (K l) (1 ⊗ₜ x l), ?_, 1, isUnit_one, fun f => ?_⟩) pos
  · choose g' e using left z
    refine ⟨fun i => g' (g i), fun l => (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.mul_sum ..).symm⟩
    induction φ l i with
    | tmul => simp [e]
    | add _ _ h k => simp only [map_add, mul_add, h, k]
  · obtain ⟨ψ, e⟩ := inv l
    rw [← e, map_sum]
    refine sum_mem fun i m => ?_
    induction ψ i with
    | add _ _ h k => rw [add_mul, map_add]; exact add_mem h k
    | tmul b y =>
      obtain ⟨g, e⟩ := right y (g₀ l)
      have : (π l (g₀ l)).baseChange (K l) (b ⊗ₜ y * φ l i) = b • (π l g).baseChange (K l) (φ l i) := by
        induction φ l i with
        | tmul => simp [e, smul_tmul']
        | add _ _ h k => simp only [map_add, mul_add, smul_add, h, k]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i g, (Finset.sum_eq_single_of_mem i m fun j _ n => by simp [n]).trans (by simp)⟩)
  · rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.one_def, ← tmul_sub, coef_tmul, Algebra.smul_def]; exact ν.mul_le_right ..

theorem exists_kill (reg : ∀ x : R, ∃ y, x * y * x = x) (ν : RankFn R) {J : Type} (s : Finset J) (y : J → R) :
    ∃ x, ν (x - 1) ≤ ∑ j ∈ s, ν (y j) ∧ ∀ j ∈ s, x * y j = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert j s n ih =>
    obtain ⟨x, l, h⟩ := ih
    obtain ⟨z, e⟩ := reg (x * y j)
    refine ⟨(1 - x * y j * z) * x, ?_, Finset.forall_mem_insert .. |>.2 ⟨by rw [mul_assoc _ x, sub_mul, e]; simp, fun i m => by simp [mul_assoc _ x, h i m]⟩⟩
    rw [show (1 - x * y j * z) * x - 1 = x * y j * -(z * x) + (x - 1) by noncomm_ring, Finset.sum_insert n]
    exact (ν.add_le ..).trans (add_le_add ((ν.mul_le_left ..).trans (ν.mul_le_right ..)) l)

variable {I : Type} {A : I → Type} [∀ i, Ring (A i)] {l : Filter I} {ν : ∀ i, RankFn (A i)}

variable (l ν) in
def killing : Filter (∀ i, A i) := ⨅ y : {y // RingLim.mk l ν y = 0}, 𝓟 {x | x * y.1 = 0}

theorem eventually_kills {y} (h : RingLim.mk l ν y = 0) : ∀ᶠ x in killing l ν, x * y = 0 := mem_iInf_of_mem ⟨y, h⟩ (mem_principal_self _)

theorem tendsto_killing (z : ∀ i, A i) : Tendsto (· * z) (killing l ν) (killing l ν) :=
  tendsto_iInf.2 fun y => tendsto_principal.2 (by simpa [mul_assoc] using eventually_kills (l := l) (ν := ν) (y := z * y) (by simp [y.2]))

theorem frequently_killing (reg : ∀ i (x : A i), ∃ y, x * y * x = x) : ∃ᶠ x in killing l ν, RingLim.mk l ν x = 1 := by
  refine (hasBasis_iInf_principal_finite _).frequently_iff.2 fun s fin => ?_
  choose x near h using fun i => exists_kill (reg i) (ν i) fin.toFinset fun y => y.1 i
  exact ⟨x, Set.mem_iInter₂.2 fun y m => funext fun i => h i y (by simpa), RingLim.mk_eq_mk.2 (squeeze_zero (by simp) near
    (by simpa using tendsto_finsetSum fin.toFinset fun y _ => RingLim.mk_eq_zero.1 y.2))⟩

variable [∀ i, Algebra F (A i)]

section

variable [Module.Finite F K]

theorem exists_unit_pi {x : ∀ i, K ⊗[F] A i} {ε : I → ℝ} (s : Set I) (h : ∀ i ∈ s, NearUnit (ν i) (ε i) (x i)) :
    ∃ v : K ⊗[F] ∀ i, A i, IsUnit v ∧ ∀ i ∈ s, ∀ f, ν i (coef f (x i) - coef f v i) ≤ ε i := by
  let b := Module.finBasis F K
  have (i : I) : ∃ u, IsUnit u ∧ (i ∈ s → ∀ f, ν i (coef f (x i - u)) ≤ ε i) := by
    by_cases k : i ∈ s
    exacts [(h i k).imp (by grind), ⟨1, by simp [k]⟩]
  choose u unit hu using this
  let E := RingHom.pi fun i => (ext K (Pi.evalAlgHom F A i)).toRingHom
  have c (f : K →ₗ[F] F) (y : K ⊗[F] ∀ i, A i) (i) : coef f y i = coef f (E y i) := (coef_ext f (Pi.evalAlgHom F A i) y).symm
  have bij : Function.Bijective E := by
    refine ⟨fun y z e => ?_, fun y => ⟨∑ t, b t ⊗ₜ fun i => coef (b.coord t) (y i), funext fun i => by simp [E, sum_coef]⟩⟩
    rw [← sum_coef b y, ← sum_coef b z]; congr! 2 with t; funext i; rw [c, c, e]
  obtain ⟨v, rfl⟩ := bij.2 u
  exact ⟨v, (isUnit_map_iff (RingEquiv.ofBijective E bij) v).1 (Pi.isUnit_iff.2 unit), fun i m f => by simpa [c] using hu i m f⟩

end

variable {k : Type} [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]

variable (F k l ν) in
structure Column (ι : Type) where
  K : Subalgebra F k
  [finite : Module.Finite F K]
  s : Finset ι
  φ : ι → K ⊗[F] ∀ i, A i
  inv (z) : RingLim.mk l ν z = 1 → ∃ x, RingLim.mk l ν x = 1 ∧ ∃ ψ : ι → K ⊗[F] ∀ i, A i, ∑ i ∈ s, ψ i * (1 ⊗ₜ z * φ i) = 1 ⊗ₜ x

attribute [instance] Column.finite

theorem exists_column (reg : ∀ i (x : A i), ∃ y, x * y * x = x) {ι : Type} {s : Finset ι} {φ ψ : ι → k ⊗[F] RingLim l ν} (h : ∑ i ∈ s, ψ i * φ i = 1) :
    ∃ c : Column F l ν k ι, c.s = s ∧ ∀ i ∈ s, Algebra.TensorProduct.map c.K.val (RingLim.mkₐ l ν F) (c.φ i) = φ i := by
  classical
  have lift (x : k ⊗[F] RingLim l ν) : ∀ᶠ t : Finset k in atTop, ∃ y, Algebra.TensorProduct.map (Algebra.adjoin F (t : Set k)).val (RingLim.mkₐ l ν F) y = x := by
    induction x with
    | tmul b x =>
      obtain ⟨x, rfl⟩ := RingLim.mk_surjective l ν x
      exact (eventually_ge_atTop {b}).mono fun t m => ⟨⟨b, Algebra.subset_adjoin (by simpa using m)⟩ ⊗ₜ x, rfl⟩
    | add _ _ h k => filter_upwards [h, k]; rintro t ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add ..⟩
  obtain ⟨t, ht⟩ := (s.eventually_all.2 fun i _ => (lift (φ i)).and (lift (ψ i))).exists
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := F) t.finite_toSet fun x _ => Algebra.IsIntegral.isIntegral x
  generalize Algebra.adjoin F (t : Set k) = K at *
  choose! φ' e using fun i m => (ht i m).1
  choose! ψ' e' using fun i m => (ht i m).2
  refine ⟨⟨K, s, φ', fun z one => ?_⟩, rfl, e⟩
  obtain ⟨w, hw⟩ : ∃ w, ∑ i ∈ s, ψ' i * (1 ⊗ₜ z * φ' i) - 1 = w := ⟨_, rfl⟩
  have zero : ext K (RingLim.mkₐ l ν F) w = 0 := Module.Flat.rTensor_preserves_injective_linearMap K.val.toLinearMap Subtype.val_injective <| by
    trans Algebra.TensorProduct.map K.val (RingLim.mkₐ l ν F) w
    · clear hw; induction w with
      | add _ _ h k => simp only [map_add, h, k]
      | _ => simp
    rw [map_zero, ← hw, map_sub, map_one, sub_eq_zero, ← h, map_sum]
    exact Finset.sum_congr rfl fun i m => by simp [e i m, e' i m, one, ← Algebra.TensorProduct.one_def]
  let b := Module.finBasis F K
  obtain ⟨x, one, kill⟩ := ((frequently_killing (l := l) (ν := ν) reg).and_eventually (eventually_all.2 fun t =>
    eventually_kills (y := coef (b.coord t) w) (by rw [← RingLim.mkₐ_apply l ν F, ← coef_ext, zero, map_zero]))).exists
  refine ⟨x, one, fun i => 1 ⊗ₜ x * ψ' i, ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sub_eq_iff_eq_add.1 hw, ← sum_coef b w]; simp [mul_add, Finset.mul_sum, kill]

omit [Algebra.IsAlgebraic F k] in
theorem Column.isUnit {ι J : Type} {B : J → Type} [∀ j, Ring (B j)] [∀ j, Algebra F (B j)] {l' : Filter J} {ν' : ∀ j, RankFn (B j)} (c : Column F l ν k ι)
    (α : ι → RingLim l ν →ₗ[F] RingLim l' ν') (β : ι → ∀ j, (∀ i, A i) →ₗ[F] B j) (e : ∀ i x, α i (RingLim.mk l ν x) = RingLim.mk l' ν' fun j => β i j x)
    {ε : J → ℝ} (lim : Tendsto ε l' (𝓝 0)) (h : ∀ᶠ j in l', NearUnit (ν' j) (ε j) (∑ i ∈ c.s, (β i j).baseChange c.K (c.φ i))) :
    IsUnit (∑ i ∈ c.s, (α i).baseChange k (Algebra.TensorProduct.map c.K.val (RingLim.mkₐ l ν F) (c.φ i))) := by
  obtain ⟨v, unit, near⟩ := exists_unit_pi {j | NearUnit (ν' j) (ε j) (∑ i ∈ c.s, (β i j).baseChange c.K (c.φ i))} fun _ => id
  have : ∑ i ∈ c.s, (α i).baseChange c.K (ext c.K (RingLim.mkₐ l ν F) (c.φ i)) = ext c.K (RingLim.mkₐ l' ν' F) v := by
    rw [← sum_coef (Module.finBasis F c.K) (∑ i ∈ c.s, _), ← sum_coef (Module.finBasis F c.K) (ext c.K _ v)]; congr! 2 with t
    simp only [map_sum, coef_baseChange, coef_ext, RingLim.mkₐ_apply, e]
    rw [← map_sum]
    exact RingLim.mk_eq_mk.2 (squeeze_zero' (by simp) (h.mono fun j m => by simpa [coef_baseChange] using near j m _) lim)
  convert (unit.map (ext c.K (RingLim.mkₐ l' ν' F))).map (Algebra.TensorProduct.map c.K.val (.id F _)) using 1
  rw [← this, map_sum]; congr! 1 with i
  induction c.φ i with
  | add _ _ h k => simp only [map_add, h, k]
  | _ => simp

theorem exists_row {A : ℕ → Type} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] {l : Filter ℕ} (le : l ≤ atTop) {ν : ∀ i, RankFn (A i)}
    (reg : ∀ i (x : A i), ∃ y, x * y * x = x) (sp : ∀ i, HasCommutingMatrixRings (ν i) .univ) {J ι : Type} [Countable J] [Fintype ι] (φ : J → ι → k ⊗[F] RingLim l ν)
    (h : ∀ j, ∃ ψ : ι → k ⊗[F] RingLim l ν, ∑ i, ψ i * φ j i = 1) : ∃ g : ι → RingLim l ν, ∀ j, IsUnit (∑ i, 1 ⊗ₜ g i * φ j i) := by
  classical
  choose c all e using fun j => (h j).elim fun _ => exists_column reg
  choose x one ψ inv using fun j => (c j).inv 1 (map_one _)
  obtain ⟨t, ht⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  choose g hg using fun n => (sp n).exists_row (F := F) (t n) (fun _ => (LinearMap.mul F (A n)).toAddMonoidHom) (fun z g => ⟨z * g, fun _ => mul_assoc _ _⟩)
    (fun y g => ⟨g * y, fun _ => mul_assoc _ _⟩) (fun j => (c j).s) (fun j i => ext (c j).K (Pi.evalAlgHom F A n) ((c j).φ i)) (x · n)
    (fun j => ⟨fun i => ext (c j).K (Pi.evalAlgHom F A n) (ψ j i), by
      simpa [← Algebra.TensorProduct.one_def] using congrArg (ext (c j).K (Pi.evalAlgHom F A n)) (inv j)⟩) 1 (Nat.one_div_pos_of_nat (n := n))
  refine ⟨fun i => RingLim.mk l ν (g · i), fun j => ?_⟩
  have := (c j).isUnit (fun i => LinearMap.mul F _ (RingLim.mk l ν (g · i))) (fun i n => LinearMap.mul F _ (g n i) ∘ₗ .proj n)
    (fun i x => (map_mul ..).symm) (ε := fun n => ν n (1 * x j n - 1) + 1 / (n + 1))
    (by simpa using (RingLim.mk_eq_mk.1 (one j)).add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left le))
    (((ht.eventually_ge_atTop {j}).filter_mono le).mono fun n m => by simp only [LinearMap.baseChange_comp]; exact hg n j (by simpa using m))
  rw [all] at this; convert this using 2 with i m
  rw [e j i m]
  induction φ j i with
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | _ => simp

end RamanujanBound.Labels
