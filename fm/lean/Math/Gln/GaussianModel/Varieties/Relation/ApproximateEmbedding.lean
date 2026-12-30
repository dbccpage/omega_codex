import Gln.GaussianModel.Varieties.Relation.Test

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct
open Fintype (card)
variable {S : Blocks} {F R α β κ ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]

namespace Omega
variable {X X' : Submodule R (α → R ⊗[Qbar] S.Ring)} {Z : Submodule R (β → R ⊗[Qbar] S.Ring)} {A Y : Submodule R (κ → R ⊗[Qbar] S.Ring)} {u : Matrix α β R} {g h : S.ι → ℤ}

instance : FinDim R (rows S R α g) := finDim_pi _

theorem rdim_rows_eq_card_mul : rdim R (rows S R α g) = card α * Module.finrank Qbar (S.sections g) := by simp [rows, Marked.rdim_submodule_pi_eq_sum, rdim_baseChange_eq_finrank]

theorem times_mem {v} (m : v ∈ rows S R α g) : times S u v ∈ rows S R β g := fun _ _ => (S.lineSpace R 1 g).form_mem _ (m · trivial)

theorem baseChange_mul {A B : Type} [Ring A] [Algebra Qbar A] [Ring B] [Algebra Qbar B] (f : A →ₗ[Qbar] B) (v : R ⊗[Qbar] A) (c : R) :
    f.baseChange R (v * c ⊗ₜ 1) = f.baseChange R v * c ⊗ₜ 1 := by induction v <;> simp_all [add_mul]

theorem mul_mem {A : Type} [Ring A] [Algebra Qbar A] {I : Submodule Qbar A} {v} (c : R) (m : v ∈ I.baseChange R) : v * c ⊗ₜ 1 ∈ I.baseChange R := by
  obtain ⟨v, rfl⟩ := m
  induction v with
  | tmul a f => simpa using Submodule.tmul_mem_baseChange_of_mem _ f.2
  | add _ _ a b => simpa [add_mul] using add_mem a b

variable (X Z u g) in
def error : ℝ := exc (rows S R α g ⊓ X) (Z.comap (times S u)) + rdim R ↥(rows S R α g ⊓ X ⊓ (times S u).ker)

theorem error_nonneg : 0 ≤ error X Z u g := add_nonneg excess_nonneg₅ realModuleDim_nonneg

theorem error_one [DecidableEq α] : error X X' 1 g = exc (rows S R α g ⊓ X) X' := by rw [error, times, mat_one, LinearMap.ker_id, inf_bot_eq]; simp

theorem error_eq_zero (h : ∀ v ∈ rows S R α g ⊓ X, times S u v ∈ Z ∧ (times S u v = 0 → v = 0)) : error X Z u g = 0 := by
  rw [error, excess_eq_zero_of_le₂ fun v m => (h v m).1, (Submodule.eq_bot_iff (rows S R α g ⊓ X ⊓ (times S u).ker)).2 fun v m => (h v m.1).2 m.2]; simp

theorem error_mul (Z) (u' : Matrix β κ R) : error X Y (u * u') g ≤ 2 * error X Z u g + error Z Y u' g := by
  let A := rows S R α g ⊓ X
  have a := excess_triangle₅ (A := A.map (times S u)) (D := Y.comap (times S u')) (rows S R β g ⊓ Z)
  have e : exc (A.map (times S u)) (rows S R β g ⊓ Z) ≤ exc A (Z.comap (times S u)) := by
    grw [excess_inf_le₃, excess_eq_zero_of_le₂ (B := rows S R β g) (by rintro _ ⟨_, m, rfl⟩; exact times_mem m.1), excess_map_eq_excess_comap, zero_add]
  let K := A ⊓ (times S u' ∘ₗ times S u).ker
  have one : rdim R ↥(K ⊓ (times S u).ker) ≤ _ := realModuleDim_mono (inf_le_inf_right _ inf_le_left)
  have two : exc (K.map (times S u)) (rows S R β g ⊓ Z) ≤ _ := excess_mono₄ (Submodule.map_mono inf_le_left) le_rfl
  have three : rdim R ↥(K.map (times S u) ⊓ (rows S R β g ⊓ Z)) ≤ rdim R ↥(rows S R β g ⊓ Z ⊓ (times S u').ker) := realModuleDim_mono fun _ ⟨⟨_, m, e⟩, k⟩ => ⟨k, e ▸ m.2⟩
  rw [excess_map_eq_excess_comap] at a; rw [exc] at two
  rw [error, error, error, show times S (u * u') = times S u' ∘ₗ times S u from mat_mul .., Submodule.comap_comp]
  have : _ = rdim R ↥(A ⊓ (times S u' ∘ₗ times S u).ker) := realModuleDim_inf_ker_add_map (times S u) K
  linarith [realModuleDim_nonneg (R := R) (M := ↥(A ⊓ (times S u).ker))]

section
variable {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (A : Submodule R V) (B : Submodule R V') [FinDim R A] (U : V →ₗ[R] V')

theorem excess_comap_add_rdim_ker : exc A (B.comap U) + rdim R ↥(A ⊓ U.ker) = rdim R A - rdim R ↥(A.map U ⊓ B) := by rw [← excess_map_eq_excess_comap, exc, ← realModuleDim_inf_ker_add_map U A]; ring

theorem le_sum_error (L : ι → V →ₗ[R] _) (g : ι → S.ι → ℤ) (mem : ∀ j, ∀ v ∈ A, L j v ∈ rows S R α (g j) ⊓ X) (inj : ∀ v ∈ A, (∀ j, L j v = 0) → v = 0)
    (zero : ∀ v, U v = 0 → ∀ j, times S u (L j v) = 0) (h : ∀ v ∈ A, (∀ j, times S u (L j v) ∈ Z) → U v ∈ B) :
    exc A (B.comap U) + rdim R ↥(A ⊓ U.ker) ≤ ∑ j, error X Z u (g j) := by
  simp only [error, Finset.sum_add_distrib]
  refine add_le_add (.trans (b := exc A (⨅ j ∈ Finset.univ, (Z.comap (times S u)).comap (L j))) (sub_le_sub_left (realModuleDim_mono (le_inf inf_le_left fun v m => h v m.1 (by simpa using m.2))) _)
    ((excess_iInf_le₂ ..).trans (Finset.sum_le_sum fun j _ => excess_map_eq_excess_comap.ge.trans (excess_mono₄ (Submodule.map_le_iff_le_comap.2 (mem j)) le_rfl)))) ?_
  rw [← Marked.rdim_submodule_pi_eq_sum, ← realDim_map_eq₂ (A := A ⊓ U.ker) (g := .pi L) fun v m z => inj v m.1 (congrFun z)]
  exact realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun v m j _ => ⟨mem j v m.1, zero v m.2 j⟩)

end

theorem gap_le (X Z : Sub S R) (u u') : X.gap Z u g ≤ 2 * error X.val Z.val u g + error Z.val X.val u' g := by
  have := realModuleDim_mono (A := (rows S R _ g ⊓ Z.val).map (times S u') ⊓ X.val) (B := rows S R _ g ⊓ X.val)
    (inf_le_inf_right _ (Submodule.map_le_iff_le_comap.2 fun _ m => times_mem m.1))
  rw [Sub.gap, error, error, excess_comap_add_rdim_ker, excess_comap_add_rdim_ker]; linarith

theorem times_block [DecidableEq ι] (v b) (j : ι) : times S (.blockDiagonal fun _ => u) v (b, j) = times S u (v <| ⟨·, j⟩) b := by
  simp [Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_tmul]

theorem mem_pow {X : Sub S R} {N v} : v ∈ (X.pow N).val ↔ ∀ j, (fun a => v (a, j)) ∈ X.val := Submodule.mem_iInf _

theorem error_pow (X Z : Sub S R) (u N) : error (X.pow N).val (Z.pow N).val (.blockDiagonal fun _ => u) g ≤ N * error X.val Z.val u g :=
  (le_sum_error (X := X.val) (Z := Z.val) (u := u) (rows S R _ g ⊓ (X.pow N).val) (Z.pow N).val (times S (.blockDiagonal fun _ => u))
    (fun j : Fin N => .funLeft R _ (·, j)) (fun _ => g) (fun j _ m => ⟨fun _ _ => m.1 _ trivial, mem_pow.1 m.2 j⟩)
    (fun _ _ z => funext fun p => congrFun (z p.2) p.1) (fun v z j => funext fun b => (times_block ..).symm.trans (congrFun z _))
    fun v _ h => mem_pow.2 fun j => by simp only [times_block]; exact h j).trans (by simp)

omit [Fintype α] in
theorem contract_apply (φ v) (a : α) : contract (R := R) g φ v a = ∑ p, (φ.smulRight (S.basis g p).1).baseChange R (v (a, p)) := by simp [contract]

omit [Fintype α] in
theorem expand_apply (v) (a : α) : expand (R := R) g a v = ∑ p, ((TensorProduct.mk Qbar S.Ring S.Ring).flip (S.basis g p)).baseChange R (v (a, p)) := by simp [expand]

omit [Fintype α] in
theorem mem_omega {I v} : v ∈ omega g I X ↔ (∀ φ, contract g φ v ∈ X) ∧ ∀ k, expand g k v ∈ (I.restrictScalars Qbar).baseChange R := by simp [omega]

def value (φ : S.Ring →ₗ[Qbar] Qbar) : R ⊗[Qbar] S.Ring →ₗ[R] R := (AlgebraTensorModule.rid Qbar R R).toLinearMap ∘ₗ φ.baseChange R

@[simp] theorem value_tmul (φ : S.Ring →ₗ[Qbar] Qbar) (r : R) (f) : value φ (r ⊗ₜ f) = φ f • r := rfl

omit [Fintype α] in
theorem contract_eq (φ v) (a : α) : contract g φ v a = combo R (S.basis g · |>.1) fun p => value φ (v (a, p)) := by
  rw [contract_apply, combo_apply]
  exact Finset.sum_congr rfl fun p _ => by induction v (a, p) <;> simp_all [add_tmul, smul_tmul']

theorem exists_coordinates (h) : ∃ ψ : S.Index h → S.Ring →ₗ[Qbar] Qbar, ∀ v ∈ (S.sections h).baseChange R, ∑ l, value (ψ l) v ⊗ₜ (S.basis h l).1 = v := by
  choose ψ e using fun l => ((S.basis h).coord l).exists_extend
  refine ⟨ψ, fun v m => ?_⟩
  obtain ⟨r, rfl⟩ := (range_combo (S.basis h)).ge m
  simp [combo_apply, show ∀ l (x : S.sections h), ψ l x = _ from fun l => LinearMap.congr_fun (e l), Finsupp.single_apply]

theorem eq_zero_of_value {v : R ⊗[Qbar] S.Ring} (m : v ∈ (S.sections h).baseChange R) (z : ∀ φ, value φ v = 0) : v = 0 := let ⟨_, e⟩ := exists_coordinates (R := R) h; by rw [← e v m]; simp [z]

theorem error_omega (I) : error (omega g I X) (omega g I Z) (.blockDiagonal fun _ => u) h ≤ Module.finrank Qbar (S.sections h) * error X Z u g := by
  obtain ⟨ψ, e⟩ := exists_coordinates (R := R) h
  have comm (φ v) : contract g φ (times S (.blockDiagonal fun _ => u) v) = times S u (contract g φ v) := funext fun b => by
    simp only [contract_apply, times_block]; simp only [times_apply, contract_apply, map_sum, baseChange_mul, Finset.sum_mul]; exact Finset.sum_comm
  refine (le_sum_error (X := X) (Z := Z) (u := u) (rows S R _ h ⊓ omega g I X) (omega g I Z) (times S (.blockDiagonal fun _ => u))
    (contract g <| ψ ·) (fun _ => g) (fun j v m => ⟨fun a _ => (range_combo _).le ⟨_, (contract_eq ..).symm⟩, (mem_omega.1 m.2).1 _⟩)
    (fun v m z => funext fun p => ?_) (fun v z j => by rw [← comm, z, map_zero]) fun v m k => mem_omega.2 ⟨fun φ => ?_, fun b => ?_⟩).trans (by simp)
  · have (l : _) : value (ψ l) (v p) = 0 := congrFun ((map_eq_zero_iff _ (combo_injective (S.basis g))).1 ((contract_eq ..).symm.trans (congrFun (z l) p.1))) p.2
    rw [← e _ (m.1 p trivial)]; simp [this]
  · rw [comm, show contract g φ v = ∑ l, φ (S.basis h l) • contract g (ψ l) v from funext fun a => ?_, map_sum]
    · exact sum_mem fun l _ => (LinearMap.map_smul_of_tower (times S u) (φ _) _).symm ▸ Z.smul_of_tower_mem _ (k l)
    simp only [Finset.sum_apply, Pi.smul_apply, contract_eq, ← LinearMap.map_smul_of_tower, ← map_sum]
    exact congrArg _ (funext fun p => by simpa using congr(value φ $(e _ (m.1 (a, p) trivial))).symm)
  · simp only [expand_apply, times_block]; simp only [times_apply, map_sum, baseChange_mul]
    rw [Finset.sum_comm]; exact sum_mem fun a _ => by rw [← Finset.sum_mul, ← expand_apply]; exact mul_mem _ ((mem_omega.1 m.2).2 a)

omit [Fintype κ] [Fintype β] in
theorem mem_cross {r} : r ∈ cross A Z ↔ (∀ b, r b ∈ A) ∧ ∀ k, (r · k) ∈ Z := by simp [cross]; intro; rfl

instance [FinDim R A] : FinDim R (cross A Z) := finDim_inf

theorem cross_le [FinDim R A] {g : κ → S.ι → ℤ} (deg : ∀ v ∈ A, ∀ k, v k ∈ (S.sections (g k)).baseChange R) (stable : ∀ a b, ∀ v ∈ A, (v · * u a b ⊗ₜ 1) ∈ A) :
    rdim R (cross A X) ≤ rdim R (cross A Z) + ∑ k, error X Z u (g k) := by
  let L (k : κ) := (LinearMap.proj (R := R) (φ := fun _ => R ⊗[Qbar] S.Ring) k).compLeft α
  let U : (α → κ → R ⊗[Qbar] S.Ring) →ₗ[R] β → κ → R ⊗[Qbar] S.Ring := .pi fun b => .pi fun k => .proj b ∘ₗ times S u ∘ₗ L k
  have := le_sum_error (X := X) (Z := Z) (u := u) (cross A X) (cross A Z) U L g (fun k v m => ⟨fun a _ => deg _ ((mem_cross.1 m).1 a) k, (mem_cross.1 m).2 k⟩)
    (fun v _ z => funext₂ fun a k => congrFun (z k) a) (fun v z k => funext fun b => congrFun (congrFun z b) k) fun v m h => mem_cross.2 ⟨fun b => by
      convert sum_mem (t := .univ) fun a _ => stable a b _ ((mem_cross.1 m).1 a); ext; simp [U, L], h⟩
  rw [excess_comap_add_rdim_ker] at this; linarith [realModuleDim_mono (inf_le_right : (cross A X).map U ⊓ cross A Z ≤ _)]

theorem rdim_cross_pow_eq_mul [FinDim R A] (X : Sub S R) (N) : rdim R (cross A (X.pow N).val) = N * rdim R (cross A X.val) := by
  let e : (X.ι × Fin N → κ → R ⊗[Qbar] S.Ring) ≃ₗ[R] Fin N → X.ι → κ → R ⊗[Qbar] S.Ring := (LinearEquiv.funCongrLeft R _ (.prodComm ..)).trans (.curry ..)
  rw [show cross A (X.pow N).val = (Submodule.pi .univ fun _ => cross A X.val).comap e.toLinearMap from Submodule.ext fun r => ?_, realModuleDim_congr (e.ofSubmodule' _), Marked.rdim_submodule_pi_eq_sum]
  · simp
  simp only [Submodule.mem_comap, Submodule.mem_pi, mem_cross]
  exact ⟨fun h j _ => ⟨fun _ => h.1 _, fun k => mem_pow.1 (h.2 k) j⟩, fun h => ⟨fun p => (h p.2 trivial).1 p.1, fun k => mem_pow.2 fun j => (h j trivial).2 k⟩⟩

theorem Small.mul {I : Type} {b₀ l} {ρ ρ' : I → ℝ} {f f' : I → (S.ι → ℝ) → ℝ} (h : Small b₀ l ρ f) (k : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) →
    ∃ (b : S.ι → ℝ) (C : ℝ), (∀ k, b₀ ≤ b k) ∧ 0 ≤ C ∧ ∀ i, 0 ≤ ρ' i ∧ f' i a ≤ C * ρ' i * f i b) (pos : ∀ i, 0 ≤ ρ i) : Small b₀ l (fun i => ρ i * ρ' i) f' := fun a m ε p => by
  obtain ⟨b, C, m, c, k⟩ := k a m
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p C
  exact (h b m δ d).mono fun i h => by have := (k i).1; have := pos i; grw [(k i).2, h, ← lt.le]; linarith

end Omega

namespace Germs
open Omega
variable (γ : Germs F R) (θ : R →ₐ[Qbar] R) (a₀ e : ℕ) (X Z : ℕ → Sub S R)

def Below : Prop := ∃ u : ∀ i, Matrix (X i).ι (Z i).ι R, Omega.Small a₀ γ.filter (fun i => S.volume (γ.n i) ^ e) fun i b => error (X i).val (Z i).val ((u i).map θ) (γ.round b i)

def Like : Prop := γ.Below θ a₀ e X Z ∧ γ.Below θ a₀ e Z X

variable {γ θ a₀ e X Z} {Y : ℕ → Sub S R}

theorem Below.trans : γ.Below θ a₀ e X Y → γ.Below θ a₀ e Y Z → γ.Below θ a₀ e X Z := fun ⟨u, a⟩ ⟨v, b⟩ =>
  ⟨fun i => u i * v i, ((a.add a).add b).le fun i _ _ => by rw [Matrix.map_mul, ← two_mul]; exact error_mul ..⟩

theorem Below.of_equiv (σ : ∀ i, (Z i).ι ≃ (X i).ι) (h : ∀ i, ∀ v ∈ (X i).val, v ∘ σ i ∈ (Z i).val) : γ.Below θ a₀ e X Z :=
  ⟨fun i => .of fun a b => if a = σ i b then 1 else 0, fun a _ ε p => .of_forall fun i => (error_eq_zero fun v m => by
    rw [show times S _ v = v ∘ σ i from funext fun _ => by simp [ite_tmul, ← Algebra.TensorProduct.one_def]]
    exact ⟨h i v m.2, fun z => (σ i).surjective.injective_comp_right z⟩).trans_le (by positivity)⟩

theorem Below.pow (N : ℕ) : γ.Below θ a₀ e X Z → ∀ l, γ.Below θ a₀ (e + l) (fun i => (X i).pow (N * S.volume (γ.n i) ^ l)) fun i => (Z i).pow (N * S.volume (γ.n i) ^ l) :=
  fun ⟨u, h⟩ l => ⟨fun i => .blockDiagonal fun _ => u i, by
    simp only [pow_add]
    exact h.mul (fun a m => ⟨a, N, m, by simp, fun i => ⟨by positivity, by rw [Matrix.blockDiagonal_map _ _ (map_zero θ)]; exact (error_pow ..).trans (by simp)⟩⟩) fun _ => by positivity⟩

theorem Below.Ω {a} (l : a₀ ≤ a) (δ) : γ.Below θ a₀ e X Z → γ.Below θ a₀ (e + 1) (fun i => (X i).Ω (γ.n i) a δ) fun i => (Z i).Ω (γ.n i) a δ :=
  fun ⟨u, h⟩ => ⟨fun i => .blockDiagonal fun _ => u i, h.mul (fun b _ => let ⟨C, k⟩ := (γ.eventually_finrank_le b).exists
    ⟨fun _ => (a : ℤ), C, by simp [l], by simp, fun i => ⟨by simp, by
      rw [Matrix.blockDiagonal_map _ _ (map_zero θ), γ.round_int]
      exact (error_omega _).trans (mul_le_mul_of_nonneg_right (mod_cast k i) Omega.error_nonneg)⟩⟩) fun _ => by positivity⟩

namespace Like

theorem trans (h : γ.Like θ a₀ e X Y) (k : γ.Like θ a₀ e Y Z) : γ.Like θ a₀ e X Z := ⟨h.1.trans k.1, k.2.trans h.2⟩

theorem of_equiv (σ : ∀ i, (Z i).ι ≃ (X i).ι) (h : ∀ i v, v ∈ (X i).val ↔ v ∘ σ i ∈ (Z i).val) : γ.Like θ a₀ e X Z :=
  ⟨.of_equiv σ fun i v => (h i v).1, .of_equiv (σ · |>.symm) fun i v m => (h ..).2 (by simpa [Function.comp_assoc])⟩

theorem alike : γ.Like θ a₀ e X Z → γ.Alike θ a₀ (fun i => S.volume (γ.n i) ^ e) X Z := fun ⟨⟨u, a⟩, v, b⟩ => ⟨u, fun g m => tendsto_order.2 ⟨fun _ l => .of_forall fun i =>
  l.trans_le (div_nonneg (by
    have x := (realModuleDim_mono (inf_le_left (b := (Z i).val))).trans (realDim_map_le₂ (A := rows S R _ (γ.round g i) ⊓ (X i).val) (g := times S ((u i).map θ)))
    have y := realModuleDim_mono (A := (rows S R _ (γ.round g i) ⊓ (X i).val).map (times S ((u i).map θ)) ⊓ (Z i).val) (B := rows S R _ (γ.round g i) ⊓ (Z i).val)
      (inf_le_inf_right _ (Submodule.map_le_iff_le_comap.2 fun _ m => times_mem m.1))
    rw [Sub.gap, two_mul]; exact sub_nonneg.2 (add_le_add x y)) (by positivity)),
  fun ε p => ((a.add a).add b g m _ (half_pos p)).mono fun i h => lt_of_le_of_lt
    ((div_le_iff₀ (pow_pos (γ.volume_pos S i) _)).2 ((gap_le _ _ _ ((v i).map θ)).trans (by rwa [two_mul]))) (half_lt_self p)⟩⟩

theorem cross (h : γ.Like θ a₀ e X Z) {b : ι → S.ι → ℝ} (high : ∀ j k, a₀ ≤ b j k) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in γ.filter, ∀ {κ : Type} [Fintype κ]
    (A : Submodule R (κ → R ⊗[Qbar] S.Ring)) [FinDim R A] (d : κ → ι), (∀ v ∈ A, ∀ k, v k ∈ (S.sections (γ.round (b (d k)) i)).baseChange R) →
      (∀ c, ∀ v ∈ A, (v · * θ c ⊗ₜ 1) ∈ A) → |rdim R (cross A (X i).val) - rdim R (cross A (Z i).val)| ≤ card κ * (ε * S.volume (γ.n i) ^ e) := by
  obtain ⟨⟨u, x⟩, v, y⟩ := h
  filter_upwards [eventually_all.2 fun j => x _ (high j) ε pos, eventually_all.2 fun j => y _ (high j) ε pos] with i x y κ _ A _ d deg st
  have p := cross_le (X := (X i).val) (Z := (Z i).val) (u := (u i).map θ) deg fun _ _ => st _
  have q := cross_le (X := (Z i).val) (Z := (X i).val) (u := (v i).map θ) deg fun _ _ => st _
  grw [Finset.sum_le_sum fun k _ => x (d k)] at p; grw [Finset.sum_le_sum fun k _ => y (d k)] at q
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at p q
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end Like
end Germs
end GaussianVarieties
