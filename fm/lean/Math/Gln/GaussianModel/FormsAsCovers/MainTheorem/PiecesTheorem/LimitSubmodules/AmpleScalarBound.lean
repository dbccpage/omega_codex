import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.NearlyRegularInterior

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Ends
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Filter Finset
open Grand.Limit (Divisors)
open Products (GradedSubmodules)

variable {P K : Type} [Divisors P] [OpField K] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (g h : Deg H)

abbrev Along := ∀ a : ℕ, Submodule Kᵐᵒᵖ (M.obj (g + a • h))

variable {M g h}

def Along.IsKept (Z : Along M g h) (q : ℕ) : Prop := ∀ ⦃a b⦄, a ≤ q → b ≤ q → ∀ s ∈ Y.all.sec ↑(b • h - a • h), Z a ≤ (Z b).comap (M.act _ _ (Y.all.of (b • h - a • h) s)).hom

def Along.fault (Z N : Along M g h) (z : Fin k → Subring.center (Y.all.Alg H)) (a : ℕ) (t : ℕ := 1) : ℝ :=
  letI b (U : Finset (Fin k)) := g + (a + #U * t) • h; letI all (Z : Along M g h) := Submodule.pi .univ fun U : Finset (Fin k) => Z (a + #U * t)
  (Rk (all Z) (all N)).toReal - 2 * (Rk ((all Z).map (Model.block M b b fun U T => (Koszul.coef z U T).1)) (all N)).toReal

def Along.core (Z : Along M g h) (q : ℕ) : GradedSubmodules M := ⟨fun c => ⨅ (b ≤ q) (x), (Z b).comap (M.act c _ x).hom, fun a c y v m => by
  simp only [Submodule.mem_comap, Submodule.mem_iInf] at m ⊢
  intro b l x
  induction y using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
  | zero => simp
  | add _ _ p q => simpa using add_mem p q
  | @homogeneous e y =>
    by_cases eq : e + a = c
    exacts [by simpa [M.act_mul _ x y.2 eq] using m b l (x * y), by simp [M.act_of_ne y.2 eq]]⟩

theorem Along.IsKept.core {Z : Along M g h} {q a} (k : Z.IsKept q) (l : a ≤ q) : (Z.core q).1 (g + a • h) = Z a := by
  refine le_antisymm ((iInf₂_le a l).trans ((iInf_le _ 1).trans (by simp))) (le_iInf₂ fun b m => le_iInf fun y v mem => ?_)
  rw [Submodule.mem_comap]
  induction y using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
  | zero => simp
  | add _ _ p q => simpa using add_mem p q
  | @homogeneous e y =>
    by_cases eq : e + (g + a • h) = g + b • h; swap
    · simp [M.act_of_ne y.2 eq]
    obtain rfl : e = b • h - a • h := by linear_combination (norm := module) eq
    exact Y.all.of_value y.2 ▸ k l m _ (Y.all.value_mem y.2) mem

section
open Products.Rough

theorem homol_image {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Finite' K V] [Finite' K W] {D : V →ₗ[Kᵐᵒᵖ] V} {E : W →ₗ[Kᵐᵒᵖ] W} (f : V →ₗ[Kᵐᵒᵖ] W)
    (comm : ∀ v, f (D v) = E (f v)) (U) : homol E (.map f U) = ex U f.ker - 2 * ex (U.map D) f.ker := by
  rw [homol, ← Submodule.map_comp, ← show f ∘ₗ D = E ∘ₗ f from LinearMap.ext comm, Submodule.map_comp, dim_map_eq_sub_dim_inf_ker f, dim_map_eq_sub_dim_inf_ker f, ← ex_eq, ← ex_eq]

theorem defect_succ_bound [HasLengths M] (Z N : GradedSubmodules M) (z : Fin k → _) {b} (e : ∀ U : Finset (Fin k), g + #U • h = b U) : letI all (Z : GradedSubmodules M) := Submodule.pi .univ (Z.1 <| b ·)
    submoduleKoszulLength z h (GradedSubmodules.map (GradedSubmodules.proj N) Z) g = ex (all Z) (all N) - 2 * ex ((all Z).map (Model.block M b b fun U T => (Koszul.coef z U T).1)) (all N) := by
  obtain rfl := funext e
  rw [submoduleKoszulLength, chains_map, homol_image (onChains (k := k) (GradedSubmodules.proj N) h g) (onChains_diff (z := z) _), chains_zero, show (onChains (k := k) (GradedSubmodules.proj N) h g).ker = .pi .univ fun _ => N.1 _ from
    Submodule.ext fun v => funext_iff.trans (.trans (forall_congr' fun _ => (Submodule.Quotient.mk_eq_zero _).trans true_imp_iff.symm) Submodule.mem_pi.symm)]

theorem Along.fault_eq [HasLengths M] {Z N : Along M g h} {q a t} (x : Z.IsKept q) (y : N.IsKept q) (z : Fin k → _) (l : a + k * t ≤ q) :
    Z.fault N z a t = submoduleKoszulLength z (t • h) (GradedSubmodules.map (GradedSubmodules.proj (N.core q)) (Z.core q)) (g + a • h) := by
  have le (U : Finset (Fin k)) : a + #U * t ≤ q := by grw [Split.card_le' U, l]
  rw [defect_succ_bound _ _ z (b := fun U => g + (a + #U * t) • h) fun _ => by module]
  simp only [fun U => x.core (le U), fun U => y.core (le U)]; rfl

end

theorem exists_pass (d : ℕ) : ∃ A : ℕ, ∀ k, ∀ᶠ i in atTop, ∃ C : ℕ, ∀ {P K : Type} [Divisors P] [OpField K] {X : Model P d} {Y : X.Over} {H : (convex P).Convex}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [∀ a, IsLat K (M.obj a)] {g h q δ} {Z N : Along M g h} {z : Fin k → _}, Transport.IsAmple (Y.all.rich H) h →
    Z.IsKept q → N.IsKept q → (∀ j, (z j).1 ∈ Y.all.deg H h) → 0 ≤ δ → (∀ a, a + k ≤ q → Z.fault N z a ≤ δ) →
    ∀ (𝔸 : Axes (Y.all.deg H) d) [Transport.Same (Y.all.axes H) 𝔸], 𝔸.h = 2 ^ i • h → ∀ a, A * 2 ^ i ≤ a → a + A * 2 ^ i ≤ q → Z.fault N 𝔸.cen a (2 ^ i) ≤ C * δ := by
  obtain ⟨D, double⟩ := (Split.eventually_isFlat d (d + 2)).exists
  refine ⟨3 * D + d + 1, fun k => ?_⟩
  obtain ⟨C, first⟩ := (Split.eventually_isFlat d (k + 1)).exists
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (2 * C + k)] with i large
  refine ⟨D ^ i * C, fun {P K _ _ X Y H M _ g h q δ Z N z} am x y mem pos small 𝔸 _ deg a lo hi => ?_⟩
  have row (a : ℕ) {m : ℤ} (l : 0 ≤ a + m) : ∃ b : ℕ, (b : ℤ) = a + m ∧ g + b • h = g + a • h + m • h :=
    ⟨_, Int.toNat_of_nonneg l, by rw [← natCast_zsmul, Int.toNat_of_nonneg l]; module⟩
  have key i : ∀ a, 2 * C + k + 3 * D * 2 ^ i ≤ a → a + (2 * C + k + 3 * D * 2 ^ i) ≤ q →
      Split.IsFlat (GradedSubmodules.map (GradedSubmodules.proj (N.core q)) (Z.core q)) (2 ^ i • h) (g + a • h) (D ^ i * C * δ) := by
    induction i with
    | zero =>
      intro a lo hi; rw [pow_zero, one_smul, pow_zero, one_mul]
      refine first (ι := Unit) (e := fun _ => h) (fun _ => z) (by simp) (by simp) (fun _ => mem) am.cv
        (Products.Rough.convex_of (Products.Rough.convex_nsmul am.cv k) (by rw [Fintype.sum_unique]; module)) pos fun j p n l _ => ?_
      specialize l default; rw [abs_le] at p l
      obtain ⟨b, e, eq⟩ := row a (m := j + n default) (by omega)
      rw [Fintype.sum_unique, add_assoc, ← add_smul, ← eq]
      simpa only [Along.fault_eq x y z (show b + k * 1 ≤ q by omega), one_smul] using small b (by omega)
    | succ i ih =>
      intro a lo hi; rw [show (D : ℝ) ^ (i + 1) * C * δ = D * (D ^ i * C * δ) by ring]
      replace am : Transport.IsAmple (Y.all.rich H) (2 ^ i • h) := Nat.cast_smul_eq_nsmul ℝ _ h ▸ am.smul (by positivity)
      rw [pow_succ] at lo hi ⊢; generalize 2 ^ i = t at *
      refine double (ι := Unit) (e := fun _ => t • h) (fun _ => am.axes.cen) (by simp) (by simp) (fun _ => am.axes.mem) (Products.Rough.convex_add am.cv am.cv)
        (Products.Rough.convex_of (Products.Rough.convex_nsmul am.cv d) (by rw [Fintype.sum_unique]; module)) (by positivity) fun j p n l _ => ?_
      specialize l default; rw [abs_le] at p l; zify at lo hi
      have near : |(2 * j + n default) * t| ≤ 3 * D * t := by rw [abs_mul, Nat.abs_cast]; gcongr; exact abs_le.2 (by omega)
      rw [abs_le] at near
      obtain ⟨b, e, eq⟩ := row a (m := (2 * j + n default) * t) (by linarith)
      rw [Fintype.sum_unique, show g + a • h + j • (t * 2) • h + n default • t • h = g + b • h by rw [eq]; module]
      exact ih b (by zify; linarith) (by zify; linarith) am.axes rfl
  rw [Along.fault_eq x y _ (le_trans (by gcongr; omega) hi)]; push_cast
  exact key i a (by nlinarith) (by nlinarith) 𝔸 deg

end FormsAsCovers.Summit.Prime.Ends
