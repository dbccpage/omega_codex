import Gln.GaussianModel.RankTwo.Points.Grid.OrdinaryModules
import Gln.GaussianModel.RankTwo.Points.Grid.ExplicitRing
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Filter Topology TensorProduct Function Polynomial ValuedField Component
open Module (finrank End)

section
variable {R V T A : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T] [CommRing A] [Algebra R A] {Q k : ℕ}

theorem exists_surjective [Nontrivial R] [Module.Free R V] [Module.Finite R V] [Module.Free R T] [Module.Finite R T] (h : finrank R T ≤ finrank R V) :
    ∃ e : V →ₗ[R] T, Surjective e :=
  ⟨(Module.finBasis R T).equivFun.symm ∘ₗ .funLeft R R (Fin.castLE h) ∘ₗ (Module.finBasis R V).equivFun.toLinearMap, (Module.finBasis R T).equivFun.symm.surjective.comp <|
    (LinearMap.funLeft_surjective_of_injective R R _ (Fin.castLE_injective h)).comp (Module.finBasis R V).equivFun.surjective⟩

variable (R Q) in
def evalAt (x : A) : (Fin Q → R) →ₗ[R] A := Fintype.linearCombination R fun k => x ^ k.1

variable (R Q k) in
def cutAt : End R (Fin Q → R) := .pi fun m => if m.1 < k then .proj m else 0

@[simp] theorem cutAt_apply (f m) : cutAt R Q k f m = if m.1 < k then f m else 0 := by simp only [cutAt, LinearMap.pi_apply]; split <;> rfl

@[simp] theorem evalAt_single (x : A) (m) : evalAt R Q x (Pi.single m 1) = x ^ m.1 := by simp [evalAt]

theorem map_evalAt {A' : Type} [CommRing A'] [Algebra R A'] (φ : A →ₐ[R] A') (x f) : φ (evalAt R Q x f) = evalAt R Q (φ x) f := by
  simp [evalAt, Fintype.linearCombination_apply]

theorem range_evalAt_cutAt (x : A) (h : k ≤ Q) : (evalAt R Q x ∘ₗ cutAt R Q k).range = below R x k := by
  refine le_antisymm ?_ (below_le fun m l => ⟨Pi.single ⟨m, l.trans_le h⟩ 1, .trans (congrArg (evalAt R Q x) ?_) (evalAt_single x ⟨m, l.trans_le h⟩)⟩)
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.comp_apply, evalAt, Fintype.linearCombination_apply]; refine Submodule.sum_mem _ fun m _ => ?_
    rw [cutAt_apply]; split
    exacts [Submodule.smul_mem _ _ (pow_mem_below ‹_›), by simp]
  · ext i; simp only [cutAt_apply, Pi.single_apply]; grind

theorem range_evalAt (x : A) : (evalAt R Q x).range = below R x Q := by rw [← range_evalAt_cutAt x le_rfl, show cutAt R Q Q = .id by ext; simp]; rfl

variable {p : RayPrime} {c : LocalRingAtPrime p} {d : ℕ} [Algebra (LocalRingAtPrime p) A]

variable (p c d) in
def Jet : Type := AdjoinRoot ((X - C c) ^ d)
deriving CommRing, Algebra (LocalRingAtPrime p)

namespace Jet

variable (p c d) in
def var : Jet p c d := AdjoinRoot.root _

instance : Module.Free (LocalRingAtPrime p) (Jet p c d) := ((monic_X_sub_C c).pow d).free_adjoinRoot
instance : Module.Finite (LocalRingAtPrime p) (Jet p c d) := ((monic_X_sub_C c).pow d).finite_adjoinRoot

@[simp] theorem finrank_eq : finrank (LocalRingAtPrime p) (Jet p c d) = d := (AdjoinRoot.powerBasis' ((monic_X_sub_C c).pow d)).finrank.trans (by simp)

theorem var_pow : (var p c d - algebraMap _ _ c) ^ d = 0 := by
  have : aeval (var p c d) ((X - C c) ^ d) = 0 := AdjoinRoot.eval₂_root _
  simpa

theorem map_var_pow (φ : Jet p c d →ₐ[LocalRingAtPrime p] A) : (φ (var ..) - algebraMap _ _ c) ^ d = 0 := by simpa using congrArg φ var_pow

def lift {x : A} (h : (x - algebraMap _ _ c) ^ d = 0) : Jet p c d →ₐ[LocalRingAtPrime p] A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ..) x (by simpa [eval₂_pow])

@[simp] theorem lift_var {x : A} (h : (x - algebraMap _ _ c) ^ d = 0) : lift h (var ..) = x := AdjoinRoot.liftAlgHom_root ..

theorem mem_below (f : Jet p c d) : f ∈ below (LocalRingAtPrime p) (var ..) d := mem_below_of_pow var_pow (AdjoinRoot.adjoinRoot_eq_top.ge trivial)

theorem tensor_mem {c' d'} {U : Submodule (LocalRingAtPrime p) A} (φ : Jet p c d ⊗[LocalRingAtPrime p] Jet p c' d' →ₐ[LocalRingAtPrime p] A)
    (h : ∀ i < d, ∀ j < d', φ (var .. ⊗ₜ 1) ^ i * φ (1 ⊗ₜ var ..) ^ j ∈ U) (f) : φ f ∈ U := by
  induction f with
  | tmul f g =>
    refine below_le (U := U.comap (φ.toLinearMap ∘ₗ (TensorProduct.mk ..).flip g)) (fun i l => ?_) f.mem_below
    refine below_le (U := U.comap (φ.toLinearMap ∘ₗ TensorProduct.mk _ _ _ _)) (fun j k => ?_) g.mem_below
    simpa [← map_pow, ← map_mul] using h i l j k
  | _ => simp_all [add_mem]

end Jet

variable (Q c d) in
abbrev jet := evalAt (LocalRingAtPrime p) Q (Jet.var p c d)

theorem jet_surjective (h : d ≤ Q) : Surjective (jet Q c d) := fun f => (range_evalAt _).ge (below_mono h f.mem_below)

end

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' S'' : Set Site}

namespace Rep
section
variable {V V' T T' : B.J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)] [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)]
  [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V j)] [∀ j, AddCommGroup (V' j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V' j)] [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V' j)]
  [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V' j)] [∀ j, AddCommGroup (T j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (T j)] [∀ j, AddCommGroup (T' j)]
  [∀ j, Module (LocalRingAtPrime (B.p j)) (T' j)] (ψ : Rep K B V S)

theorem space_range (a : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)) : ψ.space (fun j => (a j).range) = (ψ.hom a).range := by
  rw [space, mod_range]; simp [opImage, Laurent.Op.range, Lin.Sub.relImage]

theorem mod_eq_lat {a : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)} (h : a * a = a) : ψ.mod (fun j => (a j).range) = lat (ψ.space fun j => (a j).range) := by
  refine (le_lat_span ψ.mod_le_ball).antisymm fun y ⟨(m : y ∈ sub (ψ.space _)), l⟩ => ?_
  unfold space at m; rw [mod_range, ← opImage_sub_span] at m; obtain ⟨x, -, rfl⟩ := mem_opImage.1 m
  rw [mod_range]; exact mem_opImage.2 ⟨_, l, by rw [← Module.End.mul_apply, ← map_mul, ← map_mul, h]⟩

theorem exc_top_space_eq [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (T j)] {Z : ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)} {μ}
    (h : ∀ᶠ j in B.𝒱, ∃ e : V j →ₗ[LocalRingAtPrime (B.p j)] T j, Surjective e ∧ e.ker = Z j)
    (t : Tendsto (fun j => (finrank (LocalRingAtPrime (B.p j)) (T j) / finrank (LocalRingAtPrime (B.p j)) (V j) : ℝ)) B.𝒱 (𝓝 μ)) : exc ⊤ (ψ.space Z) = μ := by
  have this (j) : ∃ a : End (LocalRingAtPrime (B.p j)) (V j), a * a = a ∧ ((∃ e : V j →ₗ[LocalRingAtPrime (B.p j)] T j, Surjective e ∧ e.ker = Z j) →
      (1 - a).range = Z j ∧ finrank (LocalRingAtPrime (B.p j)) a.range = finrank (LocalRingAtPrime (B.p j)) (T j)) := by
    by_cases h : ∃ e : V j →ₗ[LocalRingAtPrime (B.p j)] T j, Surjective e ∧ e.ker = Z j
    swap; exact ⟨0, by simp, (h · |>.elim)⟩
    obtain ⟨e, o, k⟩ := h
    obtain ⟨s, i : LeftInverse e s⟩ := exists_factor (a := .id) (b := e) fun w _ => o w
    have idem : IsIdempotentElem (s ∘ₗ e) := LinearMap.ext fun _ => congrArg s (i _)
    refine ⟨_, idem, fun _ => ⟨?_, ?_⟩⟩
    · rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub idem, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 i.injective), k]
    · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 o), LinearMap.finrank_range_of_inj i.injective]
  choose a i k using this
  have k := h.mono k
  rw [le_antisymm (ψ.space_mono (k.mono fun _ h => h.1.ge)) (ψ.space_mono (k.mono fun _ h => h.1.le)), ψ.space_range, show (fun j => 1 - a j) = 1 - a from rfl,
    map_sub, map_one, Laurent.Op.range_one_sub (by rw [← map_mul]; congr 1; exact funext i)]
  simpa [exc] using tendsto_nhds_unique_of_eventuallyEq (ψ.rank (a := a) (funext i)) t (k.mono fun _ h => by simp only [h.2])

variable {ψ} {ψ' : Rep K B V' S'} {χ : Rep K B (fun j => V j ⊗[LocalRingAtPrime (B.p j)] V' j) S''} (h : χ.IsProd ψ ψ')
include h

theorem IsProd.mod_range (d : Disjoint S S') (a : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)) (b : ∀ j, End (LocalRingAtPrime (B.p j)) (V' j)) :
    χ.mod (fun j => (TensorProduct.map (a j) (b j)).range) = ψ.mod (fun j => (a j).range) * ψ'.mod fun j => (b j).range := by
  rw [χ.mod_range, h, opImage_mul, ← ψ'.mod_range, ψ.mod_range_mul _ (Lies.compl (ψ'.lies_mod _) d)]

theorem IsProd.space_ker {e : ∀ j, V j →ₗ[LocalRingAtPrime (B.p j)] T j} {e' : ∀ j, V' j →ₗ[LocalRingAtPrime (B.p j)] T' j} (o : ∀ j, Surjective (e j)) (o' : ∀ j, Surjective (e' j)) :
    χ.space (fun j => (TensorProduct.map (e j) (e' j)).ker) = ψ.space (fun j => (e j).ker) ⊔ ψ'.space fun j => (e' j).ker := by
  have this (j) := TensorProduct.map_ker (LinearMap.exact_iff.2 (range_onto (e j).ker).symm) (o j) (LinearMap.exact_iff.2 (range_onto (e' j).ker).symm) (o' j)
  simp only [this]; rw [space_sup, space_range, space_range]
  have a := h (fun j => onto _ (e j).ker) 1; have b := h 1 fun j => onto _ (e' j).ker
  simp only [Pi.one_apply, Module.End.one_eq_id, map_one, mul_one, one_mul] at a b
  simp only [LinearMap.lTensor_def, LinearMap.rTensor_def]; rw [a, b, ← space_range, ← space_range]; simp only [range_onto, sup_comm]

end

variable {Q : B.J → ℕ} (ψ : Rep K B (fun j => Fin (Q j) → LocalRingAtPrime (B.p j)) S)

def zeros (c : ∀ j, LocalRingAtPrime (B.p j)) (n : ℕ) : K.Sub Unit := ψ.space fun j => (jet (Q j) (c j) (Q j / n)).ker

def polys (v : ℝ) : K.Sub Unit := ψ.space fun j => (cutAt _ (Q j) ⌊v * Q j⌋₊).range

theorem on_zeros (c n) : On S (ψ.zeros c n) := ψ.on_space _
theorem on_polys (v) : On S (ψ.polys v) := ψ.on_space _

theorem lat_polys (v : ℝ) : lat (ψ.polys v) = ψ.mod fun j => (cutAt _ (Q j) ⌊v * Q j⌋₊).range :=
  (ψ.mod_eq_lat (funext fun _ => LinearMap.ext fun _ => funext fun _ => by simp +contextual)).symm

end Rep

variable (B) in
structure Var (M : ℕ) where
  (ℓ Q : B.J → ℕ)
  pos : 0 < M
  level (j) : ∃ k : ℕ, ℓ j = (B.p j : ℕ) ^ k
  ratio : Tendsto (fun j => (Q j / ℓ j / B.N j : ℝ)) B.𝒱 (𝓝 M)

namespace Var
variable {M : ℕ} (a : Var B M) {v : ℝ}

abbrev Block (j : B.J) : Type := Fin (a.Q j) → LocalRingAtPrime (B.p j)

theorem level_pos (j) : 0 < a.ℓ j := let ⟨_, e⟩ := a.level j; e ▸ pow_pos (B.p j).2.pos _

theorem tendsto : Tendsto (fun j => (a.Q j : ℝ)) B.𝒱 atTop :=
  tendsto_atTop_mono' _ ((B.tendsto_N.eventually_gt_atTop 0).mono fun j h => by
    simpa [h.ne'] using div_le_self (a.Q j).cast_nonneg (Nat.one_le_cast (α := ℝ) |>.2 (a.level_pos j))) <|
  a.ratio.pos_mul_atTop (mod_cast a.pos) (tendsto_natCast_atTop_atTop.comp B.tendsto_N)

theorem tendsto_floor (h : 0 ≤ v) : Tendsto (fun j => (⌊v * a.Q j⌋₊ / a.Q j : ℝ)) B.𝒱 (𝓝 v) := (tendsto_nat_floor_mul_div_atTop h).comp a.tendsto

theorem ratio_floor (h : 0 ≤ v) : Tendsto (fun j => (⌊v * a.Q j⌋₊ / a.ℓ j / B.N j : ℝ)) B.𝒱 (𝓝 (v * M)) :=
  ((a.tendsto_floor h).mul a.ratio).congr' ((a.tendsto.eventually_gt_atTop 0).mono fun _ _ => by field_simp)

theorem tendsto_order (n : ℕ) : Tendsto (fun j => ((a.Q j / n : ℕ) / a.Q j : ℝ)) B.𝒱 (𝓝 (n : ℝ)⁻¹) := by
  simpa only [inv_mul_eq_div, Nat.floor_div_eq_div] using a.tendsto_floor (v := (n : ℝ)⁻¹) (by positivity)

theorem ratio_order (n : ℕ) : Tendsto (fun j => ((a.Q j / n : ℕ) / a.ℓ j / B.N j : ℝ)) B.𝒱 (𝓝 (M / n)) := by
  simpa only [inv_mul_eq_div, Nat.floor_div_eq_div] using a.ratio_floor (v := (n : ℝ)⁻¹) (by positivity)

theorem exc_top_zeros (ψ : Rep K B a.Block S) (c n) : exc ⊤ (ψ.zeros c n) = (n : ℝ)⁻¹ :=
  ψ.exc_top_space_eq (.of_forall fun _ => ⟨_, jet_surjective (Nat.div_le_self ..), rfl⟩) (by simpa using a.tendsto_order n)

end Var
end RankTwoForms.Points.Grid
