import Gln.GaussianModel.Ramanujan.Averaging.UnipotentFactors
import Gln.GaussianModel.Ramanujan.Averaging.CornerDescent
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section

namespace RamanujanBound.Average
open CategoryTheory Variety Filter Topology Lift

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω]
  [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {π : P.Covering Γ} {s : ℕ} {g : Fin s → P.G} {b : P.Point → P.Mod → ℝ} {δ W : ℝ}

variable (π 𝒞 b) in
def bounded : Set (P.Point → P.Mod → 𝒞 → ℝ) := {S | π.IsClass S ∧ ∀ x V c, |S x V c| ≤ b x V}

theorem isCompact_bounded : IsCompact (bounded 𝒞 π b) := by
  refine (isCompact_Icc (a := fun x V (_ : 𝒞) => -b x V) (b := fun x V _ => b x V)).of_isClosed_subset (isClosed_of_closure_subset fun S m => ?_)
    fun _ h => ⟨fun _ _ _ => (abs_le.1 (h.2 ..)).1, fun _ _ _ => (abs_le.1 (h.2 ..)).2⟩
  have eq {α : Type} [TopologicalSpace α] [T2Space α] (u v : (P.Point → P.Mod → 𝒞 → ℝ) → α) (e : ∀ S, π.IsClass S → u S = v S) (hu : Continuous u)
    (hv : Continuous v) : u S = v S := closure_minimal (fun S h => e S h.1) (isClosed_eq hu hv) m
  exact ⟨⟨fun {x V} z o n => eq (· x V) 0 (fun _ h => h.null z o n) (by fun_prop) continuous_const,
    fun {x U V W} f g z o i e s => eq (· x V) (fun S => S x U + S x W) (fun _ h => h.exact f g z o i e s) (by fun_prop) (by fun_prop),
    fun {x y V} c z l o => eq (· x V _) (· y V c) (fun _ h => h.spec c z l o) (by fun_prop) (by fun_prop),
    fun {x V c d} z o e => eq (· x V _) (fun S => S x V c + S x V d) (fun _ h => h.sup z o e) (by fun_prop) (by fun_prop)⟩,
    fun x V c => (isClosed_le (f := fun S : P.Point → P.Mod → 𝒞 → ℝ => |S x V c|) (by fun_prop) continuous_const).closure_subset_iff.2
      (fun _ h => h.2 x V c) m⟩

variable (g) in
def fibreClass : Module.End ℝ (P.Point → P.Mod → 𝒞 → ℝ) :=
  ∑ I : Finset (Fin s), (-1 : ℝ) ^ I.card • ⟨⟨fun S x V => S x (V.twist (∑ v ∈ I, g v)), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem exists_of_nearFibre {l} (h : π.NearFibre g b δ W l) (pos : 0 < δ) :
    ∃ S ∈ bounded 𝒞 π b, ∃ T ∈ bounded 𝒞 π b, δ • S + W • fibreClass g T = l := by
  replace h (ℓ : _ →ₗ[ℝ] ℝ) (a a') (H : ∀ S ∈ bounded 𝒞 π b, |ℓ S| ≤ a ∧ |ℓ (fibreClass g S)| ≤ a') :=
    h ℓ a a' fun S u v => by simpa [fibreClass] using H S ⟨u, v⟩
  have cont : Continuous (fibreClass (𝒞 := 𝒞) g) := by
    rw [fibreClass, LinearMap.coe_sum, Finset.sum_fn]; exact continuous_finsetSum _ fun _ _ => .const_smul (by dsimp; fun_prop) (_ : ℝ)
  have convex : Convex ℝ (bounded 𝒞 π b) := fun S u T v _ _ a a' e => ⟨(u.1.smul _).add (v.1.smul _), fun x V c =>
    abs_le.2 (convex_Icc _ _ (abs_le.1 (u.2 x V c)) (abs_le.1 (v.2 x V c)) a a' e)⟩
  have ne : (bounded 𝒞 π b).Nonempty := by
    by_contra! e
    have := h 0 (-1) 0 (by simp [e])
    simp at this; linarith
  by_contra! no
  obtain ⟨ℓ, u, lt, gt⟩ := geometric_hahn_banach_closed_point (x := l) ((convex.smul δ).add ((convex.linear_image (fibreClass g)).smul W))
    ((isCompact_bounded.smul δ).add ((isCompact_bounded.image cont).smul W)).isClosed <| by
      rintro ⟨_, ⟨S, a, rfl⟩, _, ⟨_, ⟨T, b, rfl⟩, rfl⟩, e⟩; exact no S a T b e
  have max (f : (P.Point → P.Mod → 𝒞 → ℝ) →ₗ[ℝ] ℝ) (c : Continuous f) : ∃ S ∈ bounded 𝒞 π b, ∀ T ∈ bounded 𝒞 π b, |f T| ≤ f S :=
    (isCompact_bounded.exists_isMaxOn ne c.continuousOn).imp fun _ => .imp_right fun m T t =>
      abs_le'.2 ⟨m t, by simpa using m (a := (-1 : ℝ) • T) ⟨t.1.smul _, by simpa using t.2⟩⟩
  obtain ⟨S, a, hS⟩ := max ℓ ℓ.2
  obtain ⟨T, a', hT⟩ := max (ℓ ∘ₗ fibreClass g) (ℓ.2.comp cont)
  exact (le_of_abs_le (h ℓ _ _ fun U m => ⟨hS U m, hT U m⟩)).not_gt (by simpa using (lt _ ⟨_, ⟨S, a, rfl⟩, _, ⟨_, ⟨T, a', rfl⟩, rfl⟩, rfl⟩).trans gt)

theorem eval_eq_zero {L : ℕ → P.Point → P.Mod → 𝒞 → ℝ} (h : ∀ δ > 0, ∃ W, ∀ n, π.NearFibre g b δ W (L n)) {ζ}
    (z : ∑ I : Finset (Fin s), (-1 : ℂ) ^ I.card • Test.twist (∑ v ∈ I, g v) ζ = 0) : π.eval L ζ = 0 := by
  obtain ⟨K, le⟩ := Covering.exists_eval_le b ζ
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) (f := (K * ·)) (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ (pos : 0 < δ) => ?_))
  obtain ⟨W, h⟩ := h δ pos
  choose S hS T hT e using fun n => exists_of_nearFibre (h n) pos
  have is {S : ℕ → _} (h : ∀ n, S n ∈ bounded 𝒞 π b) : π.IsClasses S := ⟨(h · |>.1), fun _ _ => ⟨_, fun n => (h n).2 _ _⟩⟩
  have key (t : Finset (Finset (Fin s))) : letI U := δ • S + ∑ I ∈ t, (W * (-1) ^ I.card) • fun n x (V : P.Mod) => T n x (V.twist (∑ v ∈ I, g v))
      π.IsClasses U ∧ π.eval U ζ = δ * π.eval S ζ + W * π.eval T (∑ I ∈ t, (-1 : ℂ) ^ I.card • Test.twist (∑ v ∈ I, g v) ζ) := by
    induction t using Finset.cons_induction with
    | empty => simp [(is hS).smul, (is hS).eval_smul]
    | cons I t _ ih =>
      rw [Finset.sum_cons, add_left_comm, (((is hT).twist _).smul _).eval_add ih.1, ((is hT).twist _).eval_smul]
      exact ⟨(((is hT).twist _).smul _).add ih.1, by simp [ih.2, ← (is hT).eval_twist, -Finset.cons_eq_insert]; ring⟩
  have := (key .univ).2
  rw [z, map_zero, mul_zero, add_zero, show δ • S + _ = L from funext fun n => by simp [← e, fibreClass, Finset.smul_sum, smul_smul]] at this
  rw [this, norm_mul, Complex.norm_of_nonneg pos.le, mul_comm]
  gcongr; simpa using le S (hS · |>.1) 1 zero_le_one fun n _ _ _ _ _ => by simpa using (hS n).2 ..

theorem sum_twist_eq_zero {B : P.Params} (e : Fin s ≃ B.τ) {ζ : π.Test (𝒞.rep Γ)} (z : B.theta ζ = 0) :
    ∑ I : Finset (Fin s), (-1 : ℂ) ^ I.card • Test.twist (∑ v ∈ I, B.deg (B.block (e v))) ζ = 0 := by
  let ψ := AddMonoidAlgebra.lift ℂ (Module.End ℂ (π.Test (𝒞.rep Γ))) P.G ⟨⟨fun g => Test.twist g.toAdd, Test.twist_zero⟩, Test.twist_add⟩
  have key (l : List P.Form) (ζ) (z : (l.map fun s => Test.chern s.deg).prod ζ = 0) : ψ (l.map fun s => 1 + .single s.deg (-1)).prod ζ = 0 := by
    induction l generalizing ζ with
    | nil => simpa using z
    | cons s l ih =>
      have c : Commute (Test.twist s.deg) (l.map fun s => (Test.chern s.deg : Module.End ℂ (π.Test (𝒞.rep Γ)))).prod :=
        .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => LinearMap.ext (Test.twist_chern _ _))
      rw [List.map_cons, List.prod_cons, mul_comm, map_mul]
      exact ih _ (by simpa [ψ, add_neg_eq_zero] using! (Test.chern_eq_zero_iff.1 z).symm.trans congr($c.eq ζ))
  have := key B.forms ζ z
  rw [Params.forms, List.map_map, Finset.prod_map_toList, ← e.prod_comp] at this
  simpa only [Function.comp_apply, Finset.prod_one_add, AddMonoidAlgebra.prod_single, map_sum, ψ, AddMonoidAlgebra.lift_single, LinearMap.sum_apply,
    Finset.prod_const, Finset.powerset_univ] using! this

variable [PerfectField k] [P.Integral] [sm : π.Smooth] [π.Small] {𝔽 : Fld p} (Λ : π.Lamination 𝒞 𝔽) (lef : P.WeakLefschetz₃ π.I) (F : P.Frames p π.I) {z : P.Point}
  (hz : z ∈ π.Z) {std : P.Mod → ℝ} (hs : IsStandard 𝒞 π std)
include Λ lef hz hs

theorem limit_eq : ∃ w l, Tends p π.Z (fun n => (F.dual n).G) (·.rootEuler p 0) w ∧ π.IsClasses (fun _ => l) ∧ ∀ φ : (𝒞 → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ π.Z,
    ∀ V : P.Mod, V.Over x → F.limit (fun x V A => std V * 𝒞.mass A + φ (meet p π z x V A)) x V = fun A => l x V A + φ (overlap A (cross π w z x V)) := by
  obtain ⟨O, -, H⟩ := Λ.exists_start lef sm.out
  obtain ⟨_, -, ⟨L⟩⟩ := H _ (𝔽.spaces_over k)
  obtain ⟨W, one⟩ := exists_unit (k := k) 𝔽
  obtain ⟨w, t⟩ := exists_tends (w := (·.rootEuler p 0)) (L.colouring W) F fun x m V o => by simp [GrMod.Colouring.cls_eq _ m o, L.euler, one]
  obtain ⟨_, _, _, _, c, e⟩ := hs.out
  obtain ⟨v, t'⟩ := exists_tends c F e
  have r := isRoots_dual F
  have := r.finite
  have h := isWeight_rootEuler Λ lef
  have h' := t'.isWeight r upper (.of_additive hs.additive upper fun _ _ _ _ => rfl)
  refine ⟨w, fun _ V A => v V * 𝒞.mass A, t, ⟨fun _ => h'.isClass_mass, fun {_ V} _ _ => ⟨|v V| * 𝒞.mass ⊤, fun _ A => by
      rw [abs_mul, abs_of_nonneg (𝒞.mass_nonneg A)]; gcongr; exact le_top⟩⟩, fun φ x m V o => funext fun A => Tendsto.limUnder_eq ?_⟩
  refine (((t' x m V o).mul_const _).add ((t.isWeight r upper h).tendsto_cross hz m (fun n => h.tensor upper (r.flat n)) t o (φ ∘ₗ overlap A))).congr fun n => ?_
  simp only [meet, h.cross_tensor hz m o (r.flat n), smul_eq_mul, LinearMap.comp_apply]; ring

theorem isClasses_limit {φ : ℕ → (𝒞 → ℝ) →ₗ[ℝ] ℝ} (small : ∀ n, IsSmall (φ n)) :
    π.IsClasses fun n => F.limit fun x V A => std V * 𝒞.mass A + φ n (meet p π z x V A) := by
  obtain ⟨w, l, t, is, e⟩ := limit_eq Λ lef F hz hs
  obtain ⟨h, b⟩ := is.add (isClasses_cross hz (t.isWeight (isRoots_dual F) upper (isWeight_rootEuler Λ lef)) small)
  refine ⟨fun n => ⟨fun m o z => ?_, fun f g m o i x s => ?_, fun c m le o => ?_, fun m o d => ?_⟩, fun m o => ?_⟩
  · rw [e _ _ m _ o]; exact (h n).null m o z
  · rw [e _ _ m _ o, e _ _ m _ (o.left ⟨f, g, i, x, s⟩), e _ _ m _ (o.right ⟨f, g, i, x, s⟩)]; exact (h n).exact f g m o i x s
  · rw [e _ _ m _ ⟨o.1, fun a i => o.2 a (le i)⟩, e _ _ (upper le m) _ o]; exact (h n).spec c m le o
  · rw [e _ _ m _ o]; exact (h n).sup m o d
  · simp only [e _ _ m _ o]; exact b m o

open Classical in
theorem remove {B : P.Params} (e : Fin s ≃ B.τ) (H : ∀ δ > 0, ∃ W, ∀ φ, IsSmall φ → π.NearFibre (fun i => B.deg (B.block (e i))) b δ W fun x V c =>
      if x ∈ π.Z ∧ V.Over x then F.limit (fun x V A => std V * 𝒞.mass A + φ (meet p π z x V A)) x V c else 0)
    {ζ} (zero : B.theta ζ = 0) (g) : 𝒞.mean (π.against (𝒞.rep Γ) z ζ * g) = 0 := by
  obtain ⟨w, l, t, is, eq⟩ := limit_eq Λ lef F hz hs
  have h := t.isWeight (isRoots_dual F) upper (isWeight_rootEuler Λ lef)
  rw [← dot_euler hz]
  refine negligible (fun A => remove_factor hz (isWeight_euler upper) isRoots_push (tends_rootEuler Λ lef) (𝒞.mean ∘ₗ .mulLeft ℂ (𝒞.toCoeff (indicators A)))
    (remove_factor hz (isWeight_rootEuler Λ lef) (isRoots_dual F) t _ fun ζ zero => ?_) ζ zero) g
  have key (φ : ℕ → (𝒞 → ℝ) →ₗ[ℝ] ℝ) (small : ∀ n, IsSmall (φ n)) : π.eval ((fun _ => l) + fun n x V A => φ n (overlap A (cross π w z x V))) ζ = 0 := by
    rw [← eval_eq_zero (fun δ pos => (H δ pos).imp fun _ h n => h _ (small n)) (sum_twist_eq_zero e zero)]
    exact LinearMap.congr_fun (Covering.eval_congr fun n x m V o => by simp only [m, o, and_self, ite_true, eq _ x m V o]; rfl) ζ
  have small (n) : IsSmall (.proj (A n)) := fun _ _ _ b => b _
  have a := key _ small
  have a₀ : π.eval ((fun _ => l) + 0) ζ = 0 := key 0 fun _ _ _ _ b => by simpa using (abs_nonneg _).trans (b ⊥)
  rw [add_zero] at a₀
  rw [is.eval_add (isClasses_cross hz h small), LinearMap.add_apply, a₀, zero_add] at a
  exact (eval_cross hz h A ζ).symm.trans a

end RamanujanBound.Average
