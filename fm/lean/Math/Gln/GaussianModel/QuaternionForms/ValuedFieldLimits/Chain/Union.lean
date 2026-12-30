import Gln.GaussianModel.QuaternionForms.ValuedField.Field
import Gln.GaussianModel.QuaternionForms.Rings.Subring

noncomputable section
namespace QuaternionForms.Limit.Chain
open GaussianFoundations.Laurent Set Function Filter Topology

variable {B K T : Type} [VField B] [VField K] [VField T]

theorem exists_through (ψ : K →ᵥ B) (φ : T →ᵥ B) (h : ∀ a, φ a ∈ range ψ) : ∃ χ : T →ᵥ K, ∀ a, ψ (χ a) = φ a := by
  choose f e using h
  have i : Injective ψ := ψ.toOpHom.injective
  exact ⟨⟨⟨⟨⟨⟨f, i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩, i (by simp [e]), fun _ _ => i (by simp [e])⟩, fun _ _ => i (by simp [e]),
    fun a => (ψ.rank_map (f a)).symm.trans (by simp [e])⟩, fun a => (ψ.v_map (f a)).symm.trans (by simp [e])⟩, e⟩

theorem exists_field (S : NSubring B) (h : ∀ x : ℕ → S, ∃ (T : Type) (_ : VField T) (j : T →ᵣ S), Isometry j ∧ (∀ a, v (j a : B) = v a) ∧
    (∀ a, (j a : B) ∈ consts B ↔ a ∈ consts T) ∧ ∃ y : ℕ → T, ∀ n, j (y n) = x n) :
    ∃ (K : Type) (_ : VField K) (ψ : K →ᵥ B), range ψ = S ∧ ∀ a, ψ a ∈ consts B ↔ a ∈ consts K := by
  have one (x : S) : ∃ (T : Type) (_ : VField T) (j : T →ᵣ S), Isometry j ∧ (∀ a, v (j a : B) = v a) ∧
      (∀ a, (j a : B) ∈ consts B ↔ a ∈ consts T) ∧ ∃ y, j y = x := let ⟨T, _, j, i, w, c, _, e⟩ := h fun _ => x; ⟨T, _, j, i, w, c, _, e 0⟩
  have closed : IsClosed (S : Set B) := IsSeqClosed.isClosed fun x a m t => by
    obtain ⟨T, _, j, i, -, -, y, e⟩ := h fun n => ⟨x n, m n⟩
    obtain ⟨b, rfl⟩ := (isometry_subtype_coe.comp i).isClosedEmbedding.isClosed_range.mem_of_tendsto t
      (.of_forall fun n => ⟨y n, congrArg Subtype.val (e n)⟩)
    exact (j b).2
  have swaps (g : 𝔖) (A : Set Site) (x : ℕ → S) (d : A.Countable) (f : ∀ s ∈ A, g s = s) :
      ∃ θ : S, θ.1 ∈ consts B ∧ IsUnit θ ∧ Lies Aᶜ θ ∧ ∀ n, θ * x n = g • x n * θ := by
    obtain ⟨T, _, j, -, -, c, y, e⟩ := h x
    obtain ⟨θ, m, u, l, k⟩ := CField.swaps_const g A y d f
    exact ⟨j θ, (c θ).2 m, u.map j, j.lies l, fun n => by simpa [e] using congrArg j (k n)⟩
  have fraction : ∃ c : S, c.1 ∈ consts B ∧ 0 < ‖c.1‖ ∧ ‖c.1‖ < 1 := by
    obtain ⟨T, _, j, -, -, c, -⟩ := one 0
    obtain ⟨a, m, r⟩ := CField.fraction_const (E := T)
    exact ⟨j a, (c a).2 m, by rwa [← (S.incl.comp j).rank_map] at r⟩
  let _ : CField S := {
    toRing := inferInstance, toMetricSpace := inferInstance, toMulSemiringAction := inferInstance
    norm a := ‖a.1‖
    dist_eq a b := OpField.dist_eq a.1 b
    norm_one := OpField.norm_one (R := B)
    rank_mul_le_left a b := rank_mul_le_left a.1 b
    rank_mul_le_right a b := rank_mul_le_right a.1 b
    rank_add a b c d := rank_add (R := B) (congrArg (·.1) a) (congrArg (·.1) b) (congrArg (·.1) c) (congrArg (·.1) d)
    regular a := by
      obtain ⟨T, _, j, -, -, -, a, rfl⟩ := one a
      obtain ⟨b, e⟩ := OpField.regular a
      exact ⟨j b, by simpa using congrArg j e⟩
    complete := closed.completeSpace_coe
    lies := Nominal.lies
    tensor h := (OpField.tensor (S.incl.apart (S.incl.apart h).symm).symm).imp Subtype.ext id
    exists_fraction := fraction.imp fun _ => And.right
    swaps g A x d f := (swaps g A x d f).imp fun _ => And.right
    const := (consts B).comap S.incl.toRingHom
    isClosed_const := CField.isClosed_const.preimage continuous_subtype_val
    smul_const g _ := CField.smul_const (E := B) g
    regular_const {a} m := by
      obtain ⟨T, _, j, -, -, c, a, rfl⟩ := one a
      obtain ⟨b, m, e⟩ := CField.regular_const ((c a).1 m)
      exact ⟨j b, (c b).2 m, by simpa using congrArg j e⟩
    fraction_const := fraction
    swaps_const := swaps }
  have val : IsValuation fun a : S => v a.1 := by
    refine ⟨v_zero, fun m n => v_const m (by simpa), fun a b => VField.isValuation.add a.1 b, fun a b => v_add_v_le a.1 b, fun a => ?_,
      fun a s => ?_, fun p => ?_⟩
    · obtain ⟨T, _, j, i, w, -, a, rfl⟩ := one a
      exact map_mem_closure i.continuous (VField.isValuation.dense a) fun b m => m.trans_eq (w b).symm
    · obtain ⟨T, _, j, i, w, c, a, rfl⟩ := one a
      obtain ⟨g, g', h₁, h₂, h₃, h₄, e, m, e₁, x, y, b, e₂, e₃, e₄, e₅, h₅, h₆, k⟩ := VField.isValuation.split a s
      rw [← w] at h₁ h₂ h₃ h₄ h₅ h₆
      apply_fun j at e₁ e₂ e₃ e₄ e₅
      simp only [map_mul, map_add, map_sub, map_one] at e₁ e₂ e₃ e₄ e₅
      exact ⟨g.map j.toMonoidHom, g'.map j.toMonoidHom, h₁, h₂, h₃, h₄, j e, (c e).2 m, e₁, j x, j y, j b, e₂, e₃, e₄, e₅, h₅, h₆,
        map_mem_closure i.continuous k fun b m => m.trans_eq (w b).symm⟩
    · obtain ⟨T, _, j, -, w, -⟩ := one 0
      obtain ⟨a, k⟩ := VField.isValuation.small (E := T) p
      exact ⟨a.map j.toMonoidHom, by simp only [← w] at k; exact k⟩
  let _ : VField S := ⟨_, val⟩
  exact ⟨S, _, ⟨⟨S.incl.toRingHom, fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, Subtype.range_coe, fun _ => .rfl⟩

theorem exists_union {I : Type} [Nonempty I] {T : I → Type} [∀ L, VField (T L)] (φ : ∀ L, T L →ᵥ B)
    (c : ∀ L a, φ L a ∈ consts B ↔ a ∈ consts (T L)) (d : ∀ L : ℕ → I, ∃ M, ∀ n a, φ (L n) a ∈ range (φ M)) :
    ∃ (K : Type) (_ : VField K) (ψ : K →ᵥ B), range ψ = {b | ∃ L a, φ L a = b} ∧ ∀ a, ψ a ∈ consts B ↔ a ∈ consts K := by
  have seq (x : ℕ → B) (h : ∀ n, ∃ L a, φ L a = x n) : ∃ M, ∀ n, ∃ a, φ M a = x n := by
    choose L a e using h
    exact (d L).imp fun _ h n => e n ▸ h n (a n)
  have two {x y : B} (h : ∃ L a, φ L a = x) (k : ∃ L a, φ L a = y) : (∃ L a, φ L a = x * y) ∧ ∃ L a, φ L a = x + y := by
    obtain ⟨M, e⟩ := seq (Nat.rec x fun _ _ => y) (Nat.rec h fun _ _ => k)
    obtain ⟨a, rfl : _ = x⟩ := e 0; obtain ⟨b, rfl : _ = y⟩ := e 1
    exact ⟨⟨M, _, map_mul ..⟩, M, _, map_add ..⟩
  obtain ⟨L⟩ := ‹Nonempty I›
  let S : NSubring B := ⟨⟨⟨⟨⟨{b | ∃ L a, φ L a = b}, fun h k => (two h k).1⟩, L, 1, map_one _⟩, fun h k => (two h k).2, L, 0, map_zero _⟩,
    fun ⟨L, a, e⟩ => ⟨L, -a, by simp [e]⟩⟩, fun g _ ⟨L, a, e⟩ => ⟨L, g • a, by simp [e]⟩⟩
  refine exists_field S fun x => ?_
  choose M y e using seq (x ·) fun n => (x n).2
  exact ⟨T M, _, (φ M).toNHom.codRestrict S fun a => ⟨M, a, rfl⟩, (φ M).toOpHom.isometry, (φ M).v_map, c M, y, fun n => Subtype.ext (e n)⟩

end QuaternionForms.Limit.Chain
