import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Ideal

noncomputable section

namespace SteinbergRankThree.Lam.Extension

open Maass Half Filter Function
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef}

section

variable {P : Type} [Leaf P] {Y : Set P} {α β ρ : P → ℝ≥0} {I J : Ideal (Fn 𝕜 P)}

def ofIdeal (I : Ideal (Fn 𝕜 P)) : Submodule 𝕜.int (P → Cl) where
  carrier := Subtype.val '' (I : Set (Fn 𝕜 P))
  zero_mem' := ⟨0, zero_mem I, rfl⟩
  add_mem' := by rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨f + g, I.add_mem a b, rfl⟩
  smul_mem' := by rintro c _ ⟨f, a, rfl⟩; exact ⟨_, I.mul_mem_left ⟨_, mem_Fn.2 (isFn_int c)⟩ a, rfl⟩

theorem ofIdeal_mul : ofIdeal I * ofIdeal J ≤ ofIdeal (I * J) := Submodule.mul_le.2 <| by
  rintro _ ⟨f, a, rfl⟩ _ ⟨g, b, rfl⟩; exact ⟨_, Ideal.mul_mem_mul a b, rfl⟩

theorem Sec_le_ofIdeal : Sec 𝕜 Y ρ ≤ ofIdeal 1 := fun f m => ⟨⟨f, mem_Fn.2 m.1⟩, by simp, rfl⟩

theorem Sec_mul_le (e : α * β = ρ) : Sec 𝕜 Y α * Sec 𝕜 Y β ≤ Sec 𝕜 Y ρ := Submodule.mul_le.2 fun _ a _ b => e ▸ mul_mem_Sec a b

theorem split_pow {M} (a : M ≤ Sec 𝕜 Y β) (b : M ≤ Sec 𝕜 Y α ⊔ Sec 𝕜 Y β ⊓ ofIdeal I) (m n : ℕ) :
    M ^ (m + n) * Sec 𝕜 Y ρ ≤ Sec 𝕜 Y (ρ * α ^ m * β ^ n) ⊔ ofIdeal (I ^ n) := by
  have e (n : ℕ) (N) : M ^ (n + 1) * N = M * (M ^ n * N) := (congrArg (· * N) (pow_succ' M n)).trans (mul_assoc ..)
  have l (n : ℕ) : M ^ n * Sec 𝕜 Y ρ ≤ Sec 𝕜 Y (ρ * β ^ n) := by
    induction n with
    | zero => simp
    | succ n h => rw [e]; exact (mul_le_mul' a h).trans (Sec_mul_le (by ring))
  induction n generalizing m with
  | zero => rw [pow_zero I]; exact le_sup_of_le_right ((l _).trans Sec_le_ofIdeal)
  | succ n h => induction m with
    | zero => exact le_sup_of_le_left (by simpa using l _)
    | succ m k =>
      rw [← add_assoc, e]
      refine (mul_le_mul' b le_rfl).trans ((Submodule.sup_mul ..).trans_le (sup_le ?_ ?_))
      · rw [add_right_comm m 1 n]
        exact (mul_le_mul' le_rfl k).trans ((Submodule.mul_sup ..).trans_le (sup_le_sup (Sec_mul_le (by ring))
          ((mul_le_mul' Sec_le_ofIdeal le_rfl).trans (ofIdeal_mul.trans_eq (by rw [one_mul])))))
      · exact (mul_le_mul' le_rfl (h _)).trans ((Submodule.mul_sup ..).trans_le (sup_le_sup
          ((mul_le_mul' inf_le_left le_rfl).trans (Sec_mul_le (by ring)))
          ((mul_le_mul' inf_le_right le_rfl).trans (ofIdeal_mul.trans_eq (by rw [pow_succ'])))))

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {B B' : Finset ι} {t : ℝ} {ρ τ μ ρ' τ' : σ → (ι → Hs) → ℝ≥0}

theorem isGraph (n : a ≠ b) (𝕜) : IsGraph 𝕜 b fun z : ι → Hs => z a := ⟨by is_fn, fun _ _ => update_of_ne n ..⟩

theorem starIdeal_mono (l : B ⊆ B') (n) : starIdeal 𝕜 a B n ≤ starIdeal 𝕜 a B' n :=
  Submodule.span_mono fun _ ⟨h, b, m, k⟩ => ⟨h, b, l m, k⟩

namespace Extends

theorem refl : Extends 𝕜 a B t ρ ρ := fun _ => .of_forall fun _ _ _ => le_sup_of_le_left le_sup_left

theorem mono (h : Extends 𝕜 a B t ρ τ) (l : ∀ᶠ i in σ.𝒰, ∀ z, ρ' i z ≤ ρ i z) (m : ∀ᶠ i in σ.𝒰, ∀ z, τ i z ≤ τ' i z) :
    Extends 𝕜 a B t ρ' τ' := fun R => by
  filter_upwards [h R, l, m] with i h l m ε p
  exact (Sec_mono le_rfl fun z _ => l z).trans ((h ε p).trans (sup_le_sup_right (sup_le_sup_right (Sec_mono le_rfl fun z _ => m z) _) _))

theorem congr (h : Extends 𝕜 a B t ρ τ) (l : ∀ i z, ρ' i z = ρ i z) (m : ∀ i z, τ i z = τ' i z) : Extends 𝕜 a B t ρ' τ' :=
  h.mono (by simp [l]) (by simp [m])

theorem trans (h : Extends 𝕜 a B t ρ τ) (k : Extends 𝕜 a B' t τ' μ) (e : ∀ i z, τ i z = τ' i z) : Extends 𝕜 a (B ∪ B') t ρ μ := fun R => by
  filter_upwards [h R, k R] with i h k ε p
  grw [h ε p, funext (e i), k ε p, starIdeal_mono (B.subset_union_left (s₂ := B')), starIdeal_mono (B.subset_union_right (s₂ := B'))]
  exact sup_le (sup_le le_rfl (le_sup_of_le_left le_sup_right)) le_sup_right

end Extends

theorem extends_move {α ω : (ι → Hs) → ℝ≥0} (n : a ≠ b) (p : 0 < t) (r : ∀ R, NefSeq 𝕜 (region _ R) ρ) (h : Nef 𝕜 α) (e : ∀ z, α (update z b (z a)) = ω z)
    (m : σ → ℕ) : Extends 𝕜 a {b} t (fun i z => ρ i z * ω z ^ (m i + 2 * expo t i))
      fun i z => ρ i z * α z ^ m i * (ω z * (α z ⊔ ω z)) ^ expo t i := fun R => by
  classical
  obtain ⟨s, fn, gen⟩ := h R
  obtain ⟨𝓡, nef, r⟩ := (r R).out
  let π (z : ι → Hs) := update z b (z a)
  have fπ : IsFn 𝕜 π := isFn_update isFn_id (isFn_apply a)
  have into {z} (m : z ∈ region _ R) : π z ∈ region _ R := mem_region_pi.2 fun c => by
    simp only [π, update_apply]; split_ifs <;> exact mem_region_pi.1 m _
  have fn' : ∀ g ∈ s.image (· ∘ π), IsFn 𝕜 g := Finset.forall_mem_image.2 fun g m => (fn g m).comp fπ
  have gen' : Set.EqOn (maxNorm (s.image (· ∘ π))) ω (region _ R) := fun z m => (Finset.sup_image ..).trans ((gen (into m)).trans (e z))
  have sec {g} (m : g ∈ s) : g ∈ Sec 𝕜 (region _ R) α := ⟨fn g m, fun z r => (s.le_sup (f := (‖· z‖₊)) m).trans (gen r).le⟩
  have sec' {g} (m : g ∈ s) : g ∘ π ∈ Sec 𝕜 (region _ R) (α ⊔ ω) :=
    ⟨(fn g m).comp fπ, fun z r => le_sup_of_le_right (((sec m).2 _ (into r)).trans (e z).le)⟩
  filter_upwards [r, (tendsto_exponent_atTop p).eventually ((domain_region 𝕜 R).generate (τ := 1) nef fn' gen' ⟨1, by simp [upperBounds]⟩)]
    with i ⟨τ, c, r⟩ k ε p
  obtain ⟨C, l⟩ := exists_nef_le ((NefOn.one.mul (.of_closure nef c)).mul (.pow ⟨_, fn', gen'⟩ (expo t i + (m i + expo t i))))
  refine (Sec_mono le_rfl fun z m => le_of_eq (by simp only [r m, Pi.mul_apply, Pi.pow_apply, one_mul]; ring)).trans
    ((k τ c (m i + expo t i) (ε / (C + 1)) (by positivity)).trans (sup_le_sup ?_ (Sec_mono le_rfl fun z m => ?_)))
  · refine (split_pow (α := α) (β := α ⊔ ω) (I := (isGraph n 𝕜).ideal) (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) _ _).trans
      (sup_le_sup (Sec_mono le_rfl fun z m => le_of_eq (by simp only [r m, Pi.mul_apply, Pi.pow_apply, Pi.sup_apply, one_mul]; ring)) ?_)
    · exact Finset.forall_mem_image.2 fun _ => sec'
    · refine Finset.forall_mem_image.2 fun g m => ?_
      have d := sub_mem (sec' m) (Sec_mono (ρ' := α ⊔ ω) le_rfl (fun _ _ => le_sup_left) (sec m))
      exact Submodule.mem_sup.2 ⟨g, sec m, _, ⟨d, ⟨_, mem_Fn.2 d.1⟩, IsGraph.mem_ideal _ (by simp [π, n]), rfl⟩, add_sub_cancel ..⟩
    · rintro _ ⟨f, m, rfl⟩
      exact Submodule.subset_span ⟨mem_Fn.1 f.2, b, by simp, n, congrArg Subtype.val ((isGraph n 𝕜).tay_eq_zero.2 m)⟩
  · exact (mul_le_mul' le_rfl ((l z m).trans le_self_add)).trans (div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0)).le

end SteinbergRankThree.Lam.Extension
