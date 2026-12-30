import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Limit
import Gln.GaussianModel.AllRanks.Variety.BoundedAmbientSpace

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set RamanujanBound Grand MulOpposite
open Grand.Variety (beyond mem_beyond Rk_image_le map_mem_span)
open Grand.Lift (Seen Fixed)
open Submodule (span subset_span span_le)

structure Semi (K L M : Type) [OpField K] [OpField L] [AddCommGroup M] [Module Kᵐᵒᵖ M] where
  ψ : K →+* L
  Φ : M →+ ℕ → L
  semi (a : K) (x) : Φ (op a • x) = op (ψ a) • Φ x

namespace Semi
variable {K L M : Type} [OpField K] [OpField L] [AddCommGroup M] [Module Kᵐᵒᵖ M] (f : Semi K L M) {X Y Z : Submodule Kᵐᵒᵖ M} {k l : ℕ}

def up (X : Submodule Kᵐᵒᵖ M) : Submodule Lᵐᵒᵖ (ℕ → L) := span _ (f.Φ '' X)

theorem mem_up {x} (m : x ∈ X) : f.Φ x ∈ f.up X := subset_span ⟨x, m, rfl⟩

theorem up_le {W} : f.up X ≤ W ↔ ∀ x ∈ X, f.Φ x ∈ W := span_le.trans forall_mem_image

theorem up_mono : Monotone f.up := fun _ _ l => Submodule.span_mono (image_mono l)

theorem up_span (s) : f.up (span _ s) = span _ (f.Φ '' s) := (f.up_le.2 fun _ => map_mem_span _ _ f.semi).antisymm (Submodule.span_mono (image_mono subset_span))

theorem up_sup : f.up (X ⊔ Y) = f.up X ⊔ f.up Y := by simpa [Submodule.span_union, image_union] using! f.up_span (X ∪ Y)

@[simp] theorem up_bot : f.up ⊥ = ⊥ := by simp [up]

theorem fg (h : X.FG) : (f.up X).FG := let ⟨s, e⟩ := h; e ▸ f.up_span s ▸ Submodule.fg_span (toFinite _)

theorem Rk_le (X Y) : Rk (f.up X) (f.up Y) ≤ Rk X Y := (Rk_image_le (Y := Y) _ _ f.semi X fun _ => f.mem_up).trans (by simp)

variable {a : Module.End Kᵐᵒᵖ M} {x : L}

theorem up_map (c : ∀ v, f.Φ (a v) = x • f.Φ v) (X) : f.up (.map a X) = (f.up X).map (each x) := by simp [up, Submodule.map_span, image_image, c]

def Sees (k : ℕ) (X : Submodule Kᵐᵒᵖ M) : Prop := Rk X ⊥ ≠ ⊤ ∧ Rk X ⊥ ≤ Rk (f.up X) (beyond _ k)

theorem sees_of_seen (fg : X.FG) (e : Rk (f.up X) ⊥ = Rk X ⊥) (s : Seen (f.up X) (.range k)) : f.Sees k X :=
  ⟨Rk_ne_top fg _, e.ge.trans ((Rk.anti_right fun ξ (m : ξ ∈ f.up X ⊓ beyond _ k) =>
    s ξ m.1 fun i n => mem_beyond.1 m.2 i (Finset.mem_range.1 n)).trans (Rk.self_inf (f.up X) (beyond L k)).le)⟩

namespace Sees
variable {f} (h : f.Sees k Y)
include h

theorem mono (l : X ≤ Y) : f.Sees k X := ⟨ne_top_of_le_ne_top h.1 (Rk.mono_left l),
  (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top h.1 (Rk.anti_right bot_le))).1 <|
    (Rk.add_of_le l bot_le).trans_le (h.2.trans ((Rk.triangle ..).trans (add_le_add (f.Rk_le Y X) le_rfl)))⟩

theorem rank : Rk (f.up Y) ⊥ = Rk Y ⊥ := (f.up_bot ▸ f.Rk_le Y ⊥).antisymm (h.2.trans (Rk.anti_right bot_le))

theorem seen : Seen (f.up Y) (.range k) := fun ξ m z => by
  have sat : Saturated (⊥ : Submodule Lᵐᵒᵖ (ℕ → L)) := LinearMap.iInf_ker_proj (R := Lᵐᵒᵖ) (φ := fun _ : ℕ => L) ▸ .iInf fun _ => .comap saturated_bot _
  refine sat (X := f.up Y ⊓ beyond _ k) ?_ ⟨m, mem_beyond.2 fun i n => z i (Finset.mem_range.2 n)⟩
  have l := h.2
  rw [← h.rank, ← inf_bot_eq (beyond _ k), Rk.inf_right] at l
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top (h.rank ▸ h.1) (Rk.anti_right bot_le))).1 (l.trans (add_zero _).ge))

theorem Rk_eq (a : X ≤ Y) (b : Z ≤ Y) : Rk (f.up X) (f.up Z) = Rk X Z := by
  refine (ENNReal.add_left_inj (h.mono b).1).1 ?_
  nth_rw 1 [← (h.mono b).rank, ← Rk.sup_self X, ← Rk.sup_self (f.up X), Rk.add_of_le le_sup_right bot_le, Rk.add_of_le le_sup_right bot_le, ← up_sup]
  exact (h.mono (sup_le a b)).rank

theorem comap (c : ∀ v, f.Φ (a v) = x • f.Φ v) (inj : Function.Injective a) (l : X.map a ≤ Y) : f.Sees k X := by
  have := h.mono l
  rw [Sees, ← Submodule.map_bot a, Rk.map_eq inj, f.up_map c] at this
  exact ⟨this.1, this.2.trans ((Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun ξ m => by simp_all [mem_beyond])).trans (Rk.map_le (each x) ..))⟩

theorem solves (c : ∀ v, f.Φ (a v) = x • f.Φ v) (s : f.Sees l (Y.map a)) (fg : Z.FG) {y : L} (le : ∀ v ∈ Y, a v = 0 → y • f.Φ v ∈ f.up Z) {ξ} (m : ξ ∈ f.up Y)
    (z : x • ξ = 0) : y • ξ ∈ f.up Z := by
  have sat : Saturated (⊥ : Submodule Lᵐᵒᵖ (ℕ → L)) := LinearMap.iInf_ker_proj (R := Lᵐᵒᵖ) (φ := fun _ : ℕ => L) ▸ .iInf fun _ => .comap saturated_bot _
  replace sat : Saturated (f.up Z) := by simpa using sat.sup_of_field (f.fg fg)
  have sub : f.up (Y ⊓ a.ker) ≤ f.up Y ⊓ (each x).ker := f.up_le.2 fun v m => ⟨f.mem_up m.1, (c v).symm.trans ((congrArg f.Φ m.2).trans f.Φ.map_zero)⟩
  have e := Rk.map_add_ker (each x) (f.up Y)
  rw [← f.up_map c, s.rank, h.rank, ← Rk.map_add_ker a Y, ENNReal.add_right_inj s.1, ← Rk.add_of_le sub bot_le, (h.mono inf_le_left).rank] at e
  exact sat.comap (each y) (X := f.up Y ⊓ (each x).ker) (le_zero_iff.1 ((Rk.anti_right (f.up_le.2 fun v (m : v ∈ Y ⊓ a.ker) => le v m.1 m.2)).trans
    ((ENNReal.add_left_inj (h.mono inf_le_left).1).1 (e.trans (zero_add _).symm)).le)) ⟨m, z⟩

end Sees

variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] [Module A M] [SMulCommClass A Kᵐᵒᵖ M]

theorem acyclic {v : B →+* A} {σ : A →+* L} (c : ∀ a w, f.Φ (a • w) = σ a • f.Φ w) (Q : Folds 𝔸 v) {V : ℕ → Submodule Kᵐᵒᵖ M} (fg : ∀ k, (V k).FG)
    (sees : ∀ k, ∃ l, f.Sees l (V k)) (st : ∀ S T k, ∀ w ∈ V k, Q.E S T • w ∈ V k) (step : ∀ k i, ∀ w ∈ V k, v (𝔸.x i) • w ∈ V (k + 1))
    (h : Acyclic 𝔸 v fun k => (V k : Set M)) : Acyclic 𝔸 (σ.comp v) fun k => (f.up (V k) : Set (ℕ → L)) := by
  have map a := f.up_map (a := DistribSMul.toLinearMap Kᵐᵒᵖ M a) (c a)
  refine ((Q.map σ).acyclic_iff (V := (f.up <| V ·)) fun S T k ξ m => f.up_mono (Submodule.map_le_iff_le_comap.2 (st S T k)) ((map _ _).ge ⟨ξ, m, rfl⟩)).2 fun k ξ m z => ?_
  simp only [Folds.map_d, Folds.map_e, smul_smul, ← map_mul] at z ⊢
  obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (sees k) (sees (k + 1))
  refine (map _ _).le (a.solves (a := DistribSMul.toLinearMap Kᵐᵒᵖ M (Q.d * Q.e (k + 1))) (c _) (b.mono ?_) ((fg _).map _) (fun w n e => c _ w ▸ f.mem_up ?_) m z)
  · rintro _ ⟨w, n, rfl⟩; exact mem_of_eq_of_mem (mul_smul ..) (Q.d_mem (st · · k) (step k) (Q.e_mem (st · · k) _ n))
  · simpa only [smul_smul] using! (Q.acyclic_iff st).1 h k w n ((smul_smul ..).trans e)

end Semi
end FormsAsCovers.Near.Lift
