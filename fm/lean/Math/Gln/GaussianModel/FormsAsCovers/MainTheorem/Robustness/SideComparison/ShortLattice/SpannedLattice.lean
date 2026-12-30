import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.OddVectorSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.TameSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductFreeLattice

noncomputable section
namespace FormsAsCovers.Summit.Far.Halves.Loom
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal Diagonal.Seeds Model Robustness.Values
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span span_le mem_iSup_of_mem)
open Robustness.Join (Lattice)
variable {P R N A β : Type} [Divisors P] {d : ℕ} {X X₁ : Model P d} {S : Loom X} [Ring R] [AddCommGroup N] [AddCommGroup A]

local notation "𝚽" => UltraPower X.F tripleUltrafilter
local notation "𝕂" => UltraPower X.k tripleUltrafilter

section
variable [Module R N] [Module R A] {y : UltraPower X.F tripleUltrafilter → Module.End R N} {mul : S.U →+ N →ₗ[R] A} {act : X.self.Fn → Module.End R A} (G : Gauge R)

variable (mul) in
def IsSpanned (V : Set N) (F : Submodule R A) : Prop := G F (span R {v ∈ F | ∃ (s : _) (u : S.gens), ∃ ξ ∈ V, v = mul (S.x (od (od s)) • u.1) ξ}) = 0

theorem IsSpanned.pi {Ω : Type} [Finite Ω] {m : S.U →+ (Ω → N) →ₗ[R] Ω → A} (e : ∀ u ξ i, m u ξ i = mul u (ξ i)) {V F} (h : IsSpanned mul G V F) (zero : 0 ∈ V) :
    IsSpanned m G {ξ | ∀ i, ξ i ∈ V} (.pi univ fun _ => F) := by
  classical
  refine bot_unique ((G.mono_left Submodule.iSup_map_single.ge).trans_eq (G.iSup_eq_zero.2 fun i =>
    bot_unique ((G.anti_right ((Submodule.map_span_le ..).2 ?_)).trans ((G.map_le ..).trans h.le))))
  rintro _ ⟨k, s, u, ξ, o, rfl⟩
  refine subset_span ⟨Submodule.le_comap_single_pi (fun _ => F) k, s, u, Pi.single i ξ, fun j => ?_, funext fun j => ?_⟩ <;> by_cases l : j = i <;> simp [l, e, o, zero]

theorem IsProduct.isSpanned (h : S.IsProduct y mul act) {T : Set Site} (room : ∀ t, odd t ∉ T) {W : β → Submodule R N} {V}
    (full : ∀ b c, Lies Tᶜ c → ∀ ξ ∈ W b, y (emb 𝕂 𝚽 (ev (ev c))) ξ ∈ W b) (spans : ∀ b, G (W b) (span R {ξ ∈ W b | ξ ∈ (V : Set N)}) = 0) {D : β → P → ℝ}
    (fin : G (⨆ b, S.off mul T (W b) (D b)) ⊥ ≠ ⊤) : IsSpanned mul G V (⨆ b, S.off mul T (W b) (D b)) := by
  have mem {b s u ξ} (m : s ∈ X.self.secs (D b)) (i : u ∈ S.gens) (j : ξ ∈ W b) : mul (S.x (od (od s)) • u) ξ ∈ ⨆ b, S.off mul T (W b) (D b) :=
    mem_iSup_of_mem b (subset_span ⟨od (od s), Over.move_mem_sections_of_mem _ (Over.move_mem_sections_of_mem _ m), (lies_range_odd_oddEmbedding _).mono (range_subset_iff.2 room), u, i, ξ, j, rfl⟩)
  set L := ⨆ b, ⨆ a ∈ X.self.secs (D b), ⨆ u ∈ S.gens, (W b).map (mul (S.x (od (od a)) • u))
  have le : L ≤ ⨆ b, S.off mul T (W b) (D b) := iSup_le fun _ => iSup₂_le fun _ m => iSup₂_le fun _ i => Submodule.map_le_iff_le_comap.2 fun _ => mem m i
  suffices long : G (⨆ b, S.off mul T (W b) (D b)) ⊥ ≤ 0 + G L ⊥ by
    rw [← G.add_of_le le bot_le, ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top fin (G.mono_left le))] at long
    refine bot_unique ((G.triangle _ L _).trans ((add_le_add long (le_of_eq ?_)).trans_eq (add_zero _)))
    simp only [L, G.iSup_eq_zero]
    refine fun b s m u i => bot_unique ((G.anti_right ((Submodule.map_span_le ..).2 fun ξ j => ?_)).trans ((G.map_le ..).trans (spans b).le))
    exact subset_span ⟨mem m i j.1, s, ⟨u, i⟩, ξ, j.2, rfl⟩
  obtain ⟨J, eq⟩ := Robustness.Bridge.HasRoom.exists_range ⟨odd, room⟩
  choose k back using fun t => eq.ge (room (odd t))
  let K : Site ↪ Site := ⟨k, fun a b e => by simpa [back] using congrArg J e⟩
  have twice (s : X.self.Fn) : moveHom J (move K s) = od (od s) := (move_move' ..).trans ((congrArg (move · s) (DFunLike.ext _ (odd.trans odd) back)).trans (move_move' ..).symm)
  rw [zero_add]
  refine (G.mono_left (iSup_le fun b => span_le.2 ?_)).trans (gauge_biSup_le G (X := fun p : β × X.self.Fn => ⨆ u ∈ S.gens, (W p.1).map (mul (S.x (moveHom J p.2) • u)))
    (L := {p | p.2 ∈ X.self.secs (D p.1)}) fun L sub f => ?_)
  · rintro _ ⟨s, m, off, u, i, ξ, j, rfl⟩
    obtain ⟨s, rfl⟩ := True.exists_eq_move (eq ▸ off)
    obtain ⟨g, e⟩ := exists_move_eq J s
    exact mem_iSup_of_mem (b, s) (mem_iSup_of_mem (by simpa [e] using Over.smul_mem_sections_of_mem g⁻¹ m) (mem_iSup_of_mem u (mem_iSup_of_mem i ⟨ξ, j, rfl⟩)))
  obtain ⟨⟨g, move⟩, x, all⟩ := And.intro (exists_move_on K (f.image Prod.snd).countable) (countable_iff_exists_subset_range.1 (f.image Prod.snd).countable)
  obtain ⟨_, ⟨θ, rfl⟩, -, swap⟩ := Serves.out (K := X.self.C) g ∅ x countable_empty (by simp)
  obtain ⟨c, e⟩ := S.isPlain.5 (moveHom J θ.1)
  refine le_trans (G.mono (iSup₂_le fun p m => iSup₂_le fun u i => ?_) (Submodule.map_bot _).le) (G.map_le (act (moveHom J (emb X.self.C _ θ⁻¹.1))) ..)
  rintro _ ⟨ξ, j, rfl⟩
  obtain ⟨n, same⟩ := all ⟨p, m, rfl⟩
  refine ⟨_, mem_iSup_of_mem p.1 (mem_iSup_of_mem p.2 (mem_iSup_of_mem (sub m) (mem_iSup_of_mem u (mem_iSup_of_mem i ⟨_, full _ c ((OpHom.lies_iff (emb 𝕂 𝚽)).1 ?_) ξ j, rfl⟩)))),
    .trans ?_ (congrArg (fun s => mul (S.x (moveHom J s) • u) ξ) (show emb X.self.C _ θ⁻¹.1 * (QuaternionForms.move K p.2 * emb X.self.C _ θ.1) = p.2 by
      rw [move _ ⟨p, m, rfl⟩, ← same]
      exact (congrArg _ (swap n).symm).trans ((mul_assoc ..).symm.trans (by simp [← map_mul]))))⟩
  · rw [show emb 𝕂 𝚽 c = raise _ from e, OpHom.lies_iff, OpHom.lies_iff, ← eq]; simpa using lies_move J (OpField.lies θ.1)
  rw [map_mul, map_mul (moveHom J), twice, show moveHom J (emb X.self.C X.self.Fn θ.1) = emb X.self.C _ (moveHom J θ.1) from (True.hom_move ..).symm, map_mul S.x, mul_smul,
    h.left (moveHom J _), h.const _ _ i, ← show _ = raise _ from e]
  simp only [map_ev]; rfl
end

variable {H : (convex P).Convex} (𝕋 : Near.EvenSiteBaseChange X₁.self) [Module 𝕋.base.Cᵐᵒᵖ N] [Module 𝕋.base.Cᵐᵒᵖ A]

set_option maxHeartbeats 1600000 in
theorem IsProduct.exists_slow {j : 𝚽 →ₒ 𝕋.base.Fn} {ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ N} {mul : S.U →+ N →ₗ[𝕋.base.Cᵐᵒᵖ] A} {act} (h : S.IsProduct (ρ <| j ·) mul act)
    (big : 0 ≤ H.1) (closed : Saturated (⊥ : Submodule 𝕋.base.Cᵐᵒᵖ N)) (injects : S.Injects 𝕋.base.C mul j ρ) (φ : X₁.self.Fn →ₒ X.self.Fn)
    (same : ∀ s, j (raise (φ s)) = 𝕋.change.hom s) (const : ∀ c, ∃ k, φ (emb X₁.self.C _ c) = emb X.self.C _ k) (mem : ∀ {D s}, s ∈ X₁.self.all.sec D → φ (X₁.self.fn s) ∈ X.self.secs D)
    (M : RamanujanBound.GrMod (X₁.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (val : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] A) (inj : ∀ a, Function.Injective (val a))
    (rows : ∀ a, IsSpanned mul Rk {ξ | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = op (ev c) • ξ} (val a).range) (fin : ∀ a, Rk (val a).range ⊥ ≠ ⊤)
    (comm : ∀ {a b : Deg H} {s}, s ∈ X₁.self.all.sec ↑(b - a) → ∀ v, val b (M.act a b (X₁.self.all.of (b - a) s) v) = act (od (ev (φ (X₁.self.fn s)))) (val a v)) :
    ∃ (Γ : Bed H 𝕋) (ι : _), Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M ι ∧ ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Hall Γ.R a v ω := by
  let V := {ξ | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = op (ev c) • ξ}
  let O (a) := {v | ∃ (s : _) (u : S.gens), ∃ ξ ∈ V, val a v = mul (S.x (od (od s)) • u.1) ξ}
  let pairs (g : 𝔖) : Set (A × A) := {p | ∃ (s a : _) (u : S.gens) (k : 𝕋.base.C), ∃ ξ ∈ V,
    p = (op k • mul (S.x (od (ev s)) • S.x (od (od a)) • u.1) ξ, op (spare g • k) • mul (S.x (od (ev (g • s))) • S.x (od (od a)) • u.1) ξ)}
  obtain ⟨eval, -, faithful⟩ := h.exact
  refine Exists.imp (fun _ => .imp fun _ => And.right) <| Halves.exists_hall_of_free_odd_vectors 𝕋 big M O (fun a _ null v m => inj a ((faithful _ fun ψ =>
    closed.comap (eval ψ ∘ₗ val a) (bot_unique ((Rk.anti_right bot_le).trans null.le)) m).trans (map_zero _).symm))
    (fun a => by simpa only [← Rk.map_eq (inj a), Submodule.map_top, Submodule.map_bot] using fin a) (fun a => ?_) (fun a c v ⟨s, u, ξ, o, e⟩ => inj a ?_)
    (fun b g => (span ℤ (pairs g)).toAddSubgroup.comap ((val b).prodMap (val b)).toAddMonoidHom) (fun b g y m => inj b ?_)
    (fun {a b s} m v ⟨t, u, ξ, o, e⟩ g k => subset_span ⟨φ (X₁.self.fn s), t, u, k, ξ, o, ?_⟩) fun a b ι J _ _ s c v k m unit zero => inj a ?_
  · rw [← Rk.map_eq (inj a), Submodule.map_top]
    refine bot_unique ((Rk.anti_right (span_le.2 ?_)).trans (rows a).le)
    rintro _ ⟨⟨v, rfl⟩, k⟩; exact ⟨v, subset_span k, rfl⟩
  · obtain ⟨k, eq⟩ := const (.mk late c)
    rw [comm (s := X₁.self.const c) (by simpa using Free.const_mem X₁.self c), map_smul, e, ← h.left, smul_smul, ← map_mul, ← map_mul, (commute_evenEmbedding_oddEmbedding ..).eq, map_mul od,
      Over.fn_const, eq, ← map_ev, ← map_oddEmbedding (emb X.self.C _), h.const _ _ u.2, ← map_smul, ← o]
    simp only [map_ev, map_oddEmbedding, ← eq, same, 𝕋.change.const]
  · obtain ⟨n, z, p, sum⟩ := Submodule.mem_span_set'.1 m
    choose s a u k ξ o e using (p · |>.2)
    simp only [e, Prod.smul_mk, ← prod_mk_sum] at sum
    obtain ⟨zero, sum⟩ := Prod.mk.inj (show _ = (val b 0, val b y) from sum)
    refine sum.symm.trans (.trans ?_ ((h.turn g (s := s) (a := a) (u := u) (k := k) (ξ := fun l => z l • ξ l) (fun l c => by rw [map_zsmul, o l c, smul_comm])
      (.trans ?_ (zero.trans (map_zero (val b))))).trans (map_zero _).symm)) <;> exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul, smul_comm (z _)]
  · refine (LinearMap.prodMap_apply (val b) (val b) _).trans ?_
    dsimp only
    rw [LinearMap.map_smul, LinearMap.map_smul, comm m, comm (X₁.self.hasSwaps.copy g m), e, ← h.left, ← h.left, ← map_smul φ,
      show g • X₁.self.fn s = X₁.self.fn (g • s) from UltraPower.smul_mk ..]
  choose t u ξ o e using (v · |>.2)
  obtain ⟨B, cv, le⟩ := exists_convex_ge (H := H) (b - a)
  replace zero := congrArg (val b) zero
  simp only [map_sum, map_smul, map_zero, comm (m _), e] at zero ⊢
  simpa only [map_smul] using injects (a := t) (c := c) u (fun l => k l • ξ l) cv (fun i => Over.IsCleared.sections_le_of_le le (mem (m i))) (by simpa only [same] using! unit)
    (.trans (Finset.sum_congr rfl fun l _ => .trans (Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.map_smul, o l, LinearMap.map_smul, LinearMap.map_smul, h.left]) Finset.smul_sum.symm) zero)

end FormsAsCovers.Summit.Far.Halves.Loom
