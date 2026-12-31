import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.GroundFieldShifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Robustness.Link Summit.Model Summit.Model.Over
open Transport (IsComb)
open Diagonal.PartialClassEmbedding (groundFn ground_mem)
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {D : P × ℝ → ℝ}

local notation "𝐑" => Line.rational X.k X.F ℚ

section

variable {ψ : (Line.rational X.k X.F ℚ).G →+* X.F} (old : ∀ s, ψ (emb X.F _ s) = ev s) (new : ∀ q, ∃ c, ψ ((Line.rational X.k X.F ℚ).x q) = od (emb X.k X.F c))
include old new

theorem isComb_ground {v N a} (f : N.Finite) (h : IsComb X.k (F := (𝐑).G) (ShiftRepresentation.levels X.self v N) a) : IsComb X.k (F := X.F) N (ψ a) := by
  obtain ⟨c, a, m, rfl⟩ := h
  obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.even f.countable
  obtain ⟨θ, h⟩ := Transport.exists_swap_span (K := X.k) (F := X.F) g f
  have const (c) : ψ (emb X.k (𝐑).G c) = emb X.k X.F (ev c) := by rw [← (𝐑).const, old, map_ev]
  refine ⟨ev c * ↑θ⁻¹, _, h (ψ a) ?_, by rw [← mul_assoc, ← map_mul, θ.inv_mul_cancel_right, map_mul, const]⟩
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t, -, b, m, rfl⟩ := h
    obtain ⟨c, new⟩ := new t
    rw [((𝐑).commute t _).eq, map_mul, old, new, ← map_oddEmbedding]
    exact Submodule.smul_mem _ (MulOpposite.op (od c)) (Submodule.subset_span ⟨b, m, (e b m).symm⟩)
  | zero => simp
  | add _ _ _ _ h k => simpa using add_mem h k
  | smul c a _ h => exact mem_of_eq_of_mem ((map_mul ψ a _).trans (congrArg _ (const c.unop))) (Submodule.smul_mem _ (MulOpposite.op (ev c.unop)) h)

set_option maxHeartbeats 1000000 in
theorem mem_ground (norm : ∀ z, ‖ψ z‖ = ‖z‖) {s : ℕ → ℕ → (𝐑).G} {Q} (q : X.line.Near D Q) (m : (fun n => UltraPower.mk late (s n)) ∈ X.self.line.all.sec D) :
    X.self.fn (fun n => .mk late (ψ <| s n ·)) ∈ X.self.secs (D ⟨·, 0⟩) := fn_mem_sections_of_isLeft (Y := X.self) (s := fun n => (ψ <| s n ·)) (Line.isConvex_middle q.1) fun ε p => by
  filter_upwards [eventually_isLeft (Y := X.self.line) q.1 m p] with n ⟨N, Q, a, h⟩
  have e p : X.line.val n (p, 0) = (X.val n p).comp (.fst _ ℚ) := AddMonoidHom.ext fun φ => show X.lineVal n (p, 0) φ = X.val n p φ.1 by simp
  refine ⟨fun G => N (G.comp (.fst _ ℚ)), fun G => Q (G.comp (.fst _ ℚ)), ⟨⟨a.1.1.comp _, a.1.2.comp _⟩, fun _ => a.2 _, fun p => by simpa [e] using a.den (p, 0),
    fun p => by simpa [e] using a.num (p, 0)⟩, h.mono fun _ h => h.mono fun i ⟨τ, β, f⟩ => ?_⟩
  have mono {S S' : Set (𝐑).G} {a} (h : IsComb X.k S a) (l : S ⊆ S') : IsComb X.k S' a := h.imp fun _ => .imp fun _ => .imp_left (Submodule.span_mono l ·)
  have x : IsComb X.k (F := (𝐑).G) (ShiftRepresentation.levels X.self (ε • 1) ((X.self.variety n).pad (fun G => N (G.comp (.fst _ ℚ))) i ∪ 1)) τ := mono f.den <| union_subset
    ((ShiftRepresentation.pad_subset (Y := X.self) (D := 0) (w := 0) (.of_eq 0 (by simp)) (fun x => by simpa using le_of_abs_le (a.den x)) i).trans fun _ => .imp fun _ => .imp (·.trans (zero_add _).le) (.imp fun _ => .imp_left .inl))
    (singleton_subset_iff.2 ⟨0, by simp [Prod.le_def, p.le], 1, .inr rfl, by simp⟩)
  exact ⟨ψ τ, ψ β, isComb_ground old new ((Pads.finite_pad ..).union finite_one) x,
    isComb_ground old new (Pads.finite_pad ..) (mono f.num (ShiftRepresentation.pad_subset (Y := X.self) (hasSlopes_of_convex q.1) (le_of_abs_le <| a.num ·) i)), f.unit.map ψ, by rw [← map_mul, ← map_sub, norm]; exact f.near⟩

end

theorem lift_self (z : (𝐑).G) : X.self.line.change.hom z = z := by
  let φ : (𝐑).G →ₒ (𝐑).G := X.self.line.change.hom
  have poly {f} (m : f ∈ (𝐑).polys) : φ f = f := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨q, -, rfl⟩ := h; exact (𝐑).lift_x _ X.self.change q
    | zero => exact map_zero φ
    | add _ _ _ _ h k => rw [map_add, h, k]
    | smul c a _ h => exact (map_mul φ a _).trans (congrArg₂ _ h ((𝐑).lift_hom_emb _ X.self.change c.unop))
  refine eq_of_forall_dist_le (x := φ z) fun ε p => ?_
  obtain ⟨q, m, u, b, n, l⟩ := (𝐑).isFraction z _ (half_pos p)
  grw [dist_eq_norm, ← rank_mul_unit u, show (φ z - z) * q = φ (z * q - b) - (z * q - b) by simp [poly m, poly n, sub_mul], norm_sub_le, norm_map, l, add_halves]

theorem exists_subst (T : ShiftRepresentation Y) (h : ∀ q, T.op q ∈ range Y.change.j) : ∃ Ψ : X.line.self.Ring →+* X.self.Fn,
    (∀ s, groundFn Y (Ψ s) = T.fn (Y.line.fn (Diagonal.PartialClassEmbedding.ground Y.line s))) ∧ ∀ ⦃D s⦄, s ∈ X.line.self.all.sec D → Ψ s ∈ X.self.secs (D ⟨·, 0⟩) := by
  obtain ⟨ψ, same, iso, old, new⟩ := T.exists_ground h
  have norm := iso.norm_map_of_map_zero ψ.map_zero
  obtain ⟨Ψ, e⟩ : ∃ Ψ : X.line.self.Fn →+* X.self.Fn, ∀ a, Ψ (mk₂ a) = mk₂ (ψ <| a ·) :=
    ⟨_, RingHom.liftOfRightInverse_comp_apply (mk₂ (R := X.line.F)) _ (Function.rightInverse_surjInv Robustness.Link.mk₂_surjective) ⟨mk₂.comp (ψ.compLeft _), fun a (z : _ = _) =>
      norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₂ _) (by simpa [z, norm] using tendsto_mk₂ a))⟩⟩
  refine ⟨Ψ.comp X.line.self.fn, fun s => ?_, fun D s m => ?_⟩
  · obtain ⟨a, k⟩ := Robustness.Link.mk₂_surjective (X.line.self.fn s)
    rw [Diagonal.PartialClassEmbedding.fn_ground, RingHom.comp_apply, ← k, e]
    simpa only [groundFn, mk₂_apply, UltraPower.map_mk, same] using (T.fn_mk₂ (Y.line.change.hom <| a ·)).symm
  obtain rfl | ⟨U, Q, q, l, m⟩ := m; simp
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  have := ground_mem X.self.line ((Tests.Tower.mem_sec q).2 m)
  have id z : X.self.line.change.hom z = z := lift_self z
  rw [show Diagonal.PartialClassEmbedding.ground X.self.line (UltraPower.mk late ∘ s) = fun n => .mk late (s n) from funext fun n => (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => id _))] at this
  obtain ⟨t, k, eq⟩ := mem_ground old new norm q this
  exact ⟨t, X.self.sec_le (fun _ => l _) k, eq.trans (e fun q => s q.1 q.2).symm⟩

end FormsAsCovers.Summit.Prime.StrongRankDescent
