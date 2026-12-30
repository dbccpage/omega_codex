import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.MapsAndRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ApproximateSectionLimits

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests Set

open Transport (IsComb)

open Transport.Toeplitz (norm_synonym)

open scoped Pointwise

noncomputable section

variable {F : Type} [OpField F] {τ s β e e₀ e₁ x y : F}

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} (Y : X.Over)

local notation "𝐑" => Line.rational Y.K Y.F ℚ

open ShiftRepresentation (levels pad_subset)

structure Subst where
  op : ℚ → Y.K
  ψ : (𝐑).G →+* Y.F
  norm (z) : ‖ψ z‖ = ‖z‖
  old (s : _) : ψ (emb Y.F _ s) = ev s
  new (t) : ψ ((𝐑).x t) = od (emb Y.K Y.F (op t))

namespace Subst

variable {Y} (T : Subst Y) {v w : ℝ × ℝ} {D : P × ℝ → ℝ} {ε : ℝ}

theorem isComb {N a} (f : N.Finite) (h : IsComb Y.K (levels Y v N) a) : IsComb Y.K N (T.ψ a) := by
  obtain ⟨c, a, m, rfl⟩ := h
  obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.even f.countable
  obtain ⟨θ, h⟩ := Transport.exists_swap_span (K := Y.K) g f
  have const (c) : T.ψ (emb Y.K (𝐑).G c) = emb Y.K Y.F (ev c) := by rw [← (𝐑).const, T.old, map_ev]
  refine ⟨ev c * ↑θ⁻¹, _, h (T.ψ a) ?_, by rw [← mul_assoc, ← map_mul, θ.inv_mul_cancel_right, map_mul, const]⟩
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t, -, b, m, rfl⟩ := h
    rw [((𝐑).commute t _).eq, map_mul, T.old, T.new, ← map_oddEmbedding]
    exact Submodule.smul_mem _ (MulOpposite.op (od (T.op t))) (Submodule.subset_span ⟨b, m, (e b m).symm⟩)
  | zero => simp
  | add _ _ _ _ h k => simpa using add_mem h k
  | smul c a _ h => exact mem_of_eq_of_mem ((map_mul T.ψ a _).trans (congrArg _ (const c.unop))) (Submodule.smul_mem _ (MulOpposite.op (ev c.unop)) h)

theorem eventually_terms (c : IsConvex D) (k : HasSlopes D w) {s : ℕ → ℕ → (𝐑).G} (m : (fun n => UltraPower.mk late (s n)) ∈ Y.line.all.sec D) (p : 0 < ε) :
    ∀ᶠ n in late, ∃ N Q, AreNear X (D ⟨·, 0⟩) ε n N Q ∧ ∀ᶠ k in late, ∀ᶠ i in late, ∃ τ β, IsLeft ((X.chart n).map Y.change) N Q i ε (T.ψ (s n k)) τ β := by
  filter_upwards [eventually_isLeft (Y := Y.line) c m p] with n ⟨N, Q, a, h⟩
  have e p : X.line.val n (p, 0) = (X.val n p).comp (.fst _ ℚ) := AddMonoidHom.ext fun φ => show X.lineVal n (p, 0) φ = X.val n p φ.1 by simp
  refine ⟨fun G => N (G.comp (.fst _ ℚ)), fun G => Q (G.comp (.fst _ ℚ)), ⟨⟨a.1.1.comp _, a.1.2.comp _⟩, fun _ => a.2 _, fun p => by simpa [e] using a.den (p, 0),
    fun p => by simpa [e] using a.num (p, 0)⟩, h.mono fun _ h => h.mono fun i ⟨τ, β, f⟩ => ?_⟩
  have mono {S S' : Set (𝐑).G} {a} (h : IsComb Y.K S a) (l : S ⊆ S') : IsComb Y.K S' a := h.imp fun _ => .imp fun _ => .imp_left (Submodule.span_mono l ·)
  have x : IsComb Y.K (levels Y (ε • 1) ((Y.variety n).pad (fun G => N (G.comp (.fst _ ℚ))) i ∪ 1)) τ := mono f.den <| union_subset
    ((pad_subset (D := 0) (w := 0) (.of_eq 0 (by simp)) (fun x => by simpa using le_of_abs_le (a.den x)) i).trans fun _ => .imp fun _ => .imp (·.trans (zero_add _).le) (.imp fun _ => .imp_left .inl))
    (singleton_subset_iff.2 ⟨0, by simp [Prod.le_def, p.le], 1, .inr rfl, by simp⟩)
  have y := mono f.num (pad_subset k (le_of_abs_le <| a.num ·) i)
  exact ⟨_, _, ⟨T.isComb ((Pads.finite_pad ..).union finite_one) x, T.isComb (Pads.finite_pad ..) y, f.unit.map T.ψ, by rw [← map_mul, ← map_sub, T.norm]; exact f.near⟩⟩

theorem exists_fn : ∃ Ψ : Y.line.Fn →+* Y.Fn, ∀ a, Ψ (mk₂ a) = mk₂ (T.ψ <| a ·) :=
  ⟨_, RingHom.liftOfRightInverse_comp_apply (mk₂ (R := Y.line.F)) _ (Function.rightInverse_surjInv mk₂_surjective) ⟨mk₂.comp (T.ψ.compLeft _), fun a (z : _ = _) =>
    norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₂ _) (by simpa [z, T.norm] using tendsto_mk₂ a))⟩⟩

def fn : Y.line.Fn →+* Y.Fn := T.exists_fn.choose

theorem fn_mk₂ (a) : T.fn (mk₂ a) = mk₂ (T.ψ <| a ·) := T.exists_fn.choose_spec a

@[simp] theorem norm_fn : ∀ f, ‖T.fn f‖ = ‖f‖ := mk₂_surjective.forall.2 fun a => T.fn_mk₂ a ▸ tendsto_nhds_unique (tendsto_mk₂ _) (by simpa [T.norm] using tendsto_mk₂ a)

theorem fn_embed (f) : T.fn (Y.line.embed f) = Y.embed (T.ψ f) := T.fn_mk₂ fun _ => f

theorem fn_mem {s : Y.line.Ring} (m : s ∈ Y.line.all.sec D) : T.fn (Y.line.fn s) ∈ Y.secs (D ⟨·, 0⟩) := by
  obtain rfl | ⟨U, Q, q, l, m⟩ := m; simp
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  obtain ⟨t, k, e⟩ := fn_mem_sections_of_isLeft (Line.isConvex_middle q.1) fun ε p => T.eventually_terms q.1 (hasSlopes_of_convex q.1) ((Tower.mem_sec q).2 m) p
  exact ⟨t, Y.sec_le (fun _ => l _) k, e.trans (T.fn_mk₂ fun q => s q.1 q.2).symm⟩

theorem tendsto_fn (D : P × ℝ → ℝ) : Tendsto T.fn (Y.line.nearby D) (Y.nearby (D ⟨·, 0⟩)) := ((Summit.Model.Over.hasBasis_nearby _).tendsto_iff (Summit.Model.Over.hasBasis_nearby _)).2 fun ε p => ⟨ε, p, by
  rintro f ⟨τ, m, b, k, l, n⟩
  obtain ⟨⟨σ, m, x : Y.fn σ = _⟩, q, k, y : Y.fn q = _⟩ := And.intro (T.fn_mem m) (T.fn_mem k)
  have e p : X.line.first (p, 0) = X.first p := show Line.box (X.chart 0).H 1 (X.lineVal 0 (p, 0)) = _ by simp [Line.box, Summit.Model.first]
  exact ⟨σ, by simpa [e] using! m, q, by simpa [e] using! k, by rwa [x, T.norm_fn], by rwa [x, y, ← map_mul, ← map_sub, T.norm_fn]⟩⟩

end Subst

variable {Y} {H : (convex P).Convex} {θ : ℝ}

theorem ratio_ground {p u e : Deg H} {f σ q} (r : Covers.IsRatio p θ u e (Transport.ground X.self f) σ q) (Y : X.Over) : ∃ σ q, Covers.IsRatio p θ u e (Transport.ground Y f) σ q := by
  refine ⟨_, _, r.1, r.2, Diagonal.PartialClassEmbedding.ground_mem Y r.den, Diagonal.PartialClassEmbedding.ground_mem Y r.num, ?_, ?_⟩ <;> simp only [Diagonal.PartialClassEmbedding.fn_ground]
  · exact r.rank.trans (norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).ge
  rw [← Covers.groundFn_embed, ← map_mul, ← map_sub]; exact (norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).trans_le r.near

theorem exists_moved (J : Site ↪ Site) (f : X.F) : ∃ g : 𝔖, ∀ σ q, ‖Y.fn (g • σ)‖ = ‖Y.fn σ‖ ∧
    ‖Transport.ground Y (move J f) * Y.fn (g • σ) - Y.fn (g • q)‖ = ‖Transport.ground Y f * Y.fn σ - Y.fn q‖ := (QuaternionForms.exists_move_eq J f).imp fun g e σ q => by
  have k (s) : Y.fn (g • s) = g • Y.fn s := (UltraPower.smul_mk ..).symm
  rw [e, k, k, show Transport.ground Y (g • f) = g • Transport.ground Y f from map_smul ((UltraPower.diag late).comp ((UltraPower.diag late).comp Y.change.hom)) g f, ← smul_mul', ← smul_sub]
  exact ⟨Laurent.rank_smul .., Laurent.rank_smul ..⟩

theorem ratio_move {p u e : Deg H} {f σ q} (r : Covers.IsRatio p θ u e (Transport.ground Y f) σ q) (J) : ∃ σ q, Covers.IsRatio p θ u e (Transport.ground Y (move J f)) σ q :=
  let ⟨g, h⟩ := exists_moved (Y := Y) J f; ⟨_, _, r.1, r.2, Y.hasSwaps.copy g r.den, Y.hasSwaps.copy g r.num, r.rank.trans (h σ q).1.ge, (h σ q).2.trans_le r.near⟩

variable (X) in
abbrev sections (D : P → ℝ) : Filter X.F := comap (Transport.ground X.self) (X.self.nearby D)

theorem tendsto_move (J) (D : P → ℝ) : Tendsto (move J) (sections X D) (sections X D) := (((Summit.Model.Over.hasBasis_nearby _).comap _).tendsto_iff ((Summit.Model.Over.hasBasis_nearby _).comap _)).2 fun ε p =>
  ⟨ε, p, fun f ⟨σ, m, q, n, r, l⟩ => let ⟨g, h⟩ := exists_moved (Y := X.self) J f; ⟨_, X.self.hasSwaps.copy g m, _, X.self.hasSwaps.copy g n, r.trans (h σ q).1.ge, (h σ q).2.trans_le l⟩⟩

structure IsSubst (ψ : X.line.F →+* X.F) : Prop where
  isometry : Isometry ψ
  old (s : _) : ψ (X.toLine.change.hom s) = ev s
  new (q) : ∃ c, ψ ((Line.rational X.k X.F ℚ).x q) = od (emb X.k X.F c)

namespace IsSubst

variable {ψ : X.line.F →+* X.F} (h : IsSubst ψ)
include h

theorem exists_subst : ∃ T : Subst X.self, ∀ f, T.fn (Transport.ground X.self.line f) = Transport.ground X.self (ψ f) := by
  choose op new using h.new
  let R := Line.rational X.k X.F ℚ
  let φ : R.G →+* R.G := X.self.line.change.hom.toRingHom
  have poly {f} (m : f ∈ R.polys) : φ f = f := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨q, -, rfl⟩ := h; exact R.lift_x _ X.self.change q
    | zero => exact φ.map_zero
    | add _ _ _ _ h k => rw [φ.map_add, h, k]
    | smul c a _ h => exact (φ.map_mul a _).trans (congrArg₂ (· * ·) h (R.lift_hom_emb _ X.self.change c.unop))
  have all f : φ f = f := eq_of_forall_dist_le fun ε p => by
    obtain ⟨q, m, u, b, n, l⟩ := R.isFraction f _ (half_pos p)
    rw [dist_eq_norm, ← rank_mul_unit u, show (φ f - f) * q = φ (f * q - b) - (f * q - b) by rw [map_sub, map_mul, poly m, poly n]; noncomm_ring]
    grw [norm_sub_le, norm_hom φ, l, add_halves]
  let T : Subst X.self := ⟨op, ψ, h.isometry.norm_map_of_map_zero ψ.map_zero, h.old, new⟩
  exact ⟨T, fun f => (T.fn_embed (φ f)).trans (congrArg (Transport.ground X.self <| ψ ·) (all f))⟩

theorem tendsto (D : P × ℝ → ℝ) : Tendsto ψ (sections X.line D) (sections X (D ⟨·, 0⟩)) := let ⟨T, e⟩ := h.exists_subst
  tendsto_comap_iff.2 (((T.tendsto_fn D).comp ((Covers.nearby_ground X.self.line D).comp tendsto_comap)).congr fun f => (congrArg T.fn (Covers.groundFn_embed ..)).trans (e f))

theorem ratio {H'} (R : PolarisedCircleProduct Y H H') {p u e : Deg H'} {f σ q} (r : Covers.IsRatio p θ u e (Transport.ground X.line.self f) σ q) :
    ∃ σ q, Covers.IsRatio (R.mid p) θ (R.mid u) (R.mid e) (Transport.ground X.self (ψ f)) σ q := by
  obtain ⟨⟨T, eq⟩, _, _, r⟩ := And.intro h.exists_subst (ratio_ground r X.self.line)
  obtain ⟨⟨σ, m, x : X.self.fn σ = _⟩, q, k, y : X.self.fn q = _⟩ := And.intro (T.fn_mem r.den) (T.fn_mem r.num)
  exact ⟨σ, q, Line.isConvex_middle r.1, Line.isConvex_middle r.2, m, k, by rw [x, T.norm_fn]; exact r.rank, by rw [x, y, ← eq, ← map_mul, ← map_sub, T.norm_fn]; exact r.near⟩

end IsSubst

end

end FormsAsCovers.Summit.Robustness.Link
