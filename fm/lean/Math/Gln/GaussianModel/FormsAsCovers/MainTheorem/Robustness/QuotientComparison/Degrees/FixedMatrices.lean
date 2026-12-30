import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CompositumExtension

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Degrees

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set Link
open Grand.Limit (Divisors IsConvex)
open Transport (ground fixed)
open Covers (Cvx)
open Summit.Model.Over

variable {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {pull : (P₀ → ℝ) → P → ℝ} {H : (convex P).Convex} {θ : ℝ}

theorem exists_pulled (f : X₀.Hom X pull) : ∃ π : X₀.self.Ring → X.self.Ring, (∀ {D s}, s ∈ X₀.self.all.sec D → π s ∈ X.self.all.sec (pull D)) ∧ ∀ x σ q, ‖X.self.fn (π σ)‖ = ‖X₀.self.fn σ‖ ∧
    ‖ground X.self (f.change.hom x) * X.self.fn (π σ) - X.self.fn (π q)‖ = ‖ground X₀.self x * X₀.self.fn σ - X₀.self.fn q‖ := by
  let Φ : X₀.self.Fn →+* X.self.Fn := (pullFn (f.same X.self)).toRingHom.comp (Diagonal.PartialClassEmbedding.groundFn (f.under X.self)).toRingHom
  have fn s : X.self.fn ((f.same X.self).ring (Diagonal.PartialClassEmbedding.ground (f.under X.self) s)) = Φ (X₀.self.fn s) :=
    (pullFn_fn (f.same X.self) _).symm.trans (congrArg (pullFn _) (Diagonal.PartialClassEmbedding.fn_ground (f.under X.self) s))
  have old x : ground X.self (f.change.hom x) = Φ (ground X₀.self x) := (pullFn_ground (f.same X.self) x).symm.trans (congrArg (pullFn _) (Covers.groundFn_embed (f.under X.self) x).symm)
  exact ⟨_, fun m => (f.same X.self).mem_sec (Diagonal.PartialClassEmbedding.ground_mem (f.under X.self) m), fun x σ q => by simp only [fn, old, ← map_mul, ← map_sub, norm_hom Φ, and_self]⟩

theorem tendsto_pulled (f : X₀.Hom X pull) {D} (c : IsConvex D) : Tendsto f.change.hom (sections X₀ D) (sections X (pull D)) := by
  obtain ⟨π, mem, norm⟩ := exists_pulled f
  have first := f.isPull.convex X₀.isBig_first.convex
  refine tendsto_comap_iff.2 (nearby_of_fractions (f.isPull.convex c) fun U u V v ε p => ?_)
  obtain ⟨t, u, v, z, le⟩ := ((eventually_mem_nearby Transport.convex_zero first u).and ((eventually_mem_nearby (f.isPull.convex c) first v).and (Ioc_mem_nhdsGT (half_pos p)))).exists
  have near {D s U} (m : s ∈ X.self.all.sec D) (u : U ∈ X.self.nearby D) : X.self.fn s ∈ U := nearby_sec (l := pure ()) (s := fun _ => s) (.of_forall fun _ => m) u
  have smul : pull (t • X₀.first) = t • pull X₀.first := f.isPull.linear.map_smul ..
  refine ((hasBasis_nearby _).comap _).eventually_iff.2 ⟨t, z, fun x ⟨σ, m, q, n, large, small⟩ => ?_⟩
  rw [← (norm x σ q).1] at large; rw [← (norm x σ q).2] at small
  refine ⟨_, near (by rw [zero_add, ← smul]; exact mem m) u, _, near (by rw [← smul, ← show pull (D + t • X₀.first) = pull D + pull (t • X₀.first) from f.isPull.linear.map_add ..]; exact mem n) v, ?_⟩
  dsimp only [Function.comp]
  generalize X.self.fn (π σ) = σ, X.self.fn (π q) = q, ground X.self _ = x at large small
  obtain ⟨r, e⟩ := OpField.regular σ
  have : ‖σ * r - 1‖ ≤ t := by
    rw [norm_sub_rev, rank_one_sub (e := σ * r) (by rw [← mul_assoc, e])]; linarith only [large, e ▸ rank_mul_le_left (σ * r) σ]
  refine ⟨r, by linarith only [this, le, p], .inl ?_⟩
  grw [show x - q * r = (x * σ - q) * r - x * (σ * r - 1) by noncomm_ring, norm_sub_le, rank_mul_le_left _ r, rank_mul_le_right x (σ * r - 1), this, small, le, add_halves]

theorem ratio_pulled (f : X₀.Hom X pull) {H₀} (dom : pull H₀.1 ∈ Deg H) {p u e : Deg H₀} {p' v : Deg H} {x y σ q} (r : Covers.IsRatio p θ u e (ground X₀.self x) σ q) (z : 0 ≤ θ)
    (le : Cvx (p' - f.isPull.deg dom p)) (m : y ∈ monomials X ↑(v - f.isPull.deg dom u)) : ∃ e σ q, Covers.IsRatio p' θ v e (ground X.self (y * f.change.hom x)) σ q := by
  obtain ⟨π, mem, norm⟩ := exists_pulled f
  have up {a} (c : Cvx a) : Cvx (f.isPull.deg dom a) := f.isPull.convex c
  refine ⟨f.isPull.deg dom e, π σ, fixed _ y * π q, up r.1, show Cvx _ from ((up (.of r.2)).add (le.smul z)).congr (by rw [map_sub, map_smul]; module), mem r.den,
    X.self.sec_le (congrArg Subtype.val (show v - f.isPull.deg dom u + f.isPull.deg dom (u + e) = v + f.isPull.deg dom e by rw [map_add]; abel)).le (X.self.all.mul (m.2 _) (mem r.num)),
    r.rank.trans (norm x σ q).1.ge, ?_⟩
  rw [map_mul, map_mul, show X.self.fn (fixed _ y) = ground _ y from rfl, mul_assoc, ← mul_sub]
  exact (rank_mul_le_right ..).trans ((norm x σ q).2.trans_le r.near)

theorem move_fixed {F : Type} [OpField F] {x : F} (h : ∀ g : 𝔖, g • x = x) (J) : move J x = x := let ⟨g, e⟩ := QuaternionForms.exists_move_eq J x; e.trans (h g)

theorem word_fixed {x} (m : x ∈ words X) (g : 𝔖) : g • x = x := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨n, _, rfl⟩ := mem_iUnion.1 m; exact (X.chart n).smul_x ..
  | one => exact smul_one g
  | mul _ _ _ _ h k => rw [smul_mul', h, k]

variable (X) in
noncomputable abbrev coord : AddChar ℚ X.line.F := (Line.rational X.k X.F ℚ).x

local notation "𝐱" => coord X

theorem new_word (r) : 𝐱 r ∈ words X.line := Submonoid.subset_closure (mem_iUnion_of_mem 0 ⟨(0, r), show 𝐱 r * X.toLine.change.hom ((X.chart 0).x 0) = _ by simp⟩)

theorem word_split {x} (m : x ∈ words X.line) : ∃ r, ∃ y ∈ words X, x = 𝐱 r * X.toLine.change.hom y := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨n, a, rfl⟩ := mem_iUnion.1 m; exact ⟨a.2, _, Submonoid.subset_closure (mem_iUnion_of_mem n ⟨a.1, rfl⟩), rfl⟩
  | one => exact ⟨0, 1, one_mem _, by simp⟩
  | mul _ _ _ _ h k =>
    obtain ⟨⟨r, y, m, rfl⟩, s, z, n, rfl⟩ := And.intro h k
    exact ⟨r + s, y * z, mul_mem m n, by rw [AddChar.map_add_eq_mul, map_mul]; exact ((Line.rational X.k X.F ℚ).commute s (X.toLine.change.hom y)).symm.mul_mul_mul_comm ..⟩

def taken : Set Site := TestsBoundedBy.even '' (TestsBoundedBy.even '' (TestsBoundedBy.even '' range TestsBoundedBy.even))

theorem lies_const {F : Type} [OpField F] (c : F) : Lies takenᶜ (ev (od c)) := (QuaternionForms.lies_move TestsBoundedBy.even (lies_range_odd_oddEmbedding c)).mono (by rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; simp [taken])

variable {ψ : X.line.F →+* X.F} (h : IsSubst ψ)
include h

theorem exists_const (r) : ∃ c, Lies takenᶜ c ∧ ∀ g, ev (ψ (ev (𝐱 r * X.toLine.change.hom g))) = emb X.k X.F c * ev (ev (ev g)) := let ⟨c, (e : ψ (𝐱 r) = _)⟩ := h.new r
  ⟨_, lies_const c, fun g => by
    rw [map_mul, show ev (𝐱 r) = 𝐱 r from move_fixed (word_fixed (new_word r)) _, ← map_ev X.toLine.change.hom, map_mul, e, h.old, map_mul, map_ev (emb X.k X.F), map_oddEmbedding (emb X.k X.F)]⟩

theorem base_mem {ρ} (f : X₀.Hom X (· ∘ ρ)) {𝓐 B} (sub : Diagonal.True.IsSub B) (const : ∀ c, emb X.k X.F c ∈ B) (copy : ∀ g : 𝔖, ∀ x ∈ B, g • x ∈ B) (old : MapsTo f.change.hom 𝓐 B) {x}
    (m : x ∈ Diagonal.True.field (X₀.toLine.change.hom '' 𝓐 ∪ range (coord X₀))) : ev (ψ (ev (od (f.line.change.hom x)))) ∈ B ⊓ lying X.F takenᶜ := by
  have step (J x) (m : x ∈ B) : move J x ∈ B := let ⟨g, e⟩ := QuaternionForms.exists_move_eq J x; e ▸ copy g x m
  refine Diagonal.True.field_le (S := (B ⊓ lying X.F takenᶜ).comap (ev.comp (ψ.comp (ev.comp (od.comp f.line.change.hom.toRingHom))))) (.comap (S := B ⊓ lying X.F takenᶜ) ⟨sub.closed.inter (isClosed_lying _),
    fun {u} m => ⟨sub.inv m.1, m.2.imp fun _ => .imp_right (.imp_right fun k g e => Units.eq_inv_of_mul_eq_one_left (by rw [← k g e, ← smul_mul', u.mul_inv, smul_one]))⟩⟩ _) ?_ m
  rintro _ (⟨a, i, rfl⟩ | ⟨r, rfl⟩) <;> change ev (ψ (ev (od (f.line.change.hom _)))) ∈ B ⊓ lying X.F takenᶜ
  · rw [show f.line.change.hom (X₀.toLine.change.hom a) = X.toLine.change.hom (f.change.hom a) from (Line.rational X₀.k X₀.F ℚ).lift_hom_emb _ f.change a, ← map_oddEmbedding X.toLine.change.hom, ← map_ev X.toLine.change.hom, h.old]
    exact ⟨step _ _ (step _ _ (step _ _ (step _ _ (old i)))), (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (QuaternionForms.lies_move _ (lies_range_odd_oddEmbedding _)))).mono (by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩; simp [taken])⟩
  obtain ⟨c, l, e⟩ := exists_const h r
  specialize e 1; simp only [map_one, mul_one] at e
  rw [show f.line.change.hom (coord X₀ r) = 𝐱 r from (Line.rational X₀.k X₀.F ℚ).lift_x _ f.change r, show od (𝐱 r) = 𝐱 r from move_fixed (word_fixed (new_word _)) _, e]
  exact ⟨const c, (emb X.k X.F).lies_iff.2 l⟩

end FormsAsCovers.Summit.Robustness.Degrees
