import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Decomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.FixedMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellHypotheses

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Degrees

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Set Link Prime.StrongRankDescent Compare
open Grand.Limit (Divisors IsConvex)
open Transport (ground fixed IsAmple)
open Covers (Cvx In)
open Robustness.Exact (plan)

variable {P J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {V : P × ℝ → ℝ} {δ : ℝ}

theorem monomials_mul {D E F : P → ℝ} {x y} (h : x ∈ monomials X D) (k : y ∈ monomials X E) (l : D + E ≤ F) : x * y ∈ monomials X F :=
  ⟨fun g => by rw [smul_mul', h.1, k.1], fun Y => mem_of_eq_of_mem (funext fun _ => by simp [fixed]) (Y.sec_le l (Y.all.mul (h.2 Y) (k.2 Y)))⟩

theorem monomials_raise {D E x} (h : x ∈ monomials X D) (l : D ∘ Prod.fst ≤ E) : X.toLine.change.hom x ∈ monomials X.line E :=
  ⟨fun g => by rw [← _root_.map_smul, h.1], fun Y => by
    rw [show fixed Y (X.toLine.change.hom x) = (X.toLine.same Y).ring (fixed (X.toLine.under Y) x) from
      funext fun _ => (UltraPower.map_mk (X.toLine.same Y).hom fun _ => (X.toLine.under Y).change.hom x).symm]
    exact Y.sec_le l ((X.toLine.same Y).mem_sec (h.2 (X.toLine.under Y)))⟩

theorem monomials_central {D x} (h : x ∈ monomials X D) : fixed Y x ∈ Subring.center Y.Ring := Subring.mem_center_iff.2 fun s => funext fun n =>
  (Apart.commute ⟨∅, ((UltraPower.diag late).comp Y.change.hom).lies_iff.2 ⟨∅, subset_rfl, countable_empty, fun g _ => h.1 g⟩, (Nominal.lies (s n)).mono (by simp)⟩).symm

theorem ratio_mono {p u e : Deg H} {θ θ' f σ q} (h : Covers.IsRatio (Y := Y) p θ u e f σ q) (c : Cvx p) (l : θ ≤ θ') : Covers.IsRatio p θ' u e f σ q :=
  ⟨h.1, show Cvx _ from ((Cvx.of h.2).add (c.smul (sub_nonneg.2 l))).congr, h.den, h.num, by linarith only [h.rank, l], h.near.trans l⟩

theorem monomials_ratio {p u : Deg H} {x} (h : x ∈ monomials X u) : Covers.IsRatio p 0 u 0 (ground Y x) 1 (fixed Y x) :=
  ⟨Cvx.zero (H := H), show Cvx _ from Cvx.zero.congr, Y.all.one le_rfl, (add_zero u).symm ▸ h.2 Y, by simp, by rw [map_one, mul_one]; exact (norm_eq_zero.2 (sub_self _)).le⟩

structure Middle (H : (convex P).Convex) (H' : (convex (P × ℝ)).Convex) where
  μ : Deg H' →ₗ[ℝ] Deg H
  eq (u : Deg H') : (μ u).1 = (u.1 ⟨·, 0⟩)
  polar : (H'.1 ⟨·, 0⟩) = H.1

def Middle.of (T : PolarisedCircleProduct Y H H') : Middle H H' := ⟨T.mid, fun _ => rfl, T.polar⟩

namespace Middle

variable (m : Middle H H') {u : Deg H'}

theorem unique (T : PolarisedCircleProduct Y H H') : m = .of T := by obtain ⟨μ, e, _⟩ := m; congr; exact LinearMap.ext fun u => Subtype.ext (e u)

theorem nef (c : Cvx u) : Cvx (m.μ u) := (congrArg IsConvex (m.eq u)).mpr (Line.isConvex_middle c)

theorem ample : Weak.ample H' u → Weak.ample H (m.μ u) := .imp fun _ => .imp_right fun c => show Cvx _ from (m.nef (.of c)).congr (by
  rw [map_sub, _root_.map_smul, show m.μ (Tests.Space.polar H') = Tests.Space.polar H from Subtype.ext ((m.eq _).trans m.polar)])

end Middle

namespace Shape

variable (S : Shape X H' V δ) (m : Middle H H') (N K : ℕ) (z : Deg H') (B : Set X.F) (𝓛 : Set (Deg H × X.F)) (y : ℝ → X.F)

open Classical in
noncomputable def order : Order X H := letI T := (plan (d + 1)).steps; letI units := (fun t => (m.μ (t • S.e), y t)) '' T
  { k := m.μ S.k, p := m.μ S.p, Z := m.μ S.Z, ample := m.ample S.ample, 𝒵 := {m.μ z}, taken, base := B, units
    first := (Finset.Iic (K + Values.margin d + 3) ×ˢ Finset.Icc (0 : ℤ) (N * N) ×ˢ insert 0 T ×ˢ ({0, S.q} ∪ T.image (· • S.e))).image fun (n, x, t, u) => m.μ ((n + x / N + t + 2 : ℝ) • S.k + u)
    letters := {x | ∃ l ∈ 𝓛, ∃ u ∈ insert (0, 1) units, ∃ c, Lies takenᶜ c ∧ x = (l.1 + u.1, emb X.k X.F c * ev (ev (ev (ev l.2))) * u.2)} }

variable {S m N K z B 𝓛 y} {𝓕 : ℝ → Filter X.line.F} {τ : Transport.Test H'} {ε θ θ' α s η : ℝ} {ω : ℝ → ℝ} {𝓢 : Set X.line.F} {φ : ℝ → J → X.line.F} {ψ : X.line.F →+* X.F}

local notation "𝐱" => coord X

set_option maxHeartbeats 600000 in
theorem orders [NeZero d] (D : Decide₂ 𝓕 S.p 0 S.q S.Z {z.1} τ ε θ α ω 𝓢 s) (big : X.line.IsBig H') (lt : θ < θ') (mem : θ' ∈ Icc 0 1) (T : PolarisedCircleProduct Y H H') (sub : IsSubst ψ) (θ0 : 0 ≤ θ)
    (first : ∃ c > (0 : ℝ), c • X.line.first ≤ H'.1) (small : 0 ≤ z.1 ∧ In 2⁻¹ S.k z) (slight : 2 * δ ≤ η * T.L) (units : ∀ t ∈ (plan (d + 1)).steps, y t ∈ monomials X (m.μ (t • S.e)))
    (words : ∀ t ∈ (plan (d + 1)).steps, ∀ j, φ t j ∈ monomials X.line (t • V) ∧ ∃ r g, (m.μ (t • (S.k - S.e)), g) ∈ 𝓛 ∧ ev g = g ∧ φ t j = 𝐱 r * X.toLine.change.hom g)
    (letters : ∀ f ∈ 𝓢, (∃ e σ q, Covers.IsRatio S.p θ S.q e (ground X.line.self f) σ q) ∧ ∃ r g, (m.μ S.q, g) ∈ 𝓛 ∧ f = 𝐱 r * X.toLine.change.hom g)
    (base : ∀ b : ℝ, 𝓕 b ≤ sections X.line ↑(b • S.Z) ∧ ∀ᶠ f in 𝓕 b, ev (ψ (ev (od f))) ∈ B ∩ {x | Lies takenᶜ x}) :
    Orders T (S.aim D big lt mem) ψ (S.order m N K z B 𝓛 y) φ (X.toLine.change.hom <| y ·) N K η := by
  obtain rfl := m.unique T
  have raise t i : X.toLine.change.hom (y t) ∈ monomials X.line ↑(t • S.e) := monomials_raise (units t i) fun x =>
    mul_le_mul_of_nonneg_left (sub_nonneg.1 ((zero_mul _).ge.trans (S.lean.2.1 x).1)) ((plan _).steps_mem t i).1.le
  have both t i j : φ t j * X.toLine.change.hom (y t) ∈ monomials X.line ↑(t • S.k) :=
    monomials_mul (words t i j).1 (raise t i) ((congrArg (t • · + _) S.rest).ge.trans (congrArg Subtype.val (show t • (S.k - S.e) + t • S.e = t • S.k by module)).le)
  have still t i : ev (y t) = y t := move_fixed (units t i).1 _
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨S.eff, ?_, first⟩, ⟨S.nef.2.2.2.1, S.bounded⟩, fun u i => ?_, fun w i => ?_,
    fun t i => ⟨move_fixed (raise t i).1 _, fun Y => ⟨monomials_central (raise t i), (raise t i).2 Y, fun j => (both t i j).2 Y⟩⟩, fun t i => ?_, ?_, ?_, base⟩
  · obtain ⟨c, pos, le⟩ := S.eff
    exact ⟨_, mul_pos (inv_pos.2 (stretch_pos d)) pos, (mul_smul ..).trans_le (smul_le_smul_of_nonneg_left le (inv_pos.2 (stretch_pos d)).le)⟩
  · refine ((S.isPlaced D big lt mem (L := 0) (lt_add_one _)).trim u i).imp_right (.imp_right fun _ x k n l t s => ?_)
    obtain ⟨v, o, b, c, rfl⟩ : ∃ v, (v = 0 ∨ v = S.q ∨ ∃ t ∈ (plan (d + 1)).steps, t • S.e = v) ∧ ∃ b ∈ Icc (0 : ℝ) 1, u = v + b • S.Z := by
      obtain rfl | ⟨a, i, h⟩ | ⟨t, i, rfl⟩ := i
      exacts [⟨0, .inl rfl, 0, by simp, by module⟩, ⟨a, (List.mem_pair.1 i).imp_right fun e => .inl (e.trans (zero_add _)), h⟩, ⟨_, .inr (.inr ⟨t, i, rfl⟩), 0, by simp, by module⟩]
    obtain ⟨⟨low, high⟩, j, rfl⟩ := k
    have N0 : (0 : ℝ) < N := one_pos.trans_le (low.trans high)
    simp only [zsmul_eq_mul, ← div_eq_mul_inv] at low high ⊢
    refine ⟨_, Finset.mem_image.2 ⟨(n, j, t, v), ?_, rfl⟩, b, c, by dsimp only [order, Middle.of]; rw [← _root_.map_smul, ← map_add, add_assoc (_ • S.k)]⟩
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_Iic.2 l, Finset.mem_Icc.2 ⟨mod_cast N0.le.trans ((one_le_div N0).1 low), mod_cast (div_le_iff₀ N0).1 high⟩, s, by simpa using o⟩
  · obtain rfl : w = z := Subtype.ext i
    have this : Weak.ample H' (1 • S.k + w) := by convert (Weak.ample H').add (S.ample.smul (inv_pos.2 two_pos)) small.2.1 using 1; module
    exact ⟨small.1, this, by simpa only [map_add, map_nsmul] using! (Middle.of T).ample this, rfl⟩
  · obtain ⟨pos, le⟩ := (plan _).steps_mem t i
    simp only [sub.old, still t i, true_and]
    refine ⟨(units t i).2, (div_le_iff₀ (by positivity)).2 (slight.trans' ?_), t, i, rfl⟩
    rw [abs_of_nonneg (breadth_nonneg (S.nef.1.smul pos.le))]
    exact (IsLean.breadth_le (u := t • S.e) (S.lean.2.1.smul pos.le)).trans (by nlinarith only [le, (plan (d + 1)).le, S.pos.2])
  · exact disjoint_left.2 (by rintro _ ⟨_, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩; simp)
  rintro _ _ (⟨rfl, f, i, rfl⟩ | ⟨t, i, rfl, j, rfl⟩)
  · obtain ⟨⟨⟨_, _, _, ratio⟩, r, g, has, e⟩, x, low, high⟩ := And.intro (letters f i) (exists_rat_btwn lt)
    obtain ⟨c, lies, eq⟩ := exists_const sub r
    refine ⟨⟨_, has, _, .inl rfl, c, lies, Prod.ext (add_zero _).symm (.trans ?_ ((eq _).trans (mul_one _).symm))⟩, x, ⟨θ0.trans low.le, high⟩, _,
      ratio_move (ratio_mono ratio (S.isAmple X.line.self).nef low.le) _⟩
    change ev (ψ (ev (ev f))) = _
    rw [e, map_mul ev, show ev (𝐱 r) = 𝐱 r from move_fixed (word_fixed (new_word r)) _, ← map_ev X.toLine.change.hom]
  obtain ⟨-, r, g, has, fix, e⟩ := words t i j
  obtain ⟨c, lies, eq⟩ := exists_const sub r
  refine ⟨⟨_, has, _, .inr ⟨t, i, rfl⟩, c, lies, Prod.ext ((congrArg T.mid (by module)).trans (map_add ..)) ?_⟩, 0,
    by rw [Rat.cast_zero]; exact ⟨⟨le_rfl, θ0.trans_lt lt⟩, _, _, _, monomials_ratio (both t i j)⟩⟩
  dsimp only
  rw [e, mul_assoc, ← map_mul X.toLine.change.hom, eq]; simp only [map_mul, fix, still t i, mul_assoc]

end Shape

end FormsAsCovers.Summit.Robustness.Degrees
