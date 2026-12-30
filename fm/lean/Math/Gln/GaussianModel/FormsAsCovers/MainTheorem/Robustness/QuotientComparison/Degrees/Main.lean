import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.CellOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LinePolarisation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Degrees

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set Link Prime.StrongRankDescent
open Grand.Limit (Divisors IsConvex)
open Transport (ground fixed IsAmple)
open Covers (Cvx In)
open Robustness.Exact (plan HasCorners)

variable {P₀ P κ J : Type} [Divisors P₀] [Divisors P] {d₀ d n : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {W : P → ℝ}

def corners (w : κ → X.E n) (t : ℚ≥0) (k : κ × Bool) : X.line.E n := (w k.1, cond k.2 t.1 (-t.1))

theorem hasCorners {w : κ → X.E n} (h : HasCorners w W) (t : ℚ≥0) : HasCorners (corners w t) fun x => W x.1 + (t.1 : ℝ) * |x.2| := by
  have t0 : (0 : ℝ) ≤ t.1 := mod_cast t.2
  have val x k : X.line.val n x (corners w t k) = X.val n x.1 (w k.1) + t.1 * cond k.2 x.2 (-x.2) := by
    change X.lineVal n x _ = _; obtain ⟨k, _ | _⟩ := k <;> simp [corners, mul_comm]
  refine ⟨Divisors.add_mem (X.toLine.isPull.convex h.1) (Divisors.smul_mem t0 Prime.Strong.convex_ends), fun x => ⟨?_, forall_mem_range.2 fun k => ?_⟩⟩
  · obtain ⟨k, e⟩ := (h.2 x.1).1
    obtain a | a := abs_choice x.2
    exacts [⟨(k, true), by simp [val, e, a]⟩, ⟨(k, false), by simp [val, e, a]⟩]
  rw [val]; dsimp only; gcongr; exacts [(h.2 x.1).2 ⟨_, rfl⟩, k.2.rec (neg_le_abs _) (le_abs_self _)]

theorem exists_words [Fintype κ] {w : κ → X.E n} (h : HasCorners w W) {φ : ℚ≥0 → ℝ → J → X.line.F} (k : Exact.AreWords (corners w) φ) : ∃ g : ℝ → J → X.F, ∀ t ∈ (plan (d + 1)).steps, ∀ j,
    g t j ∈ monomials X (t • W) ∧ ∀ i, ∃ r, φ i t j = coord X r * X.toLine.change.hom (g t j) := by
  choose! c pos sum e using k
  refine ⟨fun t j => (X.chart n).x (∑ k, c t j k • w k.1), fun t m j => ⟨⟨fun _ => (X.chart n).smul_x .., fun Y => Products.Lat.unit_mem Y fun p => ?_⟩, fun i =>
    ⟨(∑ k, c t j k • ((w k.1, cond k.2 i.1 (-i.1)) : X.E n × ℚ)).2, (e t m j i).trans
      (congrArg (fun a => coord X _ * X.toLine.change.hom ((X.chart n).x a)) (Prod.fst_sum (f := fun k => c t j k • ((w k.1, cond k.2 i.1 (-i.1)) : X.E n × ℚ))))⟩⟩⟩
  refine le_of_le_of_eq ?_ (congrArg (· * W p) (sum t m j))
  rw [map_sum, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => (map_rat_smul ..).trans_le (mul_le_mul_of_nonneg_left ((h.2 p).2 ⟨_, rfl⟩) (mod_cast pos t m j k))

theorem exists_shape {w q u Z E : Deg H'} {c σ : ℝ} {t : ℚ} {R N : ℕ} (ends : E.1 = (|·.2|)) (am : IsAmple (X.line.self.all.rich H') u) (eff : ∃ c > (0 : ℝ), c • H'.1 ≤ (w + u).1)
    (lean : IsLean w.1 0 0 ∧ IsLean q.1 0 0 ∧ IsLean u.1 0 c ∧ IsLean Z.1 t σ) (convex : Cvx q ∧ Cvx ((stretch d)⁻¹ • w - q) ∧ Cvx (Z - (t : ℝ) • E))
    (bounded : ∃ C > (0 : ℝ), Z.1 ∈ Icc 0 (C • H'.1)) (pos : 0 < (t : ℝ) ∧ 0 ≤ c ∧ 0 ≤ σ ∧ 0 < N) (large : stretch d ≤ R) :
    ∃ S : Shape X H' (w + ((R * N * t : ℚ) : ℝ) • E).1 (c + R * N * σ), S.k = w + u + (R * N : ℝ) • Z ∧ S.e = u + (R * N : ℝ) • (Z - (t : ℝ) • E) ∧ S.q = q ∧ S.Z = (N : ℝ) • Z ∧ S.t = R * N * t := by
  obtain ⟨⟨t0, c0, σ0, N0⟩, ⟨lw, lq, lu, lZ⟩, ⟨cq, rest, cut⟩, C, C0, Z0, le⟩ := And.intro pos (And.intro lean (And.intro convex bounded))
  have s0 := stretch_pos d; have R1 := (one_le_stretch d).trans large
  have RN : (0 : ℝ) ≤ R * N := by positivity
  have cE : Cvx E := (congrArg IsConvex ends).mpr Prime.Strong.convex_ends
  have cZ : Cvx Z := (cut.add (cE.smul t0.le)).congr
  have cw : Cvx w := ((rest.add cq).smul s0.le).congr (by rw [sub_add_cancel, smul_inv_smul₀ s0.ne'])
  have cu : Cvx u := am.nef
  refine ⟨{ k := w + u + (R * N : ℝ) • Z, q, Z := (N : ℝ) • Z, e := u + (R * N : ℝ) • (Z - (t : ℝ) • E), t := R * N * t, pos := by push_cast; constructor <;> positivity
            ample := show Weak.ample H' _ by convert (Weak.ample H').add (v := w + (R * N : ℝ) • Z) am (cw.add (cZ.smul RN)) using 1; module
            rest := congrArg Subtype.val (by push_cast; module)
            nef := ⟨cu.add (cut.smul RN), (cw.add (cE.smul (mul_nonneg RN t0.le))).congr, cq, cZ.smul N.cast_nonneg,
              ((rest.add (cu.smul (inv_pos.2 s0).le)).add (cZ.smul (mul_nonneg (sub_nonneg.2 ((one_le_div s0).2 large)) N.cast_nonneg))).congr⟩
            lean := ⟨((lw.add lu).add (lZ.smul RN)).mono (by simp) (by simp), ?_, lq, _, by positivity, (lZ.smul N.cast_nonneg).mono le_rfl ?_⟩
            cut := ?_
            eff := eff.imp fun _ => .imp_right (le_add_of_le_of_nonneg · (smul_nonneg RN Z0))
            bounded := ⟨N * C, by positivity, smul_nonneg N.cast_nonneg Z0, (smul_le_smul_of_nonneg_left le N.cast_nonneg).trans (mul_smul ..).ge⟩ }, rfl, rfl, rfl, rfl, rfl⟩
  · have : IsLean (Z - (t : ℝ) • E).1 0 σ := fun x => by obtain ⟨_, _⟩ := lZ x; constructor <;> simp [ends] <;> linarith
    exact (lu.add (this.smul RN)).mono (by simp) (by simp)
  · nlinarith only [c0, mul_nonneg (sub_nonneg.2 R1) (mul_nonneg N.cast_nonneg σ0)]
  exact (congrArg IsConvex (funext fun x => by simp [ends]; ring)).mp ((cw.add cu).add (cut.smul RN))

theorem ratio_of_isSubst {Y : X.Over} (T : PolarisedCircleProduct Y H H') {ψ} (sub : IsSubst (X := X) ψ) {p u e : Deg H'} {θ r g σ q}
    (h : Covers.IsRatio p θ u e (ground X.line.self (coord X r * X.toLine.change.hom g)) σ q) : ∃ σ q, Covers.IsRatio (T.mid p) θ (T.mid u) (T.mid e) (ground X.self (ev g)) σ q := by
  obtain ⟨⟨σ, q, h⟩, c, eq : ψ (coord X _) = _⟩ := And.intro (sub.ratio T h) (sub.new (-r))
  have const : X.self.fn (X.self.const fun _ => UltraPower.diag late (od c)) = ground X.self (ψ (coord X (-r))) :=
    congrArg X.self.fn (funext fun _ => (emb_mk _).trans (congrArg (UltraPower.diag late) ((map_oddEmbedding ..).trans eq.symm)))
  refine ⟨σ, _, h.1, h.2, h.den, X.self.sec_le (zero_add _).le (X.self.all.mul (X.self.const_mem_sec fun _ => UltraPower.diag late (od c)) h.num), h.rank, ?_⟩
  rw [show ev g = ψ (coord X (-r)) * ψ (coord X r * X.toLine.change.hom g) by rw [← map_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul, sub.old],
    map_mul (ground _), map_mul X.self.fn, const, mul_assoc, ← mul_sub]
  exact (rank_mul_le_right ..).trans h.near

variable {ρ : P → P₀} (f : X₀.Hom X (· ∘ ρ))

structure HasBase (F : Factor X₀.line) (B : Subring X.F) : Prop where
  sub : Diagonal.True.IsSub B
  const (c : X.k) : emb X.k X.F c ∈ B
  copy (g : 𝔖) : ∀ x ∈ B, g • x ∈ B
  old : ∃ 𝓐, MapsTo f.change.hom 𝓐 B ∧ F.base ⊆ Diagonal.True.field (X₀.toLine.change.hom '' 𝓐 ∪ range (coord X₀))

def Decided {H₀ : (convex (P₀ × ℝ)).Convex} (F : Factor X₀.line) {I} (S : Scale I H₀) (u Q Z : Deg H₀) (J : ℕ) (𝓣 : Finset ℚ) (K δ θ α s : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∃ (t : Fin J → ℚ × ℚ) (g : Fin J → X₀.line.F), letI p (N : ℝ) := K • (Q + u + N • Z)
    (∀ k, t k ∈ 𝓣 ×ˢ 𝓣 ∧ g k ∈ F.letters ∧ ∃ N e σ q, Covers.IsRatio (p N) θ (((t k).2 - (t k).1 : ℝ) • K • Q) e (ground X₀.line.self (g k)) σ q) ∧
    ∀ᶠ i in S.l, letI Z := K • S.N i • Z; Decide (fun e => F.near (e • Z.1)) (p (S.N i)) (K • Q) Z (S.𝒵 i) (S.t i) δ θ α ω 𝓣 t g s

set_option maxHeartbeats 800000 in
theorem exists_withLetters (le : d₀ ≤ d) (J : ℕ) {𝓣 : Finset ℚ} {U : P₀ × ℝ → ℝ} {O q} (unit : ∀ t ∈ 𝓣, (t : ℝ) ∈ Icc 0 1)
    (poly : ∀ t ∈ 𝓣, IsPoly X.line ((t : ℝ) • U ∘ Prod.map ρ id + O) ∧ IsPoly X.line (q - ((t : ℝ) • U ∘ Prod.map ρ id + O))) :
    ∃ C > (0 : ℝ), ∃ (κ : Type) (_ : Finite κ), ∀ {H₀ : (convex (P₀ × ℝ)).Convex} {H'} (dom : H₀.1 ∘ Prod.map ρ id ∈ Deg H') {F B I} {𝒮 : Scale I H₀} {u Q Z : Deg H₀} {o : Deg H'} {K δ θ α s ω},
    letI π := f.line.isPull.deg dom
    Decided F 𝒮 u Q Z J 𝓣 K (C * δ) θ α s (Covers.modulus (d₀ + 1) ω 1) → HasBase f F B → F.letters ⊆ range X₀.toLine.change.hom → (K • Q).1 = U ∧ o.1 = O →
    0 < K ∧ s ≤ 1 ∧ 0 ≤ δ ∧ θ ∈ Ioc 0 1 ∧ 10 * ω θ ≤ δ ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) → IsAmple (X₀.line.self.all.rich H₀) u ∧ Cvx Q ∧ Cvx Z → LinearIndependent ℝ ![π Q, π Z] →
    ∃ a : κ → X.F, ∀ᶠ i in 𝒮.l, ∀ {V σ} (S : Shape X H' V σ), S.q.1 = q → S.Z = π (K • 𝒮.N i • Z) → Cvx (S.p - (2 * (d₀ + 2) : ℝ) • π (K • (Q + u + 𝒮.N i • Z))) → In 1 S.p o →
      (∀ z ∈ 𝒮.𝒵 i, 0 ≤ z) → ∃ (𝓕 : _) (g : κ → _), Decide₂ 𝓕 S.p 0 S.q S.Z ((· ∘ Prod.map ρ id) '' 𝒮.𝒵 i) (𝒮.t i ∘ₗ .funLeft ℝ ℝ (π · + o)) δ θ α ω (range g) s ∧
        (∀ k, (∃ e σ q, Covers.IsRatio S.p θ S.q e (ground X.line.self (g k)) σ q) ∧ ∃ r, g k = coord X r * X.toLine.change.hom (a k)) ∧
        ∀ ψ, IsSubst (X := X) ψ → ∀ b : ℝ, 𝓕 b ≤ sections X.line ↑(b • S.Z) ∧ ∀ᶠ f in 𝓕 b, ev (ψ (ev (od f))) ∈ (B : Set X.F) ∩ {x | Lies takenᶜ x} := by
  obtain ⟨C, C0, κ, _, φ, mem, main⟩ := exists_decide₂ (Nat.succ_le_succ le) f.line unit poly
  refine ⟨C, C0, 𝓣 × κ ⊕ Fin J × κ, inferInstance, ?_⟩
  rintro H₀ H' dom F B I 𝒮 u Q Z o K δ θ α s ω ⟨t, g, each, decide⟩ base old ⟨rfl, rfl⟩ ⟨K0, s1, δ0, θ0, small, lim⟩ ⟨am, cQ, cZ⟩ free
  choose grid has N e σ β ratio using each
  let t' k : 𝓣 × 𝓣 := (⟨_, (Finset.mem_product.1 (grid k)).1⟩, ⟨_, (Finset.mem_product.1 (grid k)).2⟩)
  let G := Sum.elim (fun k : 𝓣 × κ => φ k.1 k.1 k.2) fun k : Fin J × κ => φ (t' k.1).1 (t' k.1).2 k.2 * f.line.change.hom (g k.1)
  have : ∀ k, ∃ a r, G k = coord X r * X.toLine.change.hom a := by
    rintro (k | k)
    · exact let ⟨r, y, _, e⟩ := word_split (mem k.1 k.1 k.2).2; ⟨y, r, e⟩
    obtain ⟨⟨r, y, -, e⟩, x, eq⟩ := And.intro (word_split (mem (t' k.1).1 (t' k.1).2 k.2).2) (old (has k.1))
    exact ⟨y * f.change.hom x, r, by rw [map_mul, ← mul_assoc]; exact congrArg₂ (· * ·) e (eq ▸ (Line.rational X₀.k X₀.F ℚ).lift_hom_emb _ f.change x)⟩
  choose a split using this
  refine ⟨a, ?_⟩
  filter_upwards [decide, 𝒮.top.eventually_gt_atTop 0, eventually_all.2 (𝒮.top.eventually_ge_atTop <| N ·)] with i D N0 late V _ S eq eZ fits io pos
  subst eq
  have up {a} (c : Cvx a) : Cvx (f.line.isPull.deg dom a) := f.line.isPull.convex c
  have ample : IsAmple (X₀.line.self.all.rich H₀) (K • (Q + u + 𝒮.N i • Z)) := add_comm u Q ▸ ((am.add cQ).add (cZ.smul N0.le)).smul K0
  have cp : Cvx S.p := (S.isAmple X.line.self).nef
  replace main := main dom (t := t') (s := g) (p' := S.p) (g := 0) (q := S.q) (o := o) D s1 ⟨rfl, rfl, rfl⟩ (by
    simp only [_root_.map_smul, smul_smul]; exact (LinearIndependent.pair_smul_smul_iff K0.ne'.isUnit (mul_pos K0 N0).ne'.isUnit).2 free) ⟨δ0, θ0, small, lim, pos⟩
    ⟨ample, cQ.smul K0.le, (cZ.smul N0.le).smul K0.le, ((Cvx.of (a := u) am.nef).smul K0.le).congr⟩
    ⟨S.isAmple _, fits.congr, S.nef.2.2.1, (S.nef.2.2.2.2.add S.nef.2.2.2.1).congr (sub_add_cancel ..), io, .of .zero cp.congr⟩
  rw [zero_add, ← eZ, ← Sum.elim_range] at main
  have near (b : ℝ) (z : 0 ≤ b) : (F.near (b • (K • 𝒮.N i • Z).1)).map f.line.change.hom ≤ sections X.line ↑(b • S.Z) :=
    eZ ▸ (tendsto_pulled f.line (((cZ.smul N0.le).smul K0.le).smul z)).mono_left inf_le_left
  refine ⟨fun b => (F.near (b • (K • 𝒮.N i • Z).1)).map f.line.change.hom ⊓ sections X.line ↑(b • S.Z), G, fun Y E R _ _ apart fine tied => main apart fine fun a m =>
    ⟨(tied a m).1, fun b x b' y l => by simpa only [inf_of_le_left (near _ (sub_nonneg.2 l))] using (tied a m).2 b x b' y l⟩, fun k => ⟨?_, split k⟩, fun ψ sub b => ⟨inf_le_right, ?_⟩⟩
  · obtain k | k := k
    · exact ⟨_, _, _, ratio_mono (monomials_ratio (u := S.q) (x := φ k.1 k.1 k.2) (by simpa using (mem k.1 k.1 k.2).1)) cp θ0.1.le⟩
    refine ratio_pulled f.line dom (ratio k.1) θ0.1.le ?_ (mem (t' k.1).1 (t' k.1).2 k.2).1
    exact ((fits.add ((up (.of (a := K • (Q + u + 𝒮.N i • Z)) ample.nef)).smul (2 * d₀ + 3).cast_nonneg)).add (((up cZ).smul (sub_nonneg.2 (late k.1))).smul K0.le)).congr
      (by simp only [map_add, _root_.map_smul]; module)
  obtain ⟨𝓐, maps, inside⟩ := base.old
  exact mem_inf_of_left (mem_map.2 (mem_inf_of_right fun x m => base_mem sub f base.sub base.const base.copy maps (inside m)))

end FormsAsCovers.Summit.Robustness.Degrees
