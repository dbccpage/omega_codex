import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TermQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.PieceTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.RoundPoles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Yoneda
local notation "Cvx" => Grand.Limit.IsConvex
variable {P F : Type} [Limit.Divisors P] {d n s m : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {𝓑 : ∀ k, Submodule ℚ (X.E k)} {o h Z : Deg H}

theorem Inner.IsLean.kills {R : Inner Y H A} (lean : R.IsLean 𝓑) {splits} {π : R.Poles splits} {z W Φ g u : Deg H} {y v β Ω} (suit : Sites.Suits z W Φ y π β)
    (fading : Generic.HasNarrowDenominators X z.1 Ω) (large : ∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) (pole : π.Mem u v) (dom : Cvx (u + g).1) (pos : 0 ≤ g.1) {l : ℕ}
    (le : ∀ p ∈ Ω, (β * (m + 1) : ℕ) * W.1 p ≤ g.1 p + l * z.1 p) (c) ⦃a b : Deg H⦄ (ca : Cvx a.1) (cb : Cvx b.1) (t) (mem : t ∈ Y.all.sec ↑(b - a - g)) :
    R.on c m a b (fun _ => t) = 0 := by
  refine Mx.rk_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε ε0 => ?_) (Mx.rk_nonneg _))
  obtain ⟨θ, thick, θ0 : 0 < θ⟩ := ((lean.thick c b ε ε0).and self_mem_nhdsWithin).exists
  have kills := @suit.kills c m
  generalize β * (m + 1) = n at le kills
  obtain ⟨δ, δ0, large⟩ := large
  obtain ⟨k, eff⟩ := fading (n • W - (g + l • z)).1⁺ (Tests.Space.sup_div (Strong.div_of_deg _) (zero_mem _)) (fun p i => posPart_eq_zero.2 (by simpa using le p i)) _ (mul_pos θ0 δ0)
  obtain ⟨T, -, few, on⟩ := (Nominal.lies t).exists_countable
  obtain ⟨τ, unit, broad, off⟩ := Term.exists_broad (Y := Y) eff few
  have pow {u y} (i : π.Mem u y) (k : ℕ) : π.Mem (k • u) (y ^ k) := by induction k with | zero => simpa using π.one | succ k x => rw [succ_nsmul, pow_succ']; exact π.mul x i
  have first := pow suit.pole.1 n
  have rest := π.mul pole first
  have all := π.mul (pow suit.unit.1 (l + k)) (π.mul first rest)
  rw [one_pow, mul_one] at all
  let e := θ • Tests.Space.polar H
  have ce : Cvx e.1 := Limit.Divisors.smul_mem θ0.le H.2
  have less := (mul_smul θ δ _).trans_le (smul_le_smul_of_nonneg_left large θ0.le)
  have narrow : τ ∈ Y.all.sec ↑(b + e - b) := Robustness.Link.Wide.Cone.up (one_mul τ ▸ broad.mem ce ((zero_add _).trans_le ((sub_le_self _ (posPart_nonneg _)).trans less)) (Y.all.one le_rfl)) b
  have own : t ∈ Y.all.sec ↑(b - a) := Y.sec_le (sub_le_self _ pos) mem
  let C := R.bare splits c m
  have cw : Cvx (a + n • Φ + n • W).1 := by rw [add_assoc, ← smul_add]; exact ca.add ((convex P).Convex.nsmul_mem suit.dom.1 n)
  have last : t * ((y ^ n * v).1 * τ) ∈ Y.all.sec ↑(b + e + ((l + k) • z + (n • Φ + (u + n • Φ))) - (a + n • Φ + n • W)) := by
    refine Y.sec_le (fun p => ?_) (Y.all.mul mem (broad.mem ((ce.add (dom.add ((convex P).Convex.nsmul_mem suit.dom.2 n))).add (π.isConvex (pow suit.unit.1 (l + k))))
      (fun p => ?_) (π.sec rest)))
    · simp; linarith only
    have x := (sub_le_sub_right (le_posPart (n • W - (g + l • z)).1) (k • z.1)).trans (le_posPart _) p
    generalize ((n • W - (g + l • z)).1⁺ - k • z.1)⁺ = F at x ⊢
    have above := less p
    simp [e, show (Tests.Space.polar H).1 = H.1 from rfl] at x above ⊢; linarith only [x, above]
  have top := Poles.joins all (a := b + e) (cb.add ce)
  have start := Poles.joins first ca
  have one : 1 ∈ Y.all.sec ↑(a + n • Φ + n • W - (a + n • Φ)) := Robustness.Link.Wide.Cone.up (g := n • W) (Y.all.one (nsmul_nonneg suit.nonneg n)) _
  have zero := C.mul ca cw top.2 (Y.all.mul_mem_sub (start.3 0) one) last
  rw [← C.mul ca start.2 cw (start.3 0) one, show C.act (a + n • Φ) (a + n • Φ + n • W) 1 = 0 from kills start.2 cw, Matrix.zero_mul, Matrix.mul_zero, one_mul,
    show t * ((y ^ n * v).1 * τ) * (y ^ n).1 = (y ^ n * v * y ^ n).1 * (τ * t) by
      rw [← mul_assoc t, Subring.mem_center_iff.1 (y ^ n * v).2 t, Subring.mem_center_iff.1 (y ^ n).2, mul_comm (y ^ n * v), ← (Language.Thick.commute_tower Y.tower on off).eq]; simp only [Subring.coe_mul, mul_assoc]] at zero
  have x := (C.rk_mul ca top.1 (Y.all.mul_mem_sub own narrow) top.2 (top.3 0)).2.2
  rw [← zero, Mx.rk_zero] at x
  obtain ⟨V, loc, inv, -⟩ := π.inv all top.1
  have full : C.dim (b + e) ≤ Mx.rk (C.act (b + e) (b + e + ((l + k) • z + (n • Φ + (u + n • Φ)))) (y ^ n * v * y ^ n).1) :=
    (congrArg Mx.rk ((splits.mat_mul c m (loc · · |>.1) (R.isLocal top)).symm.trans (congrArg _ inv))).ge.trans (Mx.rk_mul_le_right ..)
  have near : C.dim b + C.dim (b + e) - 2 * Mx.rk (C.act b (b + e) τ) ≤ ε := by
    rw [show C.dim b = _ from lean.size c m cb, show C.dim (b + e) = _ from lean.size c m top.1]
    exact thick m b _ (fun _ => τ) (.inl rfl) rfl ⟨cb, top.1, fun _ => narrow⟩ ((Pi.isUnit_iff.2 fun _ => unit).map Y.seq)
  change Mx.rk (C.act a b t) ≤ ε
  linarith only [x, full, near, (C.rk_mul ca cb own top.1 narrow).2.2, (C.rk_le cb top.1 narrow).2]

namespace Term.RegularPieceModule.AdaptedRay
variable [OpField F] [NeZero d] [NeZero n] [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F} {T : NearSectionPair H 𝕊} {N : Sites T A} {M : Y.Mod H} {K : Products.GradedSubmodules M} {ω : Windows}
  {V : Piece N K ω o h s} {j : Y.C →ₒ B.E} {Λ : RegularPieceModule V j} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (a : Λ.AdaptedRay n) (c : B.Cell tripleUltrafilter)
  (lean : Λ.inner.IsLean 𝓑)
include c lean

theorem mem_degrees {p : V.inner.Poles N.splits} (poles : ∀ {u y}, (Λ.inner.allPoles N.splits).Mem u y → IsUnit y.1 → (∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u)) → p.Mem u y)
    (on : Robustness.Link.Wide.OnBase 𝓑 Z) (cZ : Cvx Z.1) {k : ℕ} (le : Z.1 ≤ k • a.Θ.Φ.1) : Z ∈ (p.under (.root Y)).degrees := by
  obtain ⟨y, ⟨unit, mem⟩, pole⟩ := Sites.exists_root c lean on cZ .zero
  rw [zero_add] at mem pole
  obtain ⟨r, eff⟩ := a.suit.base
  have many (k : ℕ) : X.Effective (k • (r • T.deg 1 - a.Θ.Φ).1) := by induction k with | zero => exact .of_nonneg (by simp) | succ k x => rw [succ_nsmul]; exact x.add eff
  refine ⟨y, mem, _, poles pole ((unit.map (rooted Y)).map (Subring.subtype _)) ⟨k * r, (many k).mono ?_⟩, rfl⟩
  rw [show ((↑(k * r), ↑(k * r)) : ℝ × ℝ) = k • r • 1 by simp [Prod.ext_iff], map_nsmul, map_nsmul]
  exact (smul_sub ..).trans_le (sub_le_sub_left le _)

theorem hasBase {g : Deg H} (cv : Cvx g.1) {𝓩 : Set (Deg H)} {k : ℕ} (each : ∀ Z ∈ 𝓩, Robustness.Link.Wide.OnBase 𝓑 Z ∧ Cvx Z.1 ∧ 0 ≤ Z.1 ∧ Z.1 ≤ k • a.Θ.Φ.1) :
    ((Λ.inner.under (.root Y)).twist cv).HasBase N.splits (j.comp (CompatibleModelChange.root Y).j) 𝓩 := by
  have suit := a.suit.suits Λ.regular c a.pole
  obtain ⟨sound, _, s⟩ := Inner.IsReady.twist_both suit cv
  obtain ⟨π, same⟩ : ∃ π : (Λ.inner.twist cv).Poles N.splits, π.Mem = (Λ.inner.allPoles N.splits).Mem := letI p := Λ.inner.allPoles N.splits
    ⟨⟨p.Mem, p.one, p.mul, p.isConvex, p.sec, fun {a u _} k l => by have := p.inv (a := a + g) k (l.add cv); rw [add_right_comm] at this; exact this⟩, rfl⟩
  replace sound := sound (f := j) ⟨Λ.bed.big, Λ.bed.thick, Λ.based, 1, zero_le_one, fun a k => by
    rw [one_mul, Inner.length, Sites.rk_one Λ.R k]; exact (Nat.cast_le.2 (Λ.bed.few k)).trans (Nat.ceil_lt_add_one (Mx.rk_nonneg _)).le⟩
  refine ⟨Y, Λ.inner.twist cv, _, _, _, rooted Y a.Θ.y, π, _, { s with pole := same ▸ suit.pole, unit := same ▸ suit.unit, rest := same ▸ suit.rest },
    (sound.source N.splits).under (.root Y) sound.based.mem, fun _ => congrArg Mx.rk (Λ.inner.under_one _), fun b v p q => ?_, fun x z => ?_, k, fun Z i => ⟨fun x z => ?_, (each Z i).2.2⟩⟩
  · exact (Inner.rk_mono Λ.regular (a := b + g) (p.add cv) q).trans (congrArg Λ.inner.length (add_right_comm ..)).le
  · obtain ⟨_, -, rest⟩ := a.suit.rest ⟨c⟩ x z
    rw [same, ← sub_add_cancel a.Θ.Φ a.Θ.z, smul_add]; exact ⟨_, Inner.Poles.mul _ rest ((a.suit.unit.1.smul z).mem c)⟩
  exact same ▸ Sites.exists_pole c Λ.R lean ((each Z i).1.smul z) (Limit.Divisors.smul_mem z (each Z i).2.1)

theorem kills {Ω} (fading : Generic.HasNarrowDenominators X a.Θ.z.1 Ω) (large : ∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) (on : Robustness.Link.Wide.OnBase 𝓑 Z) (cZ : Cvx Z.1) {g : Deg H} (dom : Cvx (Z + g).1) (pos : 0 ≤ g.1)
    {l : ℝ} (le : ∀ p ∈ Ω, (a.Θ.β * (m + 1) : ℕ) * a.Θ.W.1 p ≤ g.1 p + l * a.Θ.z.1 p) ⦃b e : Deg H⦄ (p : Cvx b.1) (q : Cvx e.1) (t) (mem : t ∈ X.self.all.sec ↑(e - b - g)) :
    (Λ.inner.under (.root Y)).on c m b e (fun _ => t) = 0 :=
  lean.kills (a.suit.suits Λ.regular c a.pole) fading large (Sites.exists_pole c Λ.R lean on cZ).choose_spec dom pos
    (fun x i => (le x i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.le_ceil l) (a.Θ.le.1 x)))) c p q _ (Diagonal.PartialClassEmbedding.ground_mem Y mem)
end Term.RegularPieceModule.AdaptedRay

end FormsAsCovers.Summit.Prime
