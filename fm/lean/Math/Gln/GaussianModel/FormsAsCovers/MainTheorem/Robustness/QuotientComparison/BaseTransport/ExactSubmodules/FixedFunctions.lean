import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.CellLinearity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.UniformModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.SitePlacement

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)
open Free (act act_act)
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P : Type} [OpField F] [Divisors P] {d k l : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b o u v w : Deg H} {M : Y.Mod H} {ε δ η : ℝ}
local notation "𝐡" => Tests.Space.polar H

variable (M w a) in
def IsSlender : Prop := ∀ ε > 0, ∃ θ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ j : ℕ, ∀ (i : ℕ) ⦃b c⦄, a + ((j + 1) * i) • w = c → b + (θ • 𝐡 + i • w) = c → ∀ s ∈ Y.all.sec ↑(c - b),
  1 - δ ≤ ‖Y.fn s‖ → Rk ⊤ (Over.mul M b c s).hom.range ≤ .ofReal (ε * ((j + 1) * i + 1) ^ 2)

theorem IsSlender.mono {N : Y.Mod H} (h : IsSlender a w M) (l : ∀ a b s, Rk ⊤ (Over.mul N a b s).hom.range ≤ Rk ⊤ (Over.mul M a b s).hom.range) : IsSlender a w N := fun ε z =>
  let ⟨θ, p, δ, q, j, k⟩ := h ε z; ⟨θ, p, δ, q, j, fun i _ _ x y s m r => (l ..).trans (k i x y s m r)⟩

set_option maxHeartbeats 800000 in
theorem isSlender [NeZero d] (hu : Generic.IsPencil Y u) (hv : Generic.IsPencil Y v) {E : Y.Sheaf H} (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (big : X.IsBig H)
    (eff : 0 ≤ (u + v).1) (flat : Generic.IsPencil Y.flat u ∧ Generic.IsPencil Y.flat v) (am : Weak.ample H (a - (u + v))) : IsSlender a (u + v) E.M := fun ε z => by
  have cw : Cvx (u + v).1 := hu.1.add hv.1
  have cv {x : ℝ} (p : 0 ≤ x) (n : ℕ) : Cvx (x • 𝐡 + n • (u + v)).1 := Divisors.add_mem (Divisors.smul_mem p H.2) ((convex P).Convex.nsmul_mem cw n)
  obtain ⟨ζ, thin, low, ζ0 : 0 < ζ⟩ := ((eventually_close (e := a) tidy (sub_add_cancel a (u + v) ▸ (Weak.isConvex_of_ample am).add cw) (show 0 < ε / 8 by positivity)).and
    (((Weak.ample H).down am).and self_mem_nhdsWithin)).exists
  obtain ⟨a, rfl⟩ : ∃ o, o + ζ • 𝐡 = a := ⟨_, sub_add_cancel ..⟩
  replace thin := thin a _ (.inr rfl) rfl
  replace low : Cvx (a - (u + v)).1 := by rw [Over.lower, sub_right_comm, add_sub_cancel_right] at low; exact Weak.isConvex_of_ample low
  have m0 := dim_nonneg (M := E.M) (a := a); have m1 := dim_nonneg (M := E.M) (a := a + ζ • 𝐡)
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (dim E.M a + dim E.M (a + ζ • 𝐡))
  have vol : 0 < X.vol (ζ • 𝐡).1 := (big.smul ζ0).3
  obtain ⟨j, small⟩ := (((((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d).const_sub 1).mul_const (X.vol ↑(ζ • 𝐡 + (u + v)))).eventually_le_const
    (u := η * (X.vol (ζ • 𝐡).1 * η)) (by simp only [one_pow, sub_self, zero_mul]; positivity)).exists
  obtain ⟨θ, θ0, eq⟩ : ∃ θ > 0, (j + 1) * θ = ζ := ⟨ζ / (j + 1), by positivity, by field_simp⟩
  obtain ⟨δ, δ0, few⟩ := exists_pos_mul_lt (half_pos z) (dim E.M (a + (j * θ) • 𝐡))
  refine ⟨θ, θ0, δ, δ0, j, fun i b c x y s mem large => ?_⟩
  obtain rfl : b = a + ((j * θ) • 𝐡 + (j * i) • (u + v)) := by rw [eq_sub_of_add_eq y, ← x, ← eq]; module
  have unit : Kernels E.M (a + ((j * θ) • 𝐡 + (j * i) • (u + v))) (θ • 𝐡 + i • (u + v))
      (ε / 2 * ((j + 1) * i + 1) ^ 2 + dim E.M (a + ((j * θ) • 𝐡 + (j * i) • (u + v))) - dim E.M c) := fun s m unit => by
    rw [y]; obtain rfl := (add_assoc ..).symm.trans x
    have reach := hu.reach_sq (a := a + ζ • 𝐡) hv E.regular (add_sub_right_comm a .. ▸ low.add (big.smul ζ0).1) ((j + 1) * i)
    rw [add_assoc] at reach
    have := reach.coker_le (s := s) (k := η * ((j + 1) * i + 1) ^ 2) (big.smul ζ0).1 (cv (x := j * θ) (by positivity) (j * i)) (cv ζ0.le _) vol η0 (by positivity) (by positivity) thin
      (by rwa [eq_sub_of_add_eq' y, add_sub_add_left_eq_sub] at m) unit (by
        rw [show (j * θ) • 𝐡 + (j * i) • (u + v) = (j / (j + 1) : ℝ) • (ζ • 𝐡 + ((j + 1) * i) • (u + v)) by rw [← eq]; match_scalars <;> field_simp, Submodule.coe_smul (j / _ : ℝ),
          X.vol_smul (cv ζ0.le _) (by positivity)]
        have := mul_le_mul_of_nonneg_left (Generic.vol_le_sq eff flat (b := ζ • 𝐡) (big.smul ζ0).1 ((j + 1) * i))
          (sub_nonneg.2 (pow_le_one₀ (a := (j / (j + 1) : ℝ)) (n := d) (by positivity) ((div_le_one j.cast_add_one_pos).2 (by simp))))
        rw [Nat.cast_mul, Nat.cast_succ] at this
        linarith only [this, mul_le_mul_of_nonneg_right small (sq_nonneg ((j + 1) * i + 1 : ℝ))])
    rw [Generic.coker_eq (E.finite _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    push_cast at this
    linarith only [this, mul_le_mul_of_nonneg_right tiny.le (sq_nonneg ((j + 1) * i + 1 : ℝ))]
  replace unit := unit.le (E.plain.isOver _) (cv θ0.le i) (s := s) (by rwa [eq_sub_of_add_eq' y])
  have size := (hu.reach_sq (a := a + (j * θ) • 𝐡) hv E.regular (add_sub_right_comm a .. ▸ low.add (Divisors.smul_mem (by positivity) H.2)) (j * i)).dim_le (E.finite _)
  rw [add_assoc] at size; rw [y] at unit; push_cast at size
  replace size := size.trans (mul_le_mul_of_nonneg_right (show _ ≤ ((j + 1) * i + 1 : ℝ) ^ 2 by gcongr; simp) dim_nonneg)
  rw [Generic.coker_eq (E.finite _)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith only [unit, mul_le_mul_of_nonneg_left large (dim_nonneg (M := E.M) (a := a + ((j * θ) • 𝐡 + (j * i) • (u + v)))),
    mul_le_mul_of_nonneg_left size δ0.le, mul_le_mul_of_nonneg_right few.le (sq_nonneg ((j + 1) * i + 1 : ℝ))]

theorem exists_killer {D U : P → ℝ} (c : Cvx D) (u : X.IsBig U) (z : 0 < δ) (pos : 0 < η) (vol : X.vol (D + U + U) * η ≤ X.vol U * (δ / 2)) {y} (m : y ∈ Y.wideSec D)
    (small : ‖y‖ ≤ η / 2) : ∃ σ : _ → Y.Ring, (∀ q, σ q ∈ Y.all.sec (U + U) ∧ 1 - δ ≤ ‖Y.fn (σ q)‖) ∧ y * Y.seq σ = 0 := by
  obtain ⟨y, rfl, t⟩ := (mem_wideSec c).1 m
  obtain ⟨σ, k, null⟩ := exists_slow' (fun _ σ => σ ∈ Y.all.sec (U + U) ∧ 1 - δ ≤ ‖Y.fn σ‖) (fun q σ => ‖y q * Y.fn σ‖)
    (fun _ => let ⟨σ, m, i, _⟩ := Free.exists_scalar Y (u.1.add u.1); ⟨σ, m, by linarith [isUnit_iff_rank.1 (i.map Y.fn)]⟩) fun ε p => by
      filter_upwards [t.eventually (Y.eventually_fraction c u.1 u.3 (lt_min p (lt_min (half_pos z) (div_pos pos four_pos)))),
        (tendsto_mk₃ y).eventually_le_const (u := 3 * η / 4) (by linarith)] with q ⟨τ, m, β, n, large, near⟩ l
      rw [sub_le_comm] at large; simp only [le_min_iff] at large near
      have rank : ‖Y.fn β‖ ≤ η := by linarith [norm_le_insert (y q * Y.fn τ) (Y.fn β), Laurent.rank_mul_le_left (y q) (Y.fn τ)]
      have := Free.vol_nonneg X (Divisors.add_mem (Divisors.add_mem c u.1) u.1)
      obtain ⟨s, k, _, -, rank, e⟩ := Free.exists_fraction (s := β) (g := 0) u.1 u.1 u.3 (half_pos z).le (by
        grw [_root_.map_zero, Submodule.map_zero, Free.Rk_map_le (Divisors.add_mem c u.1) u.1 n, rank, vol])
      refine ⟨τ * s, ⟨Y.all.mul m k, by rw [_root_.map_mul]; linarith [le_rank_mul (Y.fn τ) (Y.fn s)]⟩, ?_⟩
      grw [← near.1, ← Laurent.rank_mul_le_left (_ - _) (Y.fn s), sub_mul, ← _root_.map_mul, e, zero_mul, _root_.map_zero, sub_zero, _root_.map_mul, mul_assoc]
  exact ⟨σ, k, by rw [seq_apply, ← RingHom.map_mul, Pi.mul_def, null_iff.2 null]⟩

set_option maxHeartbeats 800000 in
theorem IsSlender.exists_le (h : IsSlender a w M) (plain : IsPlain M) (L : Flat fun _ => M) (big : X.IsBig H) (cw : Cvx w.1) (eff : 0 ≤ w.1) (cv : Cvx (b - a).1) (z : 0 < ε) :
    ∃ η > 0, ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, ∀ ⦃c e⦄, a + n • w = c → b + (n + k) • w = e → ∀ y ∈ Y.wideSec ↑(e - c), ‖y‖ ≤ η →
      Rk (act L c e y).range ⊥ ≤ .ofReal (ε * (n + 1) ^ 2) := by
  obtain ⟨⟨θ, θ0, δ, δ0, j, slim⟩, r, -, dom⟩ := And.intro (h ε z) (b - a).2
  obtain ⟨C, C0, top⟩ : ∃ C > 0, r ≤ C * (θ / 2) := ⟨max r 1 / (θ / 2), by positivity, by rw [div_mul_cancel₀ _ (half_pos θ0).ne']; simp⟩
  refine ⟨δ / 2 / (C + 3) ^ d / 2, by positivity, fun k => frequently_atTop.2 fun i => ⟨(j + 1) * (2 * (i + k)), by nlinarith only [Nat.zero_le (j * i), Nat.zero_le (j * k), Nat.zero_le k],
    fun c e x x' y mem small => ?_⟩⟩
  let U := (θ / 2) • 𝐡 + (i + k) • w
  have large : X.IsBig U := Robustness.Along.isBig_add (big.smul (half_pos θ0)) ((convex P).Convex.nsmul_mem cw _) (nsmul_nonneg eff _)
  have step : e - c = b - a + k • w := by rw [← x, ← x']; module
  have cD : Cvx (e - c).1 := step ▸ cv.add ((convex P).Convex.nsmul_mem cw k)
  obtain ⟨σ, spec, zero⟩ := exists_killer cD large δ0 (by positivity) (by
    have rest : Cvx ((C + 3) • U - (e - c + U + U)).1 := by
      rw [show (C + 3) • U - (e - c + U + U) = r • 𝐡 - (b - a) + (C * (θ / 2) - r + θ / 2) • 𝐡 + (C * (i + k) + i) • w by rw [step]; simp only [U]; module]
      exact Divisors.add_mem (Divisors.add_mem dom (Divisors.smul_mem (by linarith only [top, θ0]) H.2)) (Divisors.smul_mem (by positivity) cw)
    have := Robustness.Covers.vol_le (X := X) (a := e - c + U + U) (b := (C + 3) • U) ((cD.add large.1).add large.1) rest
    refine (mul_le_mul_of_nonneg_right (this.trans_eq (X.vol_smul large.1 (by positivity : 0 ≤ C + 3))) (by positivity)).trans_eq ?_
    field_simp) mem small
  have gap : c - (c - (U + U)) = U + U := sub_sub_cancel ..
  have terms (q) : σ q ∈ Y.all.sec ↑(c - (c - (U + U))) := gap.symm ▸ (spec q).1
  have cU : Cvx (c - (c - (U + U))).1 := gap.symm ▸ large.1.add large.1
  refine le_trans ?_ (Generic.flat_seq_le plain L (by positivity) terms cU fun q =>
    (slim _ x (by simp only [U]; module) _ (terms q) (spec q).2).trans_eq (by push_cast; rfl))
  refine (Rk.mono (Submodule.map_top _).ge (Submodule.map_le_iff_le_comap.2 ?_)).trans (Rk.map_le (act L c e y) _ _)
  rintro _ ⟨t, rfl⟩
  rw [Submodule.mem_comap, act_act L (Free.seq_mem terms cU) mem, zero]
  simpa using act_sum L (α := Empty) (b := e) (s := 0) nofun t

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M}

theorem NearSectionPair.isSlender [NeZero d] {E : Y.Sheaf H} (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (big : X.IsBig H) (pencils : T.HasPencils) (base : Cvx (o - T.deg 1).1)
    (flat : Generic.IsPencil Y.flat (T.deg ((1 : ℚ), 0)) ∧ Generic.IsPencil Y.flat (T.deg (0, (1 : ℚ)))) (am : Weak.ample H a) : IsSlender (a + o) (T.deg 1) E.M := by
  have pencil {v} (h : T.HasPencil v) (p : 0 ≤ v) : Generic.IsPencil Y (T.deg v) := let ⟨x, δ, _, k, _⟩ := h; ⟨T.isConvex p, x, δ, k⟩
  have sum : T.deg ((1 : ℚ), 0) + T.deg (0, (1 : ℚ)) = T.deg 1 := by rw [← _root_.map_add]; congr 1; ext <;> simp
  exact sum ▸ Yoneda.isSlender (pencil (pencils one_pos).1 (by simp [Prod.le_def])) (pencil (pencils one_pos).2 (by simp [Prod.le_def])) tidy big (sum ▸ T.nonneg zero_le_one) flat
    (by rw [sum, add_sub_assoc]; exact (Weak.ample H).add am base)

theorem NearSectionPair.exists_sec_slender {𝒪 : Order Y.C F} (A : T.Sited L 𝒪 a k) (B : T.Sited L 𝒪 b l) (h : IsSlender a (T.deg 1) M) (plain : Over.IsPlain M) (big : X.IsBig H) (c : Cvx (b - a).1)
    (p : 0 < ε) : ∃ η > 0, ∀ ⦃x s t D⦄, T.IsFree a b s → T.IsFree a b t → S.IsNear D η η x → Lies T.reservedᶜ x → ‖Y.seq s * up T.ι x - Y.seq t‖ ≤ η →
      Mx.rk (op x • sec A B s - sec A B t) ≤ ε := by
  obtain ⟨r, e, base, -, frac⟩ := A.narrow one_pos (half_pos p)
  obtain ⟨ρ, pos, few⟩ := exists_pos_mul_lt (half_pos p) (l * r * 4)
  obtain ⟨η, q, small⟩ := h.exists_le plain L big (T.isConvex zero_le_one) (T.nonneg zero_le_one) c pos
  refine ⟨min (η / 2) ρ, by positivity, fun x s t C f g ⟨y, q, p, h, large, near, ratio⟩ o eq => ?_⟩
  obtain ⟨D, le⟩ := exists_nat_ge (max C 1)
  obtain ⟨le, one⟩ := max_le_iff.1 le
  obtain ⟨n, small, shift⟩ := ((small D).and_eventually ((tendsto_atTop_add_const_right _ (D : ℝ) tendsto_natCast_atTop_atTop).eventually
    ((tendsto_shift (1 - ρ) D).eventually_const_le (sub_lt_self _ pos)))).exists
  have n0 : (0 : ℝ) < (n + D) ^ 2 := by positivity
  replace large := (sub_le_sub_left (min_le_right ..) 1).trans large
  rw [le_min_iff] at near ratio eq; rw [le_div_iff₀ n0] at shift
  obtain ⟨same, val⟩ := error_spec A B f g o
  refine (congrArg Mx.rk same).ge.trans ((frac.mul _).rk_le.trans ?_)
  have each (i j) : rkOf (((op x • sec A B s - sec A B t) * mx A.G e) i j) ≤ 4 * ρ := by
    have k := norm_sec_le A B c f g ⟨h.1.mono ⟨le, le⟩, h.2.mono ⟨le, le⟩, h.3⟩ D.cast_nonneg (le_add_of_nonneg_left n.cast_nonneg) (mul_pos pos n0).le (fun w m k =>
      (small (by rw [← map_nsmul]; congr 2; ext <;> simp) (by rw [← map_nsmul]; congr 2; ext <;> simp) w m (by
        rw [k, show Y.seq s * up T.ι p - Y.seq t * up T.ι q = (Y.seq s * up T.ι x - Y.seq t) * up T.ι q - Y.seq s * up T.ι (x * q - p) by rw [_root_.map_sub, _root_.map_mul]; noncomm_ring]
        grw [norm_sub_le, Laurent.rank_mul_le_left, Laurent.rank_mul_le_right, OpHom.rank_map, eq.1, ratio.1, add_halves])).trans (by gcongr)) (base j) i
    refine (congrArg norm (val _ (base j) i)).trans_le ?_
    grw [norm_sub_le_norm_sub_add_norm_sub _ ((sec A B s *ᵥ A.G (e j)) i * y), ← mul_sub, Laurent.rank_mul_le_right, near.2]
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right large (sq_nonneg (n + D - D : ℝ))]) n0
  grw [Mx.rk_le_sum, Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j]; simp; linarith

variable {B : Ground} {A : B.Tame tripleUltrafilter} (h : Host A S.toTwin) (p : Placing B T)

def Host.value (x : F) : B.E := QuaternionForms.move p.site (h.ψ (Bunch.incl x))

omit [Serves Y.C F] in
theorem Host.lies_value {x : F} {U} (l : Lies (p.site ⁻¹' U) x) : Lies U (h.value p x) :=
  (lies_move p.site ((h.ψ.comp Bunch.incl).lies_iff.2 l)).mono (Set.image_preimage_subset ..)

theorem Host.obeys {n : Deg H → ℕ} (R : ∀ a : Deg H, Cvx a.1 → (h.sites p).Row L (a + o) (n a)) (slender : ∀ a, Weak.ample H a → IsSlender (a + o) (T.deg 1) M) (plain : IsPlain M)
    (big : X.IsBig H) : Robustness.Along.Obeys (Sites.inner R) T.ι (h.value p) (𝓟 (S.fixedElements T.reserved)) := fun a b am cv ε z => by
  have ca := Weak.isConvex_of_ample am; have cb : Cvx b.1 := add_sub_cancel a b ▸ ca.add cv
  obtain ⟨η, η0, near⟩ := NearSectionPair.exists_sec_slender (R a ca).1 (R b cb).1 (slender a am) plain big (by rwa [add_sub_add_right_eq_sub]) z
  refine ⟨η, η0, fun x fixed s ms t mt eq => ?_⟩
  have i : Joins a b fun _ => s := ⟨ca, cb, fun _ => ms⟩; have j : Joins a b fun _ => t := ⟨ca, cb, fun _ => mt⟩
  obtain ⟨y, exact, close⟩ := Exchange.mem_fixedElements.1 fixed _ T.off_free η η0
  have sub : T.reservedᶜ ⊆ S.Bᶜ := Set.compl_subset_compl.2 fun _ m => .inl (.inr m)
  obtain ⟨D, q, mirrors, large⟩ := Exchange.isMirrored (T.off_free.subset_compl_right.trans sub) (exact.1.mono sub) exact.2 η η0
  have val : (h.sites p).Φ (QuaternionForms.move T.free (mk₃ fun _ => x)) = UltraPower.diag tripleUltrafilter (h.value p x) := ((limHom_move ..).trans (limHom_mk ..)).trans <| congrArg _ <| funext fun _ => by
    refine .trans ?_ (QuaternionForms.map_move p.site (h.ψ.comp Bunch.incl) (_root_.map_smul _) x)
    change h.ψ (Bunch.of (QuaternionForms.move p.J (QuaternionForms.move T.free x))) = _
    rw [move_trans, show T.free.trans p.J = p.site.trans head from DFunLike.ext _ _ p.free, ← move_trans]; rfl
  rw [← Mx.rk_neg, neg_sub, ← val]
  refine (Sites.rk_error R i j _).trans ?_
  rw [move_mk₃]
  refine near (i.isFree ..) (j.isFree ..) ⟨y, q, _, mirrors, large, close.le, by grw [← sub_mul, Laurent.rank_mul_le_left]; exact close.le⟩ (lies_mk₃ fun _ => lies_off T.off_free x) ?_
  have seq (s : Y.Ring) : Y.seq (QuaternionForms.move T.free fun _ => s) = still T.free (Y.fn s) := (congrArg Y.seq (QuaternionForms.map_move T.free (fun (s : Y.Ring) (_ : ℕ × ℕ × ℕ) => s)
    (fun _ _ => rfl) s).symm).trans (congrArg mk₃ (funext fun _ => QuaternionForms.map_move T.free Y.fn fn_smul s))
  rwa [seq, seq, show up T.ι (mk₃ fun _ => QuaternionForms.move T.free x) = still T.free (T.ι x) by rw [up_mk, QuaternionForms.map_move _ T.ι T.ι.map_smul']; rfl, ← _root_.map_mul, ← _root_.map_sub, norm_still]

end FormsAsCovers.Summit.Prime.Yoneda
