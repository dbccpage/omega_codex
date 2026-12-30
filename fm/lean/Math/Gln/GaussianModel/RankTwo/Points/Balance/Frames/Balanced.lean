import Gln.GaussianModel.RankTwo.Points.Balance.Frames.LimitNets
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.YomdinPerBlock
import Gln.GaussianModel.RankTwo.Points.Balance.GaussExponent
import Gln.GaussianModel.RankTwo.Points.Legs.ScalingInvariantBalance
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology Set

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {w : Weight Q.P} (𝒩 : Nets K w) (G : Grids K w)

structure HasDegrees : Prop where
  rows (s) : 𝒩.AllDeg (Q.plain s) (Member.degree s 0 * w (Q.plain s).rank)
  columns (s) : 𝒩.swap.Deg (Q.plain s) (Member.degree s 1 * w (Q.plain s).rank)

def IsBlock (m : Member) (i : Fin 2) (R ξ : ℝ) : Prop := ∀ j : ℕ, j * m.scale i ≤ R →
  𝒩.Thick (Q.member m ^ j) (j * m.scale i) ξ ∧ j * m.scale i.rev ≤ ξ ∧ ∃ τ ≤ ξ, ∃ η ≤ ξ, G.FillsRow (Q.member m ^ j) (j * m.scale i) τ η

def HasBlocks : Prop := ∀ R, ∀ ξ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ m : Member, m.g = 1 →
  (m.scale = (skew δ r).scale → IsBlock Q 𝒩 G m 0 R ξ) ∧ (m.scale = (skew δ r).mirror.scale → IsBlock Q 𝒩.swap G.swap m 1 R ξ)

variable {Q 𝒩 G} {s t t' : Multiset Member} {Z : Samp K Q.P} {a b ξ σ : ℝ} (h : Q.IsGeneric w)
include h

theorem exists_piece {O : Sys Ω} (p : IsPieceOf S.const O (S.prod s)) : ∃ Z, Q.Evaluates w (sysOver S f O) Z ∧ IsPiece Z (Q.plain s) := by
  have := h.isMean
  obtain ⟨C', C, N, A, c', c, l, -, e, rfl⟩ := p
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by rw [← Sys.size_sys N A, e]; simp)
  have k := Q.evaluates_plain w s
  rw [← e, sysOver_sys, fnOver_const S f (Class.top _), show f (S.const.toLin (⊤ : Ω.Sub Unit)) = ⊤ by simp] at k
  obtain ⟨B, i, v, k⟩ := Sample.evaluates_iff.1 k
  refine ⟨_, ?_, f (S.const.toLin C'), f (S.const.toLin C), B, i, f.mono (S.const.toLin.mono c' c l), k, rfl⟩
  rw [sysOver_sys, fnOver_const S f c, show fnOver S f (A ⊔ C') = fnOver S f A ⊔ fnOver S f C' from (fnEmb S f).map_sup A C']
  exact Sample.evaluates_sys (v.sup (Q.values_of_const w c')) _

theorem tight_plain (A) [HasLim A] (e : sampledSystem₂ ⊤ A = Q.plain s) : Tight w A := fun C => by
  obtain ⟨N, X, B, _, v, -, k⟩ := Q.evaluates_plain w s
  obtain ⟨g, rfl, k⟩ := sample_eq_iff.1 (e.trans k.symm)
  replace k z : perm g (A z) = B z := by simpa using k z
  have := h.tendsto_excMod (Q.values_const w (perm g C)) v
  rw [← h.share_eq v] at this
  simpa [← k, Weight.share] using this

theorem HasDegrees.piece (d : HasDegrees Q 𝒩) (p : IsPiece Z (Q.plain s)) (s0 : 0 < σ) (x0 : 0 ≤ ξ) (share : σ * w (Q.plain s).rank ≤ w Z.rank)
    (row : 𝒩.Thick (Q.plain t) a (σ * ξ)) (col : 𝒩.swap.Thick (Q.plain t') b (σ * ξ))
    (d₀ : Member.degree (s + t + t') 0 ≤ a + 2 * (σ * ξ)) (d₁ : Member.degree (s + t + t') 1 ≤ b + 2 * (σ * ξ)) :
    let X := Z * Q.plain t * Q.plain t'
    𝒩.AllDeg X ((a + 7 * ξ) * w X.rank) ∧ 𝒩.swap.AllDeg X ((b + 7 * ξ) * w X.rank) := by
  have := h.isMean
  have rank (s) : w (Q.plain s).rank = (1 / 2) ^ s.card := by rw [w.congr fun _ => Q.rank_plain]; simp
  have mul (X : Samp K Q.P) (s) : w (X * Q.plain s).rank = w X.rank * (1 / 2) ^ s.card := by
    rw [← w.mul_const]; exact w.congr (by simp)
  have pos : 0 < w (Q.plain (s + t + t')).rank := by rw [rank]; positivity
  have e : Q.plain (s + t + t') = Q.plain (s + t') * Q.plain t := by rw [add_right_comm, Q.plain_add]
  have key := mul_le_mul_of_nonneg_right share (show (0 : ℝ) ≤ ξ * ((1 / 2) ^ t.card * (1 / 2) ^ t'.card) by positivity)
  have nn : 0 ≤ σ * (1 / 2) ^ s.card * (ξ * ((1 / 2) ^ t.card * (1 / 2) ^ t'.card)) := by positivity
  rw [rank] at key
  have R := (d.rows _).mono (mul_le_mul_of_nonneg_right d₀ pos.le)
  have C : 𝒩.swap.AllDeg (Q.plain (s + t + t')) ((b + 5 * (σ * ξ)) * w (Q.plain (s + t + t')).rank) := by
    have r := 𝒩.allDeg_samp_iff.1 ((Samp.sampled_source_kernel (Q.plain (s + t + t'))).symm ▸ R)
    nth_rw 1 [← Samp.sampled_source_kernel (Q.plain _)]
    refine 𝒩.swap.allDeg_samp_iff.2 fun Y l v => (Nets.degLE_swap (by within) l v (Nets.ElementaryDivisorCountLE.weaken (d.columns _) (mul_le_mul_of_nonneg_right d₁ pos.le)) (r Y l v)
      fun d (k : 𝒩.Deg _ d) => row.le (Z := Q.plain (s + t')) (fun _ => Q.rank_plain.le) (by positivity) (e ▸ k)).weaken ?_
    simp only [Samp.sampled_source_kernel, mul, rank, Multiset.card_add, pow_add]; linarith
  rw [add_mul] at R C
  rw [e] at R; rw [Q.plain_add] at C
  have R := R.piece (Z := Z * Q.plain t') (by rw [Q.plain_add]; exact p.mul_right Q.size_plain) (e ▸ fun A _ => tight_plain h A) row (fun _ => Q.rank_plain.le) (by positivity)
  have C := C.piece (Z := Z * Q.plain t) (by rw [Q.plain_add]; exact p.mul_right Q.size_plain) (fun A _ e => tight_plain h A (e.trans Q.plain_add.symm))
    col (fun _ => Q.rank_plain.le) (by positivity)
  rw [mul_right_comm Z] at R
  refine ⟨R.mono ?_, C.mono ?_⟩ <;> simp only [mul, rank, Multiset.card_add, pow_add] <;> linarith

theorem fibreHull_le {X : Sys Ω} {M κ Λ} (l : Q.IsLattice w (sysOver S f X) M) (x : X.Over S.const ⊤) (k : 0 < κ) (p : 0 ≤ Λ) :
    fibreHull w M κ Λ ≤ X.hull S.const (Λ * κ) / κ := by
  have := x.pos
  rw [fibreHull, l.mean_rank h, rank_sysOver]
  grw [l.hull_fibre_sysOver_le h x (by positivity)]
  exact le_of_eq (by field_simp)

theorem exists_fibreHull (st : Q.Steady w) {X : Sys Ω} {κ} (e : Q.Evaluates w (sysOver S f X) Z) (x : X.Over S.const ⊤) (k : 0 < κ) (p : 0 < ξ) :
    ∃ M, Z.Iso M ∧ ∀ Λ ≥ 0, X.hull S.const (Λ * κ) / κ - ξ ≤ fibreHull w M κ Λ := by
  have := x.pos; have := h.isMean
  have ⟨N, A, B, _, a, _, z⟩ := e
  obtain ⟨M, i, H⟩ := (h.smallLosses a).exists_flat N (show 0 < ξ * (κ * X.rank) by positivity)
  have l := e.isLattice.iso (z ▸ i)
  refine ⟨M, z ▸ i, fun Λ p => ?_⟩
  have H := (H (Λ * κ) (by positivity)).2 (st.allSteady a)
  rw [show w.hull (Λ * κ) N B = (sampledSystem₂ N B).hull w (Λ * κ) from by rw [Samp.hull_sampled ..], z, e.isLattice.hull_sysOver h x (by positivity)] at H
  rw [fibreHull, l.mean_rank h, rank_sysOver]
  grw [← H]
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 500000 in
theorem poised (st : Q.Steady w) (lim : 𝒩.IsLimit G) (deg : HasDegrees Q 𝒩) (blocks : HasBlocks Q 𝒩 G) : Q.Poised w := by
  intro v v' R₀ ε e
  have c0 := v.pos; have c1 := v'.pos
  have one {δ r} (d p) := scale_skew_mul (δ := δ) (r := r) d p v v'
  have two {δ r} (d p) := scale_mirror_mul (δ := δ) (r := r) d p v v'
  generalize (v : ℝ) = c, (v' : ℝ) = c' at *
  have := h.isMean
  obtain ⟨R, r0, r1, r2⟩ : ∃ R > 0, c * (|R₀| + 1) ≤ R ∧ c' * (|R₀| + 1) ≤ R := ⟨_, lt_max_of_lt_left (by positivity), le_max_left .., le_max_right ..⟩
  have a0 := div_pos e r0
  obtain ⟨u, ⟨H, ue, u1⟩, (u0 : 0 < u)⟩ := (((eventually_rectangle G c0 c1 a0 (show 0 < ε / (8 * (R * R)) by positivity) R).and
    ((eventually_small (f := fun x => x) e).and (eventually_small (f := fun x => x) one_pos))).and self_mem_nhdsWithin).exists
  obtain ⟨ζ, H, (z0 : 0 < ζ)⟩ := (H.and self_mem_nhdsWithin).exists
  obtain ⟨η, ⟨lη, big⟩, (e0 : 0 < η)⟩ := (((eventually_small (f := (7 * ·)) (c := ζ) (by simpa)).and
    (tendsto_inv_nhdsGT_zero.eventually_ge_atTop (max R (2 * (R * R))))).and self_mem_nhdsWithin).exists
  rw [max_le_iff] at big
  refine ⟨η, e0, fun σ s0 => ?_⟩
  obtain ⟨ξ, x0, x1, x2, x3⟩ : ∃ ξ > 0, ξ ≤ σ * η ∧ ξ ≤ ζ ^ 2 * (ε / R) ∧ ξ ≤ ζ * (ε / R) := ⟨min (σ * η) (min (ζ ^ 2 * (ε / R)) (ζ * (ε / R))), by positivity, by simp⟩
  filter_upwards [eventually_blocksAt (blocks R ξ x0) c0 c1, eventually_blocksAt (blocks R ξ x0) c1 c0, self_mem_nhdsWithin,
    eventually_small (f := (2 * c * c' * u * ·)) (c := η) (by simpa)] with δ B B' (d0 : 0 < δ) lδ
  filter_upwards [B, B', eventually_gt_atTop 0] with r B B' large
  replace B := (B _ (by simp)).1 (one d0 large); replace B' := (B' _ (by simp)).2 (two d0 large)
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, n * δ ≤ u ∧ u ≤ (n + 1) * δ :=
    ⟨⌊u / δ⌋₊, (le_div_iff₀ d0).1 (Nat.floor_le (by positivity)), (div_le_iff₀ d0).1 (Nat.lt_floor_add_one _).le⟩
  refine ⟨n, n1.trans ue, ?_⟩
  have sm := (congrFun (one d0 large) 0).trans (Member.of_zero (by positivity))
  have sm' := (congrFun (two d0 large) 1).trans (Member.of_zero (b := 1) (g := 1) (mul_pos c1 d0))
  clear one two
  simp only [blocksAt]
  generalize skew δ r * .ofLegs v v' = m, (skew δ r).mirror * .ofLegs v v' = m' at sm sm' B B' ⊢
  rintro O κ ⟨o, k0, ⟨s, piece, share, small⟩, hull⟩
  simp only [IsBlock, sm, sm'] at B B' hull
  obtain ⟨Z, ev, piece⟩ := exists_piece h piece
  have ov (s) := o.mul (S.over_prod s)
  obtain ⟨M, iso, flat⟩ := exists_fibreHull h st (sysOver_mul S f _ _ ▸ ev.mul (Q.evaluates_plain w (Multiset.replicate n m + Multiset.replicate n m')))
    (ov _) k0 e0
  have iso (j k : ℕ) : (Z * Q.plain (.replicate (n + j) m) * Q.plain (.replicate (n + k) m')).Iso (M * Q.member m ^ j * Q.member m' ^ k) := by
    convert (iso.mul_right (Q.member m ^ j)).mul_right (Q.member m' ^ k) using 1
    simp only [Q.plain_add, Q.plain_replicate, pow_add]; ac_rfl
  have lat (j k : ℕ) : Q.IsLattice w (sysOver S f (O * S.prod (.replicate (n + j) m + .replicate (n + k) m'))) (M * Q.member m ^ j * Q.member m' ^ k) :=
    ⟨_, by rw [sysOver_mul, mul_assoc, ← Q.plain_add]; exact ev.mul (Q.evaluates_plain w _), iso j k⟩
  refine ⟨M, by simpa only [pow_zero, mul_one, add_zero] using lat 0 0, fun j k lj lk => ?_⟩
  have fit {c : ℝ} {j : ℕ} (p : 0 < c) (r : c * (|R₀| + 1) ≤ R) (l : j * δ ≤ |R₀|) :
      (n + j : ℕ) * (c * δ) ≤ c * u + j * (c * δ) ∧ (n + j : ℕ) * (c * δ) ≤ R ∧ j * (c * δ) ≤ R ∧ c * u ≤ R := by
    have := abs_nonneg R₀; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have zero : (0 : ℕ) * δ ≤ |R₀| := by simp
  obtain ⟨a1, a2, a3, a4⟩ := fit c0 r1 (lj.trans (le_abs_self _))
  obtain ⟨b1, b2, b3, b4⟩ := fit c1 r2 (lk.trans (le_abs_self _))
  obtain ⟨a5, a6, -⟩ := fit c0 r1 zero
  obtain ⟨b5, b6, -⟩ := fit c1 r2 zero
  rw [Nat.cast_zero, zero_mul, add_zero (_ * u)] at a5 b5
  have degs (j : ℕ) (l : (n + j : ℕ) * (c * δ) ≤ R) := deg.piece h (t := .replicate (n + j) m) (t' := .replicate (n + 0) m') piece s0 e0.le
    (by rwa [(Q.isLattice_plain w s).mean_rank h, ev.isLattice.mean_rank h, rank_sysOver, rank_sysOver])
    (Q.plain_replicate ▸ (B _ l).1.mono x1) (Q.plain_replicate ▸ (B' _ b6).1.mono x1)
    (by simp only [Member.degree_add, Member.degree_replicate, sm]; linarith [show Member.degree s 0 ≤ _ from small 0, show _ * m'.scale 0 ≤ _ from (B' _ b6).2.1])
    (by simp only [Member.degree_add, Member.degree_replicate, sm']; linarith [show Member.degree s 1 ≤ _ from small 1, show _ * m.scale 1 ≤ _ from (B _ l).2.1])
  have carves {𝒩 : Nets K w} {G j k i μ d b a} (lim : 𝒩.IsLimit G) (le : d ≤ b) (l : ε / R ≤ a) (F : ∃ τ ≤ ξ, ∃ η ≤ ξ, G.FillsRow (Q.member μ ^ i) a τ η)
      (D : 𝒩.AllDeg (Z * Q.plain (.replicate (n + j) m) * Q.plain (.replicate (n + k) m'))
        ((d + 7 * η) * w (Z * Q.plain (.replicate (n + j) m) * Q.plain (.replicate (n + k) m')).rank)) :
      BlockDegreeBounds G (M * Q.member m ^ j * Q.member m' ^ k) (Q.member μ ^ i) (b + ζ) a ζ := by
    obtain ⟨τ, t, η', t', F⟩ := F
    rw [(iso j k).rank_eq] at D
    exact ⟨⟨_, by rw [rank_sysOver]; exact (ov _).pos, (lat j k).hasRank h⟩, ⟨(1 / 2) ^ i, by positivity, by simp⟩, by simp,
      lim.often (D.mono (mul_le_mul_of_nonneg_right (add_le_add le lη) (w.nonneg (Samp.rank_nonneg _))) (iso j k)),
      τ, by grw [t, x2, l], η', by grw [t', x3, l], F⟩
  have pos : 0 < w (M * Q.member m ^ j * Q.member m' ^ k).rank := by rw [(lat j k).mean_rank h, rank_sysOver]; exact (ov _).pos
  rw [Q.plain_add, Q.plain_replicate, Q.plain_replicate, ← mul_assoc M, Samp.deficit, Samp.rank_map]
  have high (j k : ℕ) (a b) {Λ} (p : 0 ≤ Λ) (l : Λ ≤ R * R) := (fibreHull_le h (lat j k) (ov _) k0 (mul_nonneg zero_le_two p)).trans
    (sub_le_iff_le_add'.1 (abs_le.1 (hull _ _ (le_trans a big.1) (le_trans b big.1) (2 * Λ) ⟨by positivity, by linarith⟩)).2)
  have pa : 0 ≤ j * (c * δ) := by positivity
  have pb : 0 ≤ k * (c' * δ) := by positivity
  have Fa := (B j a3).2.2; have Fb := (B' k b3).2.2
  generalize j * (c * δ) = a, k * (c' * δ) = b at *
  rw [show κ * a * b = b * a * κ by ring]
  obtain l | l := le_total (b * a) ε
  · grw [← Samp.hull_nonneg _ _ (Λ := b * a * κ), l, sub_zero]
  have la : ε / R ≤ a := by rw [div_le_iff₀' r0]; grw [l, b3]
  have lb : ε / R ≤ b := by rw [div_le_iff₀ r0]; grw [l, a3]
  have := @H M (Q.member m ^ j) (Q.member m' ^ k) a b κ (by simpa only [pow_zero, mul_one] using carves lim a5 la Fa (degs 0 a6).1)
    (by simpa only [pow_zero, mul_one] using carves lim.swap b5 lb Fb (degs j a2).2) ⟨la, a3⟩ ⟨lb, b3⟩ k0 ?_ ?_ ?_
  · rw [fibreHull, le_div_iff₀ (by positivity)] at this
    have le : 8 * (ε / (8 * (R * R))) * (b * a) ≤ ε := by grw [a3, b3]; exact le_of_eq (by field_simp)
    linarith only [this, mul_le_mul_of_nonneg_right le (mul_pos k0 pos).le]
  · have le : c * u * (c' * u) ≤ R * R := by gcongr
    have := (abs_le.1 (hull n n (a6.trans big.1) (b6.trans big.1) (c * u * (c' * u)) ⟨by positivity, by linarith only [le, big.2, mul_pos r0 r0]⟩)).1
    have sq : u * u - n * δ * (n * δ) ≤ 2 * u * δ := by nlinarith only [n1, n2, u0, sq_nonneg (u - n * δ)]
    have mi : c * u * (c' * u) - η ≤ min (n * (c * δ) * (n * (c' * δ))) (c * u * (c' * u)) :=
      le_min (by linarith only [lδ, mul_le_mul_of_nonneg_left sq (mul_pos c0 c1).le]) (sub_le_self _ e0.le)
    linarith only [flat (c * u * (c' * u)) (by positivity), mi, this, lη, e0]
  · have := high j 0 a2 b6 (Λ := a * (c' * u)) (by positivity) (by gcongr)
    rw [pow_zero, mul_one] at this
    grw [this, min_le_left, a1, b5]; linarith only [lη, e0]
  · grw [high j k a2 b2 (Λ := b * a) (by positivity) (by gcongr), min_le_left, a1, b1]; linarith only [lη, e0]

end RankTwoForms.Points.Balance
