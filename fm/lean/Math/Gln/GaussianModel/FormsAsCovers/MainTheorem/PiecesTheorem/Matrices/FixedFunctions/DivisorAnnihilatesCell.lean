import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over NearSectionPair
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b o : Deg H}

local notation "𝐡" => Tests.Space.polar H

theorem exists_common (big : X.IsBig H) (c : Grand.Limit.IsConvex a.1) {k : ℕ} {x : Fin k → Y.flat.Fn} (m : ∀ i, x i ∈ Y.wideSec a) {θ : ℝ} (p : 0 < θ) :
    ∃ σ : I → Y.Ring, (∀ q, σ q ∈ Y.all.sec ↑(θ • 𝐡)) ∧ IsUnit (Y.seq σ) ∧ ∀ i, ∃ β : I → Y.Ring, (∀ q, β q ∈ Y.all.sec ↑(θ • 𝐡 + a)) ∧ Y.seq σ * x i = Y.seq β := by
  induction k generalizing θ with
  | zero => exact ⟨1, fun _ => Y.all.one (smul_nonneg p.le big.nonneg), by simp, nofun⟩
  | succ k ih =>
  obtain ⟨σ, mem, unit, h⟩ := ih (m ·.succ) (half_pos p)
  have u : Grand.Limit.IsConvex ((θ / 2) • 𝐡).1 := (convex P).Convex.smul_mem (half_pos p).le H.2
  have vol : 0 < X.vol ↑((θ / 2) • 𝐡) := (X.vol_smul H.2 (half_pos p).le).trans_gt (mul_pos (by positivity) big.pos)
  rw [← add_halves θ, add_smul]
  generalize (θ / 2) • 𝐡 = U at *
  obtain ⟨y, e, t⟩ := (mem_wideSec (u.add c)).1 (Y.wide.mul (Free.seq_mem mem u) (m 0))
  obtain ⟨s, sec, lim⟩ := exists_slow' (fun _ (s : Y.Ring × Y.Ring) => s.1 ∈ Y.all.sec U ∧ s.2 ∈ Y.all.sec ↑(U + a + U))
    (fun q s => max (1 - ‖Y.fn s.1‖) ‖Y.fn s.1 * y q - Y.fn s.2‖) (fun _ => ⟨0, zero_mem _, zero_mem _⟩) fun ε z => (t.eventually (Y.nearby_cleared (u.add c) u vol z)).mono fun q h => by
      obtain ⟨_, ⟨τ, m, rfl⟩, -, w, large, small, k⟩ := h.fresh (Set.countable_singleton _) Set.countable_empty
      obtain ⟨_, ⟨β, n, rfl⟩, _, ⟨z, rfl⟩, e⟩ := Submodule.mem_sup.1 (k _ rfl)
      exact ⟨(τ, β), ⟨m, n⟩, max_le (sub_le_comm.1 large) ((congrArg norm (sub_eq_of_eq_add' e.symm)).trans_le ((Laurent.rank_mul_le_left ..).trans small))⟩
  refine ⟨(s · |>.1) * σ, fun q => Y.all.mul (sec q).1 (mem q), Y.seq.map_mul .. ▸ .mul (isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (le_of_forall_sub_le fun ε z =>
    ge_of_tendsto (tendsto_mk₃ _) ((lim ε z).mono fun _ l => sub_le_comm.1 (le_of_max_le_left l))))) unit, Fin.cases ⟨(s · |>.2), add_right_comm U a U ▸ (sec · |>.2), ?_⟩ fun i => ?_⟩
  · rw [RingHom.map_mul, mul_assoc, ← e, seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
    exact null_iff.2 fun ε z => (lim ε z).mono fun _ => le_of_max_le_right
  obtain ⟨β, n, e⟩ := h i
  exact ⟨(s · |>.1) * β, fun q => add_assoc U U a ▸ Y.all.mul (sec q).1 (n q), by rw [RingHom.map_mul, RingHom.map_mul, mul_assoc, e]⟩

variable {B : Ground} {A : B.Tame tripleUltrafilter} (c : B.Cell tripleUltrafilter) (m : ℕ)

theorem norm_loc_le (h : B.SplitsAt tripleUltrafilter) (x : h.ring) : ‖h.loc c m x‖ ≤ ‖x.1‖ := by
  obtain ⟨e, z, l⟩ := (h.specialises c m).split x.1
  have k : h.loc c m x * c.ρ m (1 - e) = h.loc c m x := by
    rw [map_sub, map_one, mul_one_sub, sub_eq_self]; exact (((h.mem_ring.1 x.2).takes c m).eq (z.trans (map_zero _).symm)).trans (map_zero _)
  grw [← k, Laurent.rank_mul_le_right, (h.specialises c m).le, map_sub, map_one, l]

variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A}

namespace Sites

variable (N) in
def HasPoles (D : P → ℝ) : Prop := ∀ ε > 0, ∃ (k : ℕ) (x : Fin k → Up F) (t : Fin k → N.splits.ring) (g : N.splits.ring), 1 - ε ≤ ‖N.splits.loc c m g‖ ∧
  (∀ i, S.IsMirrored (QuaternionForms.move T.free (x i)) ∧ up T.ι (x i) ∈ Y.wideSec D) ∧
  ‖g.1 - ∑ i, N.Φ (QuaternionForms.move T.free (x i)) * t i‖ ≤ ε ∧ Mx.rk (.of fun i (_ : Unit) => N.splits.loc c m (t i)) ≤ ε

variable {c m} in
theorem HasPoles.on_eq_zero (h : N.HasPoles c m ↑(b - a)) {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a)) (thick : (inner R).IsThick)
    (big : X.IsBig H) (conv : Grand.Limit.IsConvex (b - a).1) (j : Joins a b (1 : I → Y.Ring)) : (inner R).on c m a b 1 = 0 := eq_zero_of_rk fun ε p => by
  have acts {e s t x} := act_mirrored (a := a) (b := e) (s := s) (t := t) (x := x) R
  generalize inner R = R at *
  obtain ⟨θ, pos, thick⟩ := (eventually_mem_nhdsWithin.and (thick c b _ (half_pos p))).exists
  obtain ⟨η, z, few⟩ := exists_pos_mul_lt (half_pos p) (R.n (b + θ • 𝐡) * R.n a * 3)
  obtain ⟨k, x, t, g, large, mem, near, small⟩ := h η z
  obtain ⟨σ, sec, unit, h⟩ := exists_common big conv (mem · |>.2) pos
  choose β num eq using h
  have u : Grand.Limit.IsConvex (θ • 𝐡).1 := (convex P).Convex.smul_mem (le_of_lt pos) H.2
  have same : b + θ • 𝐡 - a = θ • 𝐡 + (b - a) := by abel
  have s : Joins b (b + θ • 𝐡) σ := ⟨j.2, j.2.add u, by rwa [add_sub_cancel_left]⟩
  have w (i) : Joins a (b + θ • 𝐡) (β i) := ⟨j.1, s.2, same ▸ num i⟩
  specialize thick m b _ σ (.inl rfl) rfl s unit
  have each (i l) : rkOf (R.on c m a (b + θ • 𝐡) (σ * 1) i l) ≤ η + η + η := by
    let y {s} (j : Joins a (b + θ • 𝐡) s) : N.splits.ring := ⟨_, N.splits.mem_ring.2 (R.isLocal j i l)⟩
    refine le_trans (b := ‖N.splits.loc c m (y (s.mul j) * g)‖ + η) (show ‖N.splits.loc c m (y (s.mul j))‖ ≤ _ by
      rw [RingHom.map_mul]; linarith [le_rank_mul (N.splits.loc c m (y (s.mul j))) (N.splits.loc c m g)]) (add_le_add_left ?_ _)
    refine (norm_le_norm_sub_add _ (N.splits.loc c m (∑ r, y (w r) * t r))).trans (add_le_add ?_ (le_trans ?_ small))
    · grw [← map_sub, norm_loc_le, ← near, ← Laurent.rank_mul_le_right (y (s.mul j)).1 (g.1 - _), mul_sub, Finset.mul_sum]
      push_cast
      exact (congrArg (‖_ - ·‖) (Finset.sum_congr rfl fun r _ => (mul_assoc ..).symm.trans (congrArg (· * _)
        (congrFun₂ (acts (same ▸ u.add conv) (s.mul j) (w r) (mem r).1 (by rw [mul_one, eq])) i l)))).ge
    refine le_trans (le_of_eq ?_) (Mx.rk_mul_le_right (.of fun (_ : Unit) r => N.splits.loc c m (y (w r))) _)
    simp [Mx.rk_unit, Matrix.mul_apply]
  have le {e} (k : Grand.Limit.IsConvex e.1) : Mx.rk (R.on c m e e 1) = Mx.rk (R.act e e 1) := by
    choose p _ e using fun i l => R.one i l k
    let φ := (N.splits.loc c m).comp ((A.ι.toRingHom.comp R.κ.toRingHom).codRestrict _ fun x => N.splits.mem_ring.2 <|
      let ⟨u, e, m⟩ := R.κ_mem x; (congrArg B.IsLocal e).mpr (N.splits.isLocal ⟨u, B.mem_seqs.2 fun q => B.le (m q)⟩))
    rw [Inner.on, ← show (Matrix.of p).map R.κ = _ from Matrix.ext e, rk_hom]; exact Mx.rk_map (φ := φ) (norm_hom φ) (.of p)
  have f := rk_frobenius (R.on c m b (b + θ • 𝐡) σ) (R.on c m b b 1) (R.on c m a b 1)
  have g := Mx.rk_mul_le_left (R.on c m (b + θ • 𝐡) (b + θ • 𝐡) 1) (R.on c m b _ σ)
  rw [R.on_mul N.splits c m s (.one s.2), one_mul, le s.2] at g
  rw [R.on_mul N.splits c m (.one j.2) s, R.on_mul N.splits c m j (.one j.2), mul_one, mul_one, R.on_mul N.splits c m j s, le j.2] at f
  have := (Mx.rk_le_sum _).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => each i l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

end FormsAsCovers.Summit.Prime.Yoneda.Sites
