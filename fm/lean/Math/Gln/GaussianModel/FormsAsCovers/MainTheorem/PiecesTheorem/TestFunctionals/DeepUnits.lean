import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.SheafMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Annihilation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair
open Grand.Limit (Divisors)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a e f z W Φ : Deg H} {B : Ground} {A : B.Tame tripleUltrafilter}
  [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {u v η ν : P → ℝ}
local notation "𝐡" => Tests.Space.polar H

variable (u N) in
structure IsPositive : Prop where
  roots : ∃ (n : ℕ) (ζ : X.E n), u = (X.val n · ζ) ∧ ∀ t : ℚ, ∃ x, T.IsMonomial (t • ζ) x
  deep : ∃ β > 0, ∀ c m, N.HasPoles c m ((β * (m + 1)) • (u ⊔ 0))
  mem : u ⊔ 0 ∈ Deg H ∧ -u ⊔ 0 ∈ Deg H

theorem IsPositive.unit (h : IsPositive N u) : u ∈ Grand.Limit.units P := let ⟨n, ζ, e, _⟩ := h.roots; e ▸ X.unit n ζ

theorem exists_effective (p : Cvx u) (big : 0 < X.vol u) (q : Cvx v) (pos : 0 ≤ v) : ∃ r : ℕ, X.Effective (r • u - v) := by
  obtain ⟨k, k0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    ((X.tendsto_vol q p).eventually_lt_const (lt_add_of_pos_right _ big)))).exists
  have x : (0 : ℝ) < k := mod_cast k0
  refine ⟨(d + 1) * k, (Model.Effective.of_vol (B := 0) q .zero (Divisors.smul_mem x.le p) ?_).mono (by rw [sub_zero, posPart_eq_self.2 pos, Nat.cast_smul_eq_nsmul, mul_smul])⟩
  rw [sup_eq_left.2 pos, zero_add, ← smul_inv_smul₀ x.ne' v, ← smul_add, Free.vol_smul X p x.le,
    Free.vol_smul X (Divisors.add_mem (Divisors.smul_mem (inv_pos.2 x).le q) p) x.le, ← mul_add]
  exact mul_lt_mul_of_pos_left lt (pow_pos x d)

theorem size_unit (c m) {M : Y.Mod H} {L : Flat fun _ => M} {n : Deg H → ℕ} {o b : Deg H} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)) (p : Cvx a.1) (q : Cvx b.1)
    (h : ∃ (k : ℕ) (ζ : X.E k), (b - a).1 = (X.val k · ζ)) : size c m R a a ≤ size c m R b b := by
  obtain ⟨k, ζ, e⟩ := h
  have i : Joins a b fun _ : I => (Products.Lat.unit Y ζ).1 := ⟨p, q, fun _ => Products.Lat.unit_mem Y e.ge⟩
  have j : Joins b a fun _ : I => (Products.Lat.unit Y (-ζ)).1 := ⟨q, p, fun _ => Products.Lat.unit_mem Y fun _ => by rw [← neg_sub, Submodule.coe_neg, e]; simp⟩
  have x := (rk_trans c m R i j).2.1; have y := (rk_trans c m R (.one q) j).1
  simp only [mul_one] at y
  rw [show (fun _ : I => (Products.Lat.unit Y (-ζ)).1) * (fun _ => (Products.Lat.unit Y ζ).1) = 1 from
    funext fun _ => by simpa using congr($(Products.Lat.unit_add Y (-ζ) ζ).1).symm] at x
  exact x.trans y

variable [NeZero d] {E : Y.Sheaf H} {L : Flat fun _ => E.M} {count : Deg H → ℕ} {o : Deg H} {Ω : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (count a)} (bed : IsBaseLattice Ω)
include bed

theorem kills_of {c m} (h : N.HasPoles c m f) (k : Cvx f.1) (pos : 0 ≤ f.1) (a : Deg H) (p : Cvx a.1) : (inner Ω).on c m a (a + f) 1 = 0 :=
  HasPoles.on_eq_zero (a := a) (b := a + f) (by rwa [add_sub_cancel_left]) _ bed.thick bed.big (by simpa using k)
    (joins_one Y p (p.add k) (le_add_of_nonneg_right pos))

theorem IsPositive.isOpen (h : IsPositive N u) : IsOpen ⟨_, h.mem.2⟩ Ω := by
  obtain ⟨⟨n, ζ, rfl, roots⟩, ⟨β, -, deep⟩, mem⟩ := id h
  have := E.plain.space
  have poles : IsPoles (⟨_, mem.2⟩ : Deg H) (-ζ) := funext fun _ => by simp
  refine isOpen_of poles fun c m a k => ?_
  have band : IsPoles ((β * (m + 1)) • ⟨_, mem.1⟩ : Deg H) ((β * (m + 1)) • ζ) := by
    generalize β * (m + 1) = j; exact funext fun _ => by simp [mul_max_of_nonneg]
  exact exists_inverse_of_miss c m _ E.regular bed.cvx bed.big bed.thick band
    (kills_of bed (deep c m) band.isConvex (band ▸ le_sup_right)) poles
    (fun p => (le_total 0 (X.val n p ζ)).imp (by simp) fun l => (map_nsmul ..).trans_le (nsmul_nonpos l _)) (fun t => by simpa using roots (-t)) k

theorem isOpen_of_near (k : Cvx f.1) (pos : 0 ≤ f.1) (ce : Cvx e.1) (pe : 0 ≤ e.1)
    (grow : ∀ t : ℚ, (0 : ℝ) < t → ∀ c m (a : Deg H), Cvx a.1 → size c m Ω (a + (t : ℝ) • e) (a + (t : ℝ) • e) ≤ size c m Ω a a) (h : ∀ t : ℚ, 0 < t → ∃ g, IsOpen g Ω ∧ f.1 ≤ ((t : ℝ) • e + g).1) : IsOpen f Ω := by
  have thick := bed.thick
  clear bed; generalize Ω = R at h thick grow
  refine ⟨k, pos, fun c m a p => max_le_iff.1 (le_of_forall_pos_le_add fun ε q => ?_)⟩
  have i := joins_one (b := a + f) Y p (p.add k) (le_add_of_nonneg_right pos)
  obtain ⟨⟨θ, (θ0 : 0 < θ), x, y⟩, ρ, -, dom⟩ := And.intro (eventually_mem_nhdsWithin.and ((eventually_thick c m R thick p (div_pos q three_pos)).and
    (eventually_thick c m R thick i.2 (div_pos q three_pos)))).exists e.2
  obtain ⟨r, r0, lt⟩ := exists_pos_mul_lt θ0 |ρ|
  obtain ⟨t, t0, low⟩ := exists_rat_btwn r0
  obtain ⟨g, o, le⟩ := h t (mod_cast t0)
  obtain ⟨s, mem, unit, -⟩ := Free.exists_scalar Y (D := ↑(θ • 𝐡 - (t : ℝ) • e)) (by
    rw [show θ • 𝐡 - (t : ℝ) • e = (t : ℝ) • (ρ • 𝐡 - e) + (θ - ρ * t) • 𝐡 by module]
    exact Divisors.add_mem (Divisors.smul_mem t0.le dom) (Divisors.smul_mem (sub_nonneg.2 (by grw [le_abs_self ρ, low, lt])) H.2))
  replace ce : Cvx ((t : ℝ) • e).1 := Divisors.smul_mem t0.le ce
  replace pe : 0 ≤ ((t : ℝ) • e).1 := smul_nonneg t0.le pe
  specialize grow t t0 c m a p
  generalize (t : ℝ) • e = e at le mem ce pe grow
  have j {a : Deg H} (p : Cvx a.1) := joins_one (b := a + e) Y p (p.add ce) (le_add_of_nonneg_right pe)
  have us : IsUnit (Y.seq fun _ : I => s) := steady_apply (Y := Y) s ▸ unit.map _
  specialize x (fun _ => Y.sec_le (sub_le_self _ pe) mem) us; specialize y (fun _ => Y.sec_le (sub_le_self _ pe) mem) us
  have key {a : Deg H} (l : Joins a (a + θ • 𝐡) fun _ : I => s) : Mx.rk ((inner R).on c m a (a + θ • 𝐡) fun _ => s) ≤ size c m R a (a + e + g) := by
    have := (rk_trans c m R (t := fun _ => s) (j l.1) ⟨(j l.1).2, l.2, fun _ => by rwa [add_sub_add_left_eq_sub]⟩).1
    simp only [mul_one] at this
    exact this.trans (show size c m R _ _ ≤ _ by linarith [(size_trans c m R (j l.1) (o.joins (j l.1).2)).2.2, (o.le c m (j l.1).2).1])
  have mid := joins_one Y i.2 (o.joins (j p).2).2 ((add_le_add le_rfl le).trans (add_assoc ..).ge)
  have top := joins_one Y mid.2 (o.joins (j i.2).2).2 (add_le_add (add_le_add (le_add_of_nonneg_right pos) le_rfl) le_rfl)
  exact max_le (by linarith [x.2.1, key x.1, (size_trans c m R i mid).1]) (by
    linarith [x.2.1, key x.1, (size_trans c m R i mid).1, y.2.1, key y.1, (size_trans c m R mid top).1, (size_trans c m R mid (.one mid.2)).2.1, (o.le c m (j p).2).2,
      (size_trans c m R (.one (j p).2) (o.joins (j p).2)).1])

theorem IsPositive.isOpen_of (h : IsPositive N u) (k : ∀ t : ℚ, 0 < t → IsPositive N ((t : ℝ) • u - η)) (cv : Cvx f.1) (e : f.1 = η ⊔ 0) : IsOpen f Ω := by
  have cu : Cvx (u ⊔ 0) := .max (.of_unit h.unit) .zero
  refine isOpen_of_near (e := ⟨_, h.mem.1⟩) bed cv (e ▸ le_sup_right) cu le_sup_right (fun t p c m a ca => ?_) fun t p => ⟨_, (k t p).isOpen bed, fun x => ?_⟩
  · have o := h.isOpen bed
    replace o := (o.nsmul ⌈(t : ℝ)⌉₊).of_le (f := (t : ℝ) • (⟨_, h.mem.2⟩ : Deg H)) (Divisors.smul_mem p.le o.1) (smul_nonneg p.le o.2)
      ((smul_le_smul_of_nonneg_right (Nat.le_ceil (t : ℝ)) o.2).trans (Nat.cast_smul_eq_nsmul ..).le)
    refine le_trans (size_unit c m _ (ca.add (Divisors.smul_mem p.le cu)) (o.joins ca).2 ?_) ((o.le c m ca).2.trans (size_trans c m _ (.one ca) (o.joins ca)).1)
    obtain ⟨n, ζ, eq, -⟩ := h.roots
    refine ⟨n, t • -ζ, .trans (b := (t : ℝ) • -u) ?_ (by ext; simp [eq, Val.map_rat])⟩
    rw [add_sub_add_left_eq_sub]; exact (smul_sub (t : ℝ) (-u ⊔ 0) (u ⊔ 0)).symm.trans <| congrArg ((t : ℝ) • ·) (funext fun x => show max (-u x) 0 - max (u x) 0 = -u x by grind)
  change f.1 x ≤ t * max (u x) 0 + max (-(t * u x - η x)) 0
  rw [e, mul_max_of_nonneg _ _ (by positivity)]; dsimp; grind

theorem IsPositive.exists_suited {l : Deg H} (h : IsPositive N u) (k : IsPositive N (v - u)) (level : IsOpen l Ω) (unit : IsOpen z Ω)
    (base : ∃ r : ℕ, X.Effective ↑(r • T.deg 1 - (Φ + z))) (pos : 0 ≤ W.1)
    (dom : Cvx Φ.1 ∧ Cvx (Φ.1 + W.1) ∧ Cvx (Φ.1 - W.1) ∧ 0 ≤ Φ.1 ∧ u ⊔ 0 ≤ W.1 + Φ.1 ∧ Φ.1 ≤ (u - v) ⊔ 0 + l.1 + ((u - v) ⊔ 0 + l.1) + -u ⊔ 0) :
    IsOpen Φ Ω ∧ ∃ β, IsSuited z W (Φ + z) Ω β := by
  obtain ⟨⟨β, β0, poles⟩, cv, plus, minus, nn, kill, le⟩ := And.intro h.deep dom
  have o := (k.isOpen bed).add level
  replace o := ((o.add o).add (h.isOpen bed)).of_le cv nn (by rw [← neg_sub v u] at le; exact le)
  refine ⟨o, β, β0, bed, ⟨unit, le_add_of_nonneg_left o.2⟩, fun ⟨c⟩ x p => by rw [add_sub_cancel_right]; exact ⟨1, isUnit_one, (o.smul p).mem c⟩,
    ⟨add_right_comm Φ W z ▸ (Y.all.rich H).nef.add_mem plus unit.1,
    add_sub_right_comm Φ z W ▸ (Y.all.rich H).nef.add_mem minus unit.1⟩, base, fun c m a p q => ?_, pos⟩
  specialize poles c m
  generalize β * (m + 1) = j at poles q
  have cu := (convex P).Convex.nsmul_mem (x := u ⊔ 0) (.max (.of_unit h.unit) .zero : Cvx _) j; have pu := nsmul_nonneg (le_sup_right (a := u) (b := 0)) j
  exact (o.nsmul j).kills c m (kills_of (f := j • (⟨_, h.mem.1⟩ : Deg H)) bed poles cu pu a p) (joins_one Y p (p.add cu) (le_add_of_nonneg_right pu))
    (joins_one Y p q (le_add_of_nonneg_right (nsmul_nonneg pos j))) (by rw [add_assoc, ← smul_add]; exact add_le_add le_rfl (nsmul_le_nsmul_right kill j))

end FormsAsCovers.Summit.Prime.Yoneda.Sites
