import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Depth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair
open Grand.Limit (Divisors)
open Products.Lat (Divides unit)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P : Type} [OpField F] [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b f g o : Deg H} {B : Ground} {A : B.Tame tripleUltrafilter}
  (c : B.Cell tripleUltrafilter) (m : ℕ) {φ : X.E n₀} {x : Up F} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A}
  {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))
local notation "𝐡" => Tests.Space.polar H

section
local notation "𝐬" => size c m R

theorem hasValue (h : T.IsMonomial φ x) (loc : QuaternionForms.move T.free x ∈ N.ring) : HasValue c m R x (c.loc m (N.Φ (QuaternionForms.move T.free x))) := fun _ _ _ _ k p q e => Matrix.ext fun i j =>
  (Matrix.mul_diagonal ..).trans (((N.splits.loc c m).map_mul ⟨_, N.splits.mem_ring.2 ((inner R).isLocal p i j)⟩ ⟨_, N.splits.mem_ring.2 (N.mem_ring.1 loc)⟩).symm.trans
    (congrArg (c.loc m) (congrFun₂ (act_mirrored R k p q h.mirrored e) i j)))

variable [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (reg : IsRegular M) (base : Grand.Limit.IsConvex o.1) (big : X.IsBig H) (thick : (inner R).IsThick)
include reg base big thick

set_option maxHeartbeats 400000 in
theorem size_value (h : IsPoles f φ) {u} (val : HasValue c m R x u) (mono : T.IsMonomial φ x) (k : Grand.Limit.IsConvex (a - f).1) : 𝐬 (a + f) (a + f) ≤ 𝐬 a (a + f) := by
  have p : Grand.Limit.IsConvex a.1 := sub_add_cancel a f ▸ k.add h.isConvex
  obtain ⟨j, jx⟩ := h.joins Y p
  obtain ⟨w, l⟩ := size_le c m R reg (h.divides Y) (by rw [one_smul, add_sub_right_comm]; exact k.add base) h.isConvex rfl p
  refine le_of_forall_pos_le_add fun ε z => ?_
  obtain ⟨θ, q, low, high⟩ := (eventually_mem_nhdsWithin.and ((eventually_thick c m R thick p (half_pos z)).and (eventually_thick c m R thick j.2 (half_pos z)))).exists
  obtain ⟨σ, β, s, t, eq⟩ := mono.exists_ratio big q
  obtain ⟨⟨s, -, onto⟩, ⟨s', inj, -⟩, t, -⟩ := And.intro (low s.1 s.2) (And.intro (high s.1 s.2) (low t.1 t.2))
  have i := (h.joins Y s.2).1
  rw [add_right_comm] at i
  have each : ∀ k, ∃ y : Matrix (Fin ((inner R).n (a + θ • 𝐡))) (Fin ((inner R).n a)) (Op (c.Λ m).L),
      (inner R).on c m (a + θ • 𝐡) (a + f + θ • 𝐡) 1 * y = (inner R).on c m (a + f) (a + f + θ • 𝐡) σ * (inner R).on c m a (a + f) fun _ => unit Y (![0, φ] k) :=
    Fin.forall_fin_two.2 ⟨⟨_, (Inner.on_mul _ N.splits c m s i).trans (.trans (by simp) ((Inner.on_mul _ N.splits c m j s').symm.trans (by simp; rfl)))⟩,
      (inner R).on c m a (a + θ • 𝐡) β * Matrix.diagonal fun _ : Fin ((inner R).n a) => u, by
        rw [← Matrix.mul_assoc, Inner.on_mul _ N.splits c m t i, val (by
          rw [add_assoc, add_sub_cancel_left]; exact h.isConvex.add ((convex P).Convex.smul_mem (le_of_lt q) H.2)) (i.mul t) (s'.mul jx) (by simpa only [mul_one, one_mul] using eq)]
        exact (Inner.on_mul _ N.splits c m jx s').symm⟩
  choose y each using each
  have last := rk_frobenius ((inner R).on c m (a + f) (a + f + θ • 𝐡) σ) ((inner R).on c m (a + f) (a + f) 1) (∑ j, (inner R).on c m a (a + f) (fun _ => unit Y (![0, φ] j)) * w j)
  rw [Inner.on_mul _ N.splits c m (.one j.2) s', mul_one] at last
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, ← each, fun k => Inner.on_mul (inner R) N.splits c m (s := fun _ => unit Y (![0, φ] k))
    ⟨p, j.2, fun _ => (add_sub_cancel_left a f).symm ▸ (h.divides Y).mem k⟩ (.one j.2), one_mul] at last
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum] at last
  grw [Mx.rk_mul_le_left] at last
  have x := (rk_trans c m R s i).2.2; have y := (rk_trans c m R j s').1
  simp only [one_mul, mul_one] at x y; unfold size at *; linarith

theorem exists_inverse_of_local (h : IsPoles f φ) (mono : ∀ t : ℚ, ∃ x, T.IsMonomial (t • φ) x ∧ QuaternionForms.move T.free x ∈ N.ring) (p : Grand.Limit.IsConvex a.1) :
    ∃ w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n (a + f))) (Op (c.Λ m).L),
      w * (inner R).on c m a (a + f) 1 = (inner R).on c m a a 1 ∧ (inner R).on c m a (a + f) 1 * w = (inner R).on c m (a + f) (a + f) 1 := by
  have j := (h.joins Y p).1
  suffices k : ∀ ε > 0, 𝐬 (a + f) (a + f) = 𝐬 a a ∧ 𝐬 a a ≤ 𝐬 a (a + f) + ε from
    have l := le_of_forall_pos_le_add (k · · |>.2)
    exists_inverse_of_rk (by rw [Inner.on_mul _ N.splits c m (.one p) j, mul_one]) (by rw [Inner.on_mul _ N.splits c m j (.one j.2), mul_one]) l ((k 1 one_pos).1.trans_le l)
  intro ε z
  obtain ⟨⟨θ, pos, near⟩, r, -, dom⟩ := And.intro (eventually_mem_nhdsWithin.and (eventually_thick c m R thick p z)).exists f.2
  obtain ⟨k, many⟩ := exists_lt_nsmul (show 0 < θ from pos) r
  obtain ⟨g, root, rfl, small⟩ : ∃ g, IsPoles g ((k + 1 : ℚ)⁻¹ • φ) ∧ (k + 1) • g = f ∧ Grand.Limit.IsConvex (θ • 𝐡 - g).1 :=
    ⟨(k + 1 : ℝ)⁻¹ • f, funext fun p => by rw [Submodule.coe_smul, h]; simp [Val.map_rat, mul_max_of_nonneg _ _ (show 0 ≤ (k + 1 : ℝ)⁻¹ by positivity)],
      by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)], by
        rw [show θ • 𝐡 - (k + 1 : ℝ)⁻¹ • f = (k + 1 : ℝ)⁻¹ • (r • 𝐡 - f + ((k + 1) * θ - r) • 𝐡) by match_scalars <;> field_simp; ring]
        exact (convex P).Convex.smul_mem (by positivity) (add_mem dom ((convex P).Convex.smul_mem (by rw [nsmul_eq_mul] at many; linarith [show 0 < θ from pos]) H.2))⟩
  obtain ⟨x, mono, loc⟩ := mono (k + 1)⁻¹
  have step {a : Deg H} (p : Grand.Limit.IsConvex a.1) := size_value (a := a + g) c m R reg base big thick root (hasValue c m R mono loc) mono (by rwa [add_sub_cancel_right])
  have same {a : Deg H} (p : Grand.Limit.IsConvex a.1) : 𝐬 (a + g) (a + g) = 𝐬 a a := by
    have q := (root.joins Y p).1.2
    linarith [step p, (size_trans c m R (.one q) (root.joins Y q).1).1, size_pencil c m R reg base (root.divides Y) root.isConvex p, size_mono c m R reg base root p]
  have all (k : ℕ) : Joins a (a + k • g) (1 : I → Y.Ring) ∧ 𝐬 (a + k • g + g) (a + k • g + g) = 𝐬 a a ∧ 𝐬 a a ≤ 𝐬 a (a + k • g + g) + ε := by
    induction k with
    | zero =>
      obtain ⟨s, mem, u, -⟩ := Free.exists_scalar Y small
      have i := (root.joins Y p).1
      have t : Joins (a + g) (a + θ • 𝐡) fun _ : I => s := ⟨i.2, p.add ((convex P).Convex.smul_mem (le_of_lt pos) H.2), fun _ => by rwa [add_sub_add_left_eq_sub]⟩
      rw [zero_smul, add_zero]
      exact ⟨.one p, same p, (near (add_sub_cancel_left a (θ • 𝐡) ▸ (t.mul i).mem) (by rw [mul_one, ← steady_apply]; exact u.map _)).2.1.trans (add_le_add (rk_trans c m R i t).1 le_rfl)⟩
    | succ k ih =>
      have i := mul_one (1 : I → Y.Ring) ▸ (root.joins Y ih.1.2).1.mul ih.1
      rw [succ_nsmul, ← add_assoc]
      exact ⟨i, (same i.2).trans ih.2.1, by linarith [step ih.1.2, same i.2, (size_trans c m R i (root.joins Y i.2).1).2.2, ih.2.2]⟩
  rw [succ_nsmul, ← add_assoc]; exact (all k).2

end

variable (f) in
structure IsOpen : Prop where
  cvx : Cvx f.1
  nonneg : 0 ≤ f.1
  le (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → size c m R a a ≤ size c m R a (a + f) ∧ size c m R (a + f) (a + f) ≤ size c m R a (a + f)

variable (Y) in
theorem joins_one (p : Cvx a.1) (q : Cvx b.1) (l : a.1 ≤ b.1) : Joins a b (1 : I → Y.Ring) := ⟨p, q, fun _ => Y.all.one (sub_nonneg.2 l)⟩

variable {R}

theorem IsOpen.joins (h : IsOpen f R) (p : Cvx a.1) : Joins a (a + f) (1 : I → Y.Ring) := joins_one Y p (p.add h.1) (le_add_of_nonneg_right h.2)

theorem isOpen_of (h : IsPoles f φ) (inv : ∀ (c : B.Cell tripleUltrafilter) m (a : Deg H), Cvx a.1 → ∃ w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n (a + f))) (Op (c.Λ m).L),
    w * (inner R).on c m a (a + f) 1 = (inner R).on c m a a 1 ∧ (inner R).on c m a (a + f) 1 * w = (inner R).on c m (a + f) (a + f) 1) : IsOpen f R :=
  ⟨h.isConvex, h ▸ le_sup_right, fun c m a k => let ⟨_, x, y⟩ := inv c m a k; ⟨(congrArg Mx.rk x).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk y).ge.trans (Mx.rk_mul_le_left ..)⟩⟩

theorem IsOpen.zero : IsOpen 0 R := ⟨.zero, le_rfl, by simp⟩

theorem IsOpen.add (h : IsOpen f R) (k : IsOpen g R) : IsOpen (f + g) R := ⟨h.1.add k.1, add_nonneg h.2 k.2, fun c m a p => by
  have i := h.joins p; have j := k.joins i.2; have x := h.le c m p; have y := k.le c m i.2
  have := (size_trans c m R i j).2.2
  rw [← add_assoc]; constructor <;> linarith [x.1, x.2, y.1, y.2]⟩

theorem IsOpen.nsmul (h : IsOpen f R) (k : ℕ) : IsOpen (k • f) R := by induction k with | zero => simpa using .zero | succ k x => exact succ_nsmul f k ▸ x.add h

theorem IsOpen.of_le (h : IsOpen g R) (k : Cvx f.1) (pos : 0 ≤ f.1) (l : f.1 ≤ g.1) : IsOpen f R := ⟨k, pos, fun c m a p => by
  have i := joins_one (b := a + f) Y p (p.add k) (le_add_of_nonneg_right pos)
  have j := joins_one (b := a + g) Y i.2 (p.add h.1) (add_le_add le_rfl l)
  have e := joins_one Y j.2 (h.joins i.2).2 (add_le_add (le_add_of_nonneg_right pos) le_rfl)
  have x := h.le c m p
  constructor <;> linarith [x.1, x.2, (size_trans c m R i j).1, (h.le c m i.2).1, (size_trans c m R j e).1, (size_trans c m R j (.one j.2)).2.1]⟩

theorem IsOpen.kills (h : IsOpen g R) {e} (zero : (inner R).on c m a e 1 = 0) (i : Joins a e (1 : I → Y.Ring)) (j : Joins a b (1 : I → Y.Ring)) (l : e.1 ≤ (b + g).1) :
    (inner R).on c m a b 1 = 0 := Mx.rk_eq_zero.1 <| (Mx.rk_nonneg _).antisymm' <| show size c m R a b ≤ 0 by
  linarith [(size_trans c m R j (h.joins j.2)).2.2, (h.le c m j.2).1, (size_trans c m R i (joins_one Y i.2 (h.joins j.2).2 l)).1, show size c m R a e = 0 from Mx.rk_eq_zero.2 zero]

section
variable {K : Type} [Ring K] {k l : ℕ} {U : Matrix (Fin k) (Fin l) K} {V Z : Matrix (Fin l) (Fin k) K} {p : Matrix (Fin k) (Fin k) K} {q : Matrix (Fin l) (Fin l) K}

theorem inverse_of_unit (uv : U * V = p) (vu : V * U = q) (pu : p * U = U) (zp : Z * p = Z) (qz : q * Z = Z) (h : IsUnit (U * Z + (1 - p))) :
    ∃ W : Matrix (Fin k) (Fin l) K, W * Z = p ∧ Z * W = q := by
  obtain ⟨u, e⟩ := h
  have pp : p * p = p := by nth_rw 2 [← uv]; rw [← Matrix.mul_assoc, pu, uv]
  have x : U * Z = u.1 * p := by simp [e, add_mul, sub_mul, Matrix.mul_assoc, zp, pp]
  have y : U * Z = p * u.1 := by simp [e, mul_add, mul_sub, ← Matrix.mul_assoc, pu, pp]
  refine ⟨u⁻¹.1 * U, by rw [Matrix.mul_assoc, x, u.inv_mul_cancel_left], ?_⟩
  rw [← qz, ← vu, Matrix.mul_assoc V, y, Matrix.mul_assoc, ← Matrix.mul_assoc _ u⁻¹.1, u.mul_inv_cancel_right, pu]

theorem unit_of_inverse (ψ : K →+* F) (uv : U * V = p) (pu : p * U = U) {w : Matrix (Fin k) (Fin l) F} (h : w * Z.map ψ = p.map ψ) (z : V * U * Z = Z) :
    IsUnit ((U * Z + (1 - p)).map ψ) := by
  have pp : p * p = p := by nth_rw 2 [← uv]; rw [← Matrix.mul_assoc, pu, uv]
  have y : p * (U * Z + (1 - p)) = U * Z := by simp [mul_add, mul_sub, ← Matrix.mul_assoc, pu, pp]
  have : (w * (V * p).map ψ + (1 - p).map ψ) * (U * Z + (1 - p)).map ψ = 1 := by
    rw [add_mul, Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc, sub_mul, y, ← Matrix.mul_assoc, z, h, ← Matrix.map_add _ ψ.map_add]; simp
  exact Mx.isUnit_iff_rk.2 ((Mx.rk_le_rows _).antisymm (Mx.rk_one.ge.trans ((congrArg Mx.rk this).ge.trans (Mx.rk_mul_le_right ..))))

end

variable (N) in
abbrev tame : Subring (Up F) := N.ring ⊓ A.ι.toRingHom.range.comap N.Φ

theorem const_mem (x) : emb (Up Y.C) (Up F) x ∈ N.tame := ⟨N.mem_ring.2 (N.isLocal (N.order.const x)), N.const x⟩

include c in
theorem isUnit_tame {k} (q : Matrix (Fin k) (Fin k) N.tame) (h : ∀ c m, IsUnit (q.map ((N.hom c m).comp (Subring.inclusion inf_le_left)))) : IsUnit q := by
  obtain rfl | _ := eq_zero_or_neZero k
  · exact isUnit_of_subsingleton _
  obtain ⟨W, w, sq, e⟩ := exists_fold (Up Y.C) (q.map N.tame.subtype)
  obtain ⟨V, y, sq, e⟩ : ∃ (V : Matrix _ _ N.tame) (y : N.tame), V * V = 1 ∧ V * q * V = Matrix.diagonal fun _ => y := by
    refine ⟨.of fun i j => ⟨_, const_mem (W i j)⟩, ⟨∑ p : Fin k × Fin k, q p.1 p.2 * emb _ (Up F) (w p), sum_mem fun _ _ => mul_mem (Subtype.prop _) (const_mem _)⟩,
      Matrix.map_injective N.tame.subtype_injective ?_, Matrix.map_injective N.tame.subtype_injective ?_⟩ <;> beta_reduce
    · rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact sq
    · rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]; exact e
  have cell (c : B.Cell tripleUltrafilter) (m) : ‖c.loc m (N.Φ y)‖ = 1 := (mul_eq_left₀ (by simp [NeZero.ne])).1 ((rk_folded _ sq e).symm.trans (Mx.isUnit_iff_rk.1 (h c m)))
  have full : ‖N.Φ y‖ = 1 := (Laurent.rank_le_one _).antisymm ((cell c 0).ge.trans (show ‖N.splits.loc c 0 ⟨N.Φ y, N.splits.mem_ring.2 (N.mem_ring.1 y.2.1)⟩‖ ≤ _ by apply norm_loc_le))
  obtain ⟨u, eq⟩ := isUnit_iff_rank.2 ((N.norm_Φ y).symm.trans full)
  obtain ⟨z, (same : A.ι z = _)⟩ := y.2.2
  obtain ⟨v, rfl⟩ := isUnit_iff_rank.2 ((A.ι.rank_map z).symm.trans (same ▸ full))
  have unit : IsUnit y := ⟨⟨y, ⟨u⁻¹.1, N.mem_ring.2 (.of_mul N.splits (y := N.Φ y) (by rw [← map_mul, ← eq, u.inv_mul]; exact N.mem_ring.1 (one_mem _)) (N.mem_ring.1 y.2.1)
    fun c m => isUnit_iff_rank.2 (cell c m)), v⁻¹.1, left_inv_eq_right_inv (a := N.Φ y) (by rw [← same]; exact (map_mul A.ι ..).symm.trans (by simp))
      (by rw [← map_mul, ← eq, u.mul_inv, map_one])⟩, Subtype.ext (u.mul_inv_of_eq eq), Subtype.ext (u.inv_mul_of_eq eq)⟩, rfl⟩
  have inv : IsUnit V := ⟨⟨V, V, sq, sq⟩, rfl⟩
  rw [← inv.mul_left_iff, ← inv.mul_right_iff, e]; exact unit.map (Matrix.scalar _)

include c in
set_option maxHeartbeats 800000 in
theorem IsOpen.exists_local (h : IsOpen f R) (k : Cvx a.1) : ∃ W : Matrix (Fin (n a)) (Fin (n (a + f))) (Op A.L), (∀ i j, W i j ∈ (inner R).ring N.splits) ∧
    letI Z : Matrix (Fin (n (a + f))) (Fin (n a)) (Op A.L) := (inner R).act a (a + f) 1
    @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid W Z = (inner R).act a a 1 ∧
      @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid Z W = (inner R).act (a + f) (a + f) 1 := by
  have j := h.joins k
  have inv (c m) := exists_inverse_of_rk (z := (inner R).on c m a (a + f) 1) (by rw [Inner.on_mul _ N.splits c m (.one k) j, mul_one])
    (by rw [Inner.on_mul _ N.splits c m j (.one j.2), mul_one]) (h.le c m k).1 (h.le c m k).2
  generalize a + f = b at j inv
  obtain ⟨ρ, val⟩ : ∃ ρ : N.tame →+* Op A.L, ∀ x, A.ι (ρ x) = N.Φ x := by
    choose ρ e using fun x : N.tame => show ∃ z, A.ι z = N.Φ x from x.2.2
    refine ⟨.mk' ⟨⟨ρ, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, e⟩ <;> apply A.ι.injective <;> simp [e]
  have inj {α β : Type} := Matrix.map_injective (m := α) (n := β) (f := ρ) fun x y e => Subtype.ext <| sub_eq_zero.1 <| norm_eq_zero.1 <| by
    rw [← N.norm_Φ, map_sub, ← val, ← val, e, sub_self, norm_zero]
  let κ : Up Y.C →+* N.tame := (emb (Up Y.C) (Up F)).toRingHom.codRestrict _ const_mem
  let Z : Matrix _ _ N.tame := .of fun x y => ⟨_, Row.mat_mem (R a k) (R b j.2) j x y⟩
  have ez : Z.map ρ = (inner R).act a b 1 := Matrix.ext fun x y => A.ι.injective ((val _).trans (congrFun₂ (ι_act R j) x y).symm)
  have one {a : Deg H} (k : Cvx a.1) : ∃ p : Matrix (Fin (n a)) (Fin (n a)) (Up Y.C), p * p = p ∧ Mx.rk p = Mx.rk (R a k).P ∧ (p.map κ).map ρ = (inner R).act a a 1 := by
    have e : (((R a k).U * (R a k).P * (R a k).V).map κ).map ρ = (inner R).act a a 1 :=
      Matrix.ext fun x y => A.ι.injective ((val _).trans (congrFun₂ ((ι_act R (.one k)).trans (congrArg (Matrix.map · N.Φ) (R a k).mat_one)) x y).symm)
    exact ⟨_, by simp only [mul_assoc]; simp only [← mul_assoc (R a k).V, Row.inv, ← mul_assoc (R a k).P, (R a k).idem],
      (Mx.rk_map (φ := ρ.comp κ) (norm_hom _) _).symm.trans ((congrArg Mx.rk e).trans (rk_one R k)), e⟩
  obtain ⟨⟨p, pp, x, ep⟩, q, qq, y, eq⟩ := And.intro (one k) (one j.2)
  obtain ⟨U, V, uv, vu, pu, qv⟩ := Mx.exists_equivalent pp qq (x.trans (.trans ((inv c 0).elim fun _ w => rk_eq R c j w.1 w.2) y.symm))
  have zp : Z * p.map κ = Z := inj (by beta_reduce; rw [Matrix.map_mul, ez, ep]; exact ((inner R).mul (.one k) j).trans (congrArg _ (mul_one _)))
  have qz : q.map κ * Z = Z := inj (by beta_reduce; rw [Matrix.map_mul, ez, eq]; exact ((inner R).mul j (.one j.2)).trans (congrArg _ (mul_one _)))
  have map {α β γ : Type} [Fintype β] {U : Matrix α β (Up Y.C)} {V : Matrix β γ (Up Y.C)} {p : Matrix α γ (Up Y.C)}
      (e : U * V = p) : U.map κ * V.map κ = p.map κ := by rw [← e, Matrix.map_mul]
  obtain ⟨W, left, right⟩ := inverse_of_unit (map uv) (map vu) (map pu) zp qz <| isUnit_tame c _ fun c m => by
    obtain ⟨w, l, -⟩ := inv c m
    generalize e : (N.hom c m).comp (Subring.inclusion inf_le_left) = ψ
    have see {α β : Type} (x : Matrix α β N.tame) : c.mat m (x.map ρ) = x.map ψ := e ▸ Matrix.ext fun _ _ => congrArg (c.loc m) (val _)
    rw [Inner.on, Inner.on, ← ez, ← ep] at l; erw [see, see] at l
    exact unit_of_inverse ψ (map uv) (map pu) l (by rw [map vu, qz])
  refine ⟨W.map ρ, fun x y => (inner R).mem_ring.2 ?_, ?_⟩
  · rw [Matrix.map_apply, val]; exact ⟨N.mem_ring.1 (W x y).2.1, N.fixed _⟩
  rw [← ez, ← ep, ← eq, ← left, ← right]; exact ⟨Matrix.map_mul.symm, Matrix.map_mul.symm⟩

variable (R) in
def poles : (inner R).Poles N.splits where
  Mem u y := IsOpen u R ∧ y = 1
  one := ⟨.zero, rfl⟩
  mul x y := ⟨x.1.add y.1, by rw [x.2, y.2, mul_one]⟩
  isConvex x := x.1.1
  sec x := x.2 ▸ Y.all.one x.1.2
  inv := by rintro _ _ _ ⟨h, rfl⟩ k; exact h.exists_local c k

end FormsAsCovers.Summit.Prime.Yoneda.Sites
