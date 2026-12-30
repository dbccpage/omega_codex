import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.CoverProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.UpperContinuousFamily
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.RegularLatticeQuotient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Diagonal (Native gauge_eq_Rk)
open Summit.Free (rows)
open Covers (Cvx In Respects total)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ} {L : Compare.Level X pull U}
  {h : (convex P).Convex} {B : ℝ → Set X.self.Fn} {m : ℝ≥0}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "𝐡" => Tests.Space.polar h

variable (h B N m) in
structure Follows {M : Y.Mod L.H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)) (A : Native X) (Φ : ℝ × ℝ → A.Sub) : Prop where
  bounded : ∃ Γ : Deg h → _, A.Lattice Γ ∧ Φ (N, N) ≤ Γ 0 ∧ 𝔤 (Γ ((N + 1 : ℝ) • 𝐡)) ⊥ ≤ .ofReal ↑(m + m)
  base ⦃a b c e : ℝ⦄ : 0 ≤ a → 0 ≤ b → 0 ≤ e → b + e < c → ∀ s ∈ B e, (Φ (a, b)).map (A.y s) ≤ Φ (a, c)
  takes ⦃u a b : ℝ × ℝ⦄ ⦃θ δ ν t : ℝ⦄ ⦃c τ β⦄ ⦃ε : ℝ≥0⦄ : a ∈ Set.Icc 0 ((N : ℝ), (N : ℝ)) → 0 ≤ b → u.1 < a.1 ∧ u.2 < a.2 → a.1 + t ≤ b.1 ∧ a.2 ≤ b.2 →
    Respects L.p R θ δ (L.row a) (L.row b) (ev c) → ν ∈ Set.Icc 0 1 → ν < θ → IsUnit τ → τ ∈ X.self.secs (ν • U) → β ∈ X.self.secs (t • U + ν • U) → ‖X.self.embed c * τ - β‖ ≤ ν →
    ((1 + ν) ^ d - 1) * m ≤ ε → 𝔤 ((Φ u).map (A.y (X.self.embed c))) (Φ b ⊔ (A.y (X.self.embed c * τ - β)).range) ≤ ε + ε + .ofReal δ

variable {r θ : ℝ} {pos : 0 < r} {v : Deg h} {M : Bool → Y.Mod L.H} {F : ∀ k, Flat fun _ => M k} (φ : ∀ k, Cover pos ((3 * d : ℝ) • Tests.Space.polar h + v).1 (Over.spread (F k).mod))

set_option maxHeartbeats 400000 in
theorem follows [NeZero d] {M' : Y.Mod L.H} {R} (lin : IsLinear (N := M') B (N + 1) R) (i : total M ⟶ M') (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => total M) (eq : h.1 = L.p.1) (cv : Cvx L.Z)
    (o : IsOffset θ v) (size : r * X.vol ((2 * N + 3 * d + 2 : ℝ) • h.1) ≤ m) : Follows N h B m R (two Y pos) ((lifts φ).family (N + 1) fun a => (R a).comap (i.app a).hom) := by
  obtain ⟨d1, N0⟩ := And.intro (Nat.one_le_cast (α := ℝ) |>.2 (NeZero.pos d)) (N.cast_nonneg (α := ℝ))
  have short {D} (c : IsConvex D) (l : D ≤ (2 * N + 3 * d + 2 : ℝ) • h.1) : r * X.vol D ≤ m := by grw [Summit.Free.vol_mono X c (Divisors.smul_mem (by positivity) h.2) l, size]
  refine ⟨?_, fun _ _ _ _ p q r s _ => (lifts φ).base (lin.comap i) thick p q r s, fun u a b θ δ ν t c τ β ε mem z lt le k one narrow unit den num near small => ?_⟩
  · have lattice := lattice_free Y pos ((N : ℝ) • 𝐡 + ((3 * d : ℝ) • 𝐡 + v))
    have twice (S : (Native.free Y pos).Sub) : 𝔤 (Submodule.pi .univ fun _ : Bool => S) ⊥ = 𝔤 S ⊥ + 𝔤 S ⊥ := by rw [← Submodule.pi_univ_bot, Gauge.pi, Fintype.sum_bool]
    have c : Cvx ((N + 1 : ℝ) • 𝐡 + ((N : ℝ) • 𝐡 + ((3 * d : ℝ) • 𝐡 + v))) := ((Cvx.polar.smul (x := 2 * N + 3 * d + 1) (by positivity)).add o.cvx).congr
    refine ⟨fun D => .pi .univ fun _ => rows Y pos (D.1 + ((N : ℝ) • 𝐡 + ((3 * d : ℝ) • 𝐡 + v)).1),
      ⟨fun _ _ s m _ k j o => lattice.maps s m (k j o), fun D => (twice _).trans_ne (ENNReal.add_ne_top.2 ⟨lattice.finite D, lattice.finite D⟩)⟩,
      inf_le_of_left_le ((range_lifts φ _).trans_le (Submodule.pi_mono fun _ _ => rows_mono pos (le_of_eq ?_))), ?_⟩
    · change (N : ℝ) • L.Q.1 + (N : ℝ) • L.Z.1 + _ = 0 + ((N : ℝ) • h.1 + _)
      rw [zero_add, ← smul_add]; exact congrArg ((N : ℝ) • · + _) eq.symm
    have k := (gauge_eq_Rk ..).trans_le ((Rk_rows (Y := Y) pos c).trans_le (ENNReal.ofReal_le_coe.2 (short c fun x => by
      change (N + 1) * h.1 x + (N * h.1 x + (3 * d * h.1 x + v.1 x)) ≤ _ * h.1 x
      linarith [o.mem.2 x])))
    rw [ENNReal.ofReal_coe_nnreal]; exact (twice _).trans_le (add_le_add k k)
  have cvx {x : ℝ} (l : x ≤ 1) : IsConvex ((L.row a - x • L.Q).1 + ((3 * d : ℝ) • 𝐡 + v).1) := by
    refine Set.mem_of_eq_of_mem (s := {D : P → ℝ | IsConvex D}) ?_ <| Divisors.add_mem (((Cvx.of (L.fixed.symm ▸ L.nef : IsConvex L.Q.1)).smul (x := a.1 + (3 * d - x)) (add_nonneg mem.1.1 (by linarith))).add
      (cv.smul (x := a.2 + 3 * d) (add_nonneg mem.1.2 (by positivity)))) o.cvx
    change _ + ((3 * d : ℝ) • h.1 + v.1) = _
    rw [congrArg ((3 * d : ℝ) • ·) eq]; push_cast; module
  have step := rows_step (Y := Y) pos (cvx one.2) (cvx zero_le_one) one.1 (add_le_add (sub_le_sub_left (smul_le_smul_of_nonneg_right one.1 lin.pos.1) _) le_rfl) (fun x => ?_)
    (short (cvx one.2) fun x => ?_) small
  · rw [zero_smul, sub_zero] at step
    refine (gauge_eq_Rk ..).trans_le (((lifts φ).takes (lin.comap i) thick lt.1 lt.2 (mem.2.trans (by simp)) z le (respects_comap i k) cv ⟨one.1, narrow⟩ unit
      (L.fixed.symm ▸ den) (L.fixed.symm ▸ num) near ?_).trans (add_le_add ?_ le_rfl))
    · rw [range_lifts, ← Submodule.pi_univ_bot, Rk.pi, Fintype.sum_bool, Rk_rows pos (cvx one.2)]; finiteness
    rw [range_lifts, range_lifts, Rk.pi, Fintype.sum_bool]; exact add_le_add step step
  all_goals
    obtain ⟨p, q, e, f, g, s, t⟩ : 0 ≤ L.Q.1 x ∧ 0 ≤ L.Z.1 x ∧ h.1 x = L.Q.1 x + L.Z.1 x ∧ 0 ≤ v.1 x ∧ v.1 x ≤ h.1 x ∧ 0 ≤ a.1 ∧ 0 ≤ a.2 :=
      ⟨lin.pos.1 x, lin.pos.2 x, congrFun eq x, o.mem.1 x, o.mem.2 x, mem.1⟩
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show (𝐡).1 x = _ from e, e]
  · have : 0 ≤ 3 * d - 1 - ν := by linarith [one.2]
    linarith [mul_nonneg one.1 (show 0 ≤ (a.1 + (3 * d - 1 - ν)) * L.Q.1 x + (a.2 + 3 * d) * L.Z.1 x + v.1 x by positivity)]
  linarith [mul_nonneg one.1 p, mul_le_mul_of_nonneg_right (show a.1 ≤ N from mem.2.1) p, mul_le_mul_of_nonneg_right (show a.2 ≤ N from mem.2.2) q,
    mul_nonneg N0 p, mul_nonneg N0 q]

set_option maxHeartbeats 400000 in
theorem joins {R} (lin : IsLinear (N := total M) B (N + 1) R) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => total M) (dom : h.1 ∈ Deg L.H) (eq : h.1 = L.p.1) (mem : θ ∈ Set.Ioc 0 1) {ζ η : ℝ≥0} (k)
    (rift : ∀ t ∈ Set.Icc (0 : ℝ) (N + 1), Exact.projectionDefect (V := fun k => (M k).obj (t • L.p)) Rk k (R (t • L.p)) ≤ ζ) (onto : ∀ j, ∀ n ≤ N, Rk ⊤ ((φ j).val ((n : ℝ) • L.p)).range ≤ η)
    (late : ∀ t ∈ Set.Icc (0 : ℝ) N, Rk (mul (Over.spread (F !k).mod) (t • L.p) ((t + θ) • L.p) 1).hom.ker ⊥ ≤ η) :
    Joins Y pos U L.Z.1 N (ζ + (η + η)) v (fun k D => ((φ k).ker (down dom (D + -(3 * d : ℝ) • 𝐡))).map (into Y pos k)) ((lifts φ).family (N + 1) R) k := by
  have ray (t : ℝ) : L.row (t, t) = t • L.p := (smul_add ..).symm
  have shift (t : ℝ) : down dom ((t + 3 * d) • 𝐡 + -(3 * d : ℝ) • 𝐡) = L.row (t, t) := by rw [ray, ← add_smul, add_neg_cancel_right]; exact Subtype.ext (congrArg (t • ·) eq)
  have top (D : Deg h) : free Y pos v k D = (rows Y pos ((down dom (D + -(3 * d : ℝ) • 𝐡)).1 + ((3 * d : ℝ) • 𝐡 + v).1)).map (into Y pos k) :=
    by rw [show (down dom (D + -(3 * d : ℝ) • 𝐡)).1 + ((3 * d : ℝ) • 𝐡 + v).1 = D.1 + v.1 from congrArg Subtype.val (show D + -(3 * d : ℝ) • 𝐡 + ((3 * d : ℝ) • 𝐡 + v) = D + v by module)]
  have inside {a x} (m : x ∈ (lifts φ).family (N + 1) R a) j := (range_lifts φ _).le m.1 j trivial
  refine ⟨fun a D z e => ?_, fun n l => ?_, fun t m => ?_⟩
  · rw [top, show down dom (D + -(3 * d : ℝ) • 𝐡) = L.row a from Subtype.ext (show D.1 + -(3 * d : ℝ) • h.1 = a.1 • L.Q.1 + a.2 • L.Z.1 by rw [e, L.fixed]; module)]
    refine ⟨le_trans ?_ ((lifts φ).le_family lin thick z), fun _ ⟨x, m, e⟩ => ⟨_, inside m k, e⟩⟩
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact into_mem φ R k (by rw [show (φ k).val _ x = 0 from m, Pi.single_zero]; exact zero_mem _)
  · rw [top, shift]
    refine (gauge_eq_Rk ..).trans_le ((Rk.anti_right (Submodule.map_mono ((lifts φ).le_family lin thick (a := (n, n)) ⟨n.cast_nonneg, n.cast_nonneg⟩))).trans ((onto_pre φ R k).trans ?_))
    rw [ray, Fintype.sum_bool]; exact add_le_add (rift n ⟨n.cast_nonneg, by norm_cast; omega⟩) (add_le_add (onto _ n l) (onto _ n l))
  have lt := lt_add_of_pos_right t mem.1
  have first := (ker_pre φ R k).trans (rift (t + θ) ⟨m.1.trans lt.le, add_le_add m.2 mem.2⟩)
  have second := (Rk.map_le (into Y pos !k) ..).trans (((φ !k).late (a := t • L.p) (b := (t + θ) • L.p) (smul_le_smul_of_nonneg_right lt.le (add_nonneg lin.pos.1 lin.pos.2))).trans (late t m))
  rw [Submodule.map_inf _ (into_injective _)] at second
  rw [← Rk.closure_left, Rk.closure_inf] at first
  rw [shift, ray]
  refine (gauge_eq_Rk ..).trans_le ((Rk.triangle ..).trans (add_le_add ((Rk.inf_le_add ..).trans (add_le_of_nonpos_of_le (Rk.eq_zero fun x o => ?_).le
    ((Rk.mono_left (inf_le_inf ?_ (Rk.le_closure _))).trans first))) (le_add_left (b := (η : ℝ≥0∞)) second)))
  · exact ⟨_, ray t ▸ inside o.1 !k, eq_into k o.2⟩
  exact ray _ ▸ (lifts φ).family_le (b := (t + θ, t + θ)) lt lt ⟨add_le_add m.2 mem.2, add_le_add m.2 mem.2⟩

end FormsAsCovers.Summit.Robustness.RegularPairs
