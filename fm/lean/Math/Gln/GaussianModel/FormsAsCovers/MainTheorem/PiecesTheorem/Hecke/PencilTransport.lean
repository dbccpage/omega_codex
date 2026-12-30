import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (polar sup_div inf_div)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Set P} {Z U u υ f A A' v : P → ℝ} {r C δ : ℝ} {L : List (P → ℝ)} {ξ : Tests.Poly P}

theorem eventually_of_choice {I α : Type*} {l : Filter I} {A Φ : I → α → Prop} (ne : ∀ i, ∃ x, A i x) (h : ∀ x : I → α, (∀ i, A i (x i)) → ∀ᶠ i in l, Φ i (x i)) :
    ∀ᶠ i in l, ∀ ⦃x⦄, A i x → Φ i x := by
  choose x a k using fun i => show ∃ x, A i x ∧ (Φ i x → ∀ ⦃y⦄, A i y → Φ i y) by have := ne i; clear h; grind
  exact (h x a).mono k

theorem dominates_add (h : (convex P).Dominates A u) (k : (convex P).Dominates A' v) : (convex P).Dominates (A + A') (u + v) :=
  ⟨add_add_add_comm A u A' v ▸ add_mem h.1 k.1, add_sub_add_comm A A' u v ▸ add_mem h.2 k.2⟩

theorem dominates_self (c : u ∈ (convex P).Convex) : (convex P).Dominates u u := ⟨add_mem c c, sub_self u ▸ zero_mem _⟩

theorem dominates_neg (h : (convex P).Dominates A u) : (convex P).Dominates A (-u) := ⟨h.2, sub_neg_eq_add A u ▸ h.1⟩

theorem dominates_abs (m : u ∈ units P) : (convex P).Dominates |u| (u ⊔ 0) :=
  (dominates_self ((convex P).sup_mem (unit_convex m) (zero_mem _))).mono <| by
    convert (convex P).sup_mem (unit_convex (neg_mem m)) (zero_mem _) using 1; exact sub_eq_of_eq_add' (posPart_add_negPart u).symm

theorem slow_dominates (m : u ∈ units P) (lines : ∀ v ∈ υ :: L, v ∈ units P) :
    (convex P).Dominates (slow u υ L) ((υ ⊔ 0) ⊓ (u ⊔ 0)) ∧ ∀ v ∈ L, (convex P).Dominates (slow u υ L) (v ⊔ 0) := by
  classical
  have sum {v} (o : v ∈ υ :: L) : (convex P).Dominates ((υ :: L).map abs).sum (v ⊔ 0) := (dominates_abs (lines v o)).mono <| by
    rw [← List.sum_map_erase abs o, add_sub_cancel_left]
    exact list_sum_mem (List.forall_mem_map.2 fun _ o => (dominates_abs (lines _ (List.mem_of_mem_erase o))).convex)
  have wall := (convex P).sup_mem (unit_convex m) ((convex P).sup_mem (unit_convex (lines υ (.head _))) (zero_mem _))
  refine ⟨?_, fun v o => (sum (.tail _ o)).mono (by convert add_mem (dominates_abs m).convex wall using 1; rw [slow]; abel)⟩
  convert dominates_add (dominates_add (dominates_abs m) (sum (.head _))) (dominates_neg (dominates_self wall)) using 1
  · rfl
  · ext; dsimp; clear * -; grind

namespace Class
variable {c : Class Z}

variable (c) in
def Times (D : P → ℝ) (ξ : Tests.Poly P) : Prop :=
  ∀ᶠ T in (whole P).rich, ∀ ⦃χ t⦄, T.Additive (fun _ => True) χ → c.Gives T χ t → ∀ M, T.res D t M = T.op ξ χ M

variable (X L) in
theorem Times.value {D} (k : c.Times D ξ) : ∀ᶠ H in polars P, ∀ {Y : X.Over} {N t}, c.Gives (theory H Y) ((theory H Y).op (points N L) euler) t →
    ∀ E, value (polyTest d H ξ L N) E = N * (theory H Y).res D t (ob E) := (polars_true X (eventually_theories_of_rich k)).mono fun H k Y _ _ g E => by
  rw [value_poly, k Y ((thick_top (T := theory H Y)).additive_op (sized_euler .polar).1 _) g]

variable (X L) in
theorem PolynomialsVanishOn.model {F} (k : c.PolynomialsVanishOn d F) : ∀ᶠ H in polars P, ∀ (Y : X.Over) N, ∃ t, c.Gives (theory H Y) ((theory H Y).op (points N L) euler) t ∧
    ∀ M, (theory H Y).LiesOn Z M → (theory H Y).LiesOn F M → t M = 0 :=
  (polars_true X k).mono fun H k Y _ => k Y ((thick_liesOn Z).exists_op ((Y.all.cox H).isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.regular H) _) _).choose_spec

theorem PolynomialsVanishOn.mono {F F'} (k : c.PolynomialsVanishOn d F) (dZ : Z ∈ (whole P).Div) (dF : F' ∈ (whole P).Div) (l : Within Z F' F) : c.PolynomialsVanishOn d F' :=
  (Eventually.and k (eventually_theories_of_rich (Space.eventually_inf dZ dF))).mono fun _ k _ _ t => (k.1 t).imp fun _ g => ⟨g.1, fun M a b => g.2 M a (on_right M (l.liesOn M (k.2 M a b)))⟩

set_option maxHeartbeats 1600000 in
theorem vanishes_unit (node : IsNode Ω Z) (dies : c.PolynomialsVanishOn d (u - r • Z)) (pos : 0 ≤ r) (unit : u ∈ units P) (lines : ∀ v ∈ υ :: L, v ∈ units P)
    (times : c.Times ((υ ⊔ 0) ⊓ r • Z) ξ) (cf : IsConvex f) (apart : f ⊓ Z = 0) (moves : Transports X C δ) (C0 : 0 ≤ C) (δ0 : 0 < δ) : ∀ᶠ H in polars P, X.IsBig H.1 →
      IsPencil X H (slow u υ L) f → ∀ ⦃B G a b : Deg H⦄, B ∈ nefs H → G.1 = (u - υ ⊔ 0) ⊔ 0 → a.1 = slow u υ L → b.1 = f → (∃ x ≥ (1 : ℝ), Dom (X.self.all.rich H) (x • B) (a + b)) →
        Vanishes X (polyTest d H ξ L) B G := by
  have dZ := node.div; have du := Space.mem_div (unit_convex unit); have dυ := Space.mem_div (unit_convex (lines υ (.head _)))
  have dD : (υ ⊔ 0) ⊓ (u ⊔ 0) ∈ (whole P).Div := by divisor
  have pD : 0 ≤ (υ ⊔ 0) ⊓ (u ⊔ 0) := le_inf le_sup_right le_sup_right
  have dE := inf_div dD ((whole P).Div.smul_mem r dZ)
  have pE := le_inf pD (smul_nonneg pos node.nonneg)
  obtain ⟨ζ, poly⟩ := c.exists_poly dZ dE pE pos inf_le_right
  obtain ⟨wall, dom⟩ := slow_dominates unit lines
  filter_upwards [times.value X L, Times.value X L poly, dies.model X L, c.exists_norm X node, polars_sized X (isTest_point node unit pos dD pD inf_le_right),
    polars_true X (eventually_theories_of_rich (res_eq_on (D := (υ ⊔ 0) ⊓ r • Z) (G := (u - υ ⊔ 0) ⊔ 0) (by divisor) dE (by divisor) pE (inf_le_inf_right _ inf_le_left)
      fun p => by dsimp; clear * -; grind)), polars_true X (eventually_theories_of_rich (Space.eventually_inf (Space.mem_div (Y := whole P) cf) dZ)), polars_mem dD, polars_mem dE,
    (eventually_all_finite L.finite_toSet).2 fun v m => polars_mem (dom v m).div]
    with H val val' ex norm point same inf mD mE mL big pencil B G a b nef eG ea eb ⟨x, x0, abs⟩
  choose t gives zero using ex
  obtain ⟨e, e0, norm⟩ := norm 1 one_pos
  have c1 := one_le_supportFrameCostConst d
  obtain ⟨q, ⟨g, lim, near⟩, q₁, q₂⟩ := ((pencil ea eb).and (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop δ⁻¹).and
    (eventually_ge_atTop (20 * supportFrameCostConst d)⁻¹⁻¹)))).exists
  have na : a ∈ nefs H := show a.1 ∈ (convex P).Convex from ea ▸ wall.convex
  have nb : b ∈ nefs H := show IsConvex b.1 from eb ▸ cf
  have pb : 0 ≤ b.1 := eb ▸ apart.ge.trans inf_le_left
  have am (Y : X.Over) (N) : IsAmple (Y.all.rich H) (polar H + N • a + q • g N • b) := (IsAmple.polar.add (nsmul_mem na N)).add (nsmul_mem (nsmul_mem nb _) q)
  have small {y : ℝ} (p : 0 < y) (l : y⁻¹ ≤ q) (N) : Dom (X.self.all.rich H) (y • (polar H + N • a + q • g N • b)) (g N • b) :=
    ((Dom.of_abs (A := X.self.all.rich H) (nsmul_mem nb (g N)) (abs_one.trans_le ((inv_le_iff_one_le_mul₀ p).1 l))).add
      (.zero ((nefs H).smul_mem p.le ((nefs H).add_mem (x := polar H) H.2 (nsmul_mem na N))))).congr
  obtain ⟨n, price⟩ := price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  have deep {D a'} (l : ∀ N (Y : X.Over) (E : Y.Cx H), IsFine (D N) (polar H + N • a + q • g N • b) E →
      |value (polyTest d H ζ L N) E| ≤ a' * size (polar H + N • a + q • g N • b) E) :
      Deep X (H := fun _ => H) atTop (polyTest d H ζ L) D (fun N => polar H + N • a + q • g N • b) a' := .of_linear fun ε p =>
    ⟨0, fun _ _ => .of_forall fun N Y E f => (l N Y E f).trans (by simpa [add_mul] using mul_nonneg p.le (size_nonneg _ E))⟩
  have key {ε ω} := moves.modulus C0 (ε := ε) (ω := ω) (D := fun _ => ∅) (A := ((2 * 1) ^ n) ^ 2 * (e * ((2 * 1) ^ n) ^ L.length * ((2 * 1) ^ Cox.const d 0) ^ 2))
    (.of_forall fun N => ⟨big, am _ N, by rintro _ (rfl | ⟨⟨⟩⟩); exact ⟨nsmul_nonneg pb _, _, rfl, small δ0 q₁ N⟩⟩) near (by positivity) le_rfl
    (deep fun N Y E _ => by
      have k {v} (m : v ∈ Deg H) (l : (convex P).Dominates (slow u υ L) v) : (sized (am Y N)).Dom 1 ((N : ℝ) • v) := sized_dom (g := (N : ℝ) • ⟨v, m⟩) _ <|
        ((Dom.smul (A := Y.all.rich H) (h := a) (g := ⟨v, m⟩) (show (convex P).Dominates a.1 v from ea ▸ l) N.cast_nonneg).add
          (.zero ((nefs H).add_mem (x := polar H) H.2 (nsmul_mem (nsmul_mem nb (g N)) q)))).congr
      rw [val' (gives Y N), ← price (sized (am Y N)) rfl, ← size_out]
      exact point (am Y N) (norm (am Y N) (show _ ∈ nefs H by convert add_mem (nsmul_mem na N) (nsmul_mem (nsmul_mem nb (g N)) q) using 1; module)
        ((isTest_points (sized_euler _) le_rfl fun v m => k (mL v m) (dom v m)).mono fun _ _ => trivial) (gives Y N)) (zero Y N) 1 le_rfl N (k mD wall) _)
    (deep fun N Y E fine => by
      have on : (theory H Y).LiesOn (g N • b).1 (ob E) := killed_liesOn (nsmul_nonneg pb _)
        (Small.killed (small (by positivity) q₂ N) (am _ N) (nsmul_nonneg pb _) (insert_empty_eq (β := Set (P → ℝ)) (g N • b).1 ▸ fine))
      rw [← Nat.cast_smul_eq_nsmul ℝ, Submodule.coe_smul, eb] at on
      rw [val' (gives Y N), (thick_liesOn f).res_congr (s := 0) ⟨(div_theory H Y).ge mE, pE⟩ (fun M x y => (gives Y N).1.zero (on_right M y).of_smul
        ((inf Y M x (on_right M y).of_smul).mass_eq apart.le)) on.of_smul]
      simp)
  have pG : 0 ≤ G.1 := eG ▸ le_sup_right
  refine .of_large nef pG big <| (eventually_ge_atTop x).mono fun r l ω mod ε p => ?_
  obtain ⟨k, key⟩ := key mod p
  filter_upwards [eventually_of_choice (A := fun N h => IsConvex (h - (polar H + N • a + q • g N • b + k • g N • b)).1) (fun N => ⟨_, by rw [sub_self]; exact (nefs H).zero_mem⟩)
    (Φ := fun N h => ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, IsFine ∅ h E → HasModulus h ω m E → |value (polyTest d H ζ L N) E| ≤ (C * 0 + ε) * m) fun _ l => key (.of_forall l),
    ((lim.mono_right nhdsWithin_le_nhds).const_mul (q + k : ℝ)).eventually_le_const (show _ < (1 : ℝ) by simp), eventually_gt_atTop 0]
    with N key le N0 h ab Y σ E m _ fine mod z
  rw [← mul_div_assoc, div_le_one (by positivity)] at le
  have on := killed_liesOn (nsmul_nonneg pG N) z
  rw [← Nat.cast_smul_eq_nsmul ℝ, Submodule.coe_smul, eG] at on
  rw [val (gives Y N), same Y ((gives Y N).1.mono fun M y => (on_right M y.2).of_smul) on.of_smul, ← val' (gives Y N)]
  refine (key (show h - (polar H + N • a + q • g N • b + k • g N • b) ∈ nefs H from ?_) fine mod).trans (by simp)
  convert (nefs H).add_mem (add_mem (ab.mono nef l).1 (nsmul_mem abs.2 N)) (add_mem ((nefs H).smul_mem (sub_nonneg.2 le) nb)
    ((nefs H).smul_mem (x := polar H) (sub_nonneg.2 x0) H.2)) using 1
  module

end Class
end FormsAsCovers.Summit.Hecke
