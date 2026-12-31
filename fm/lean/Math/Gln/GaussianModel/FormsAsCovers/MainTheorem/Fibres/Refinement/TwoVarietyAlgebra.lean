import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ProductJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ConjugateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BandProperties

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Filter NumberField TensorProduct FormsAsCovers.Tests.Filtration Grand.GradedComplexes Ideal
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (IsGauss IsChains RankOne)
open RamanujanBound (Axes)
open Series (single)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G]
  {P P' A' : Type} {K : Tests.Cox 𝔸 P} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {O : Over 𝒜} {z z' g : G}
  {α : Acts F w w' O K z z'} {𝓡 : Set (Axes.Form O.deg)} {E : eqns F w w'}

omit [Module ℝ G] in
theorem IsMultiple.pow {y x} (n : ℕ) : IsMultiple 𝓡 y x → IsMultiple 𝓡 (y ^ n) (x ^ n) := by
  refine fun ⟨ρ, m, u, c, unit, a, b, e⟩ => ⟨ρ, m, u ^ n, ?_⟩
  suffices ∃ c : Axes.Form O.deg, c.g + ρ.g = n • x.g ∧ ((u * y) ^ n).x + c.x * ρ.x = (x ^ n).x from
    this.imp fun _ k => ⟨unit.pow n, by simp only [pow_g, ← smul_add, a], k.1, by rw [← k.2, mul_pow]; rfl⟩
  induction n with
  | zero => exact ⟨⟨-ρ.g, 0, zero_mem _, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨k, deg, eq⟩ := ih
    refine ⟨⟨x.g + k.g, (x * k).x + ((u * y) ^ n * c).x, add_mem (x * k).mem (by
      convert ((u * y) ^ n * c).mem using 2; rw [mul_g, pow_g, mul_g, a, ← deg, ← b]; abel), fun s => ((x * k).central s).add_left (((u * y) ^ n * c).central s)⟩,
      by rw [add_assoc, deg, succ_nsmul'], ?_⟩
    rw [pow_succ, pow_succ' x, show (x * x ^ n).x = x.x * (x ^ n).x from rfl, ← eq, mul_add, x.central ((u * y) ^ n).x, show ((u * y) ^ n).x * x.x = _ * (u.x * y.x + c.x * ρ.x) from congrArg _ e.symm]
    simp only [mul_x]; noncomm_ring

theorem tied_of {B₂ : Type} [Ring B₂] (φ : O.B' →+* B₂) (u : Axes.Form O.deg) (unit : IsUnit u.x) (deg : u.g + (α.form E).g = g)
    (eq : φ (u * α.form E).x = φ ((O.cox K).form g).x) (mem : ∀ ρ : Axes.Form O.deg, ρ.g = g → φ ρ.x = 0 → ρ ∈ 𝓡) : IsMultiple 𝓡 (α.form E) ((O.cox K).form g) :=
  ⟨⟨g, _, sub_mem ((O.cox K).form g).mem (by simpa only [mul_g, deg] using! (u * α.form E).mem), fun b => (((O.cox K).form g).central b).sub_left ((u * α.form E).central b)⟩,
    mem _ rfl ((φ.map_sub ..).trans (sub_eq_zero.2 eq.symm)), u, 1, unit, deg, zero_add g, (congrArg _ (one_mul _)).trans (add_sub_cancel ..)⟩

end

variable {P P' P₀ A A' 𝔽 : Type} [Divisors P] [Divisors P'] [Divisors P₀] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [RankOne n]
  {c : P → Chain n} {c' : P' → Chain n} {c₀ : P₀ → Chain n} {ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {ℓ' : (P₀ → ℝ) →ₗ[ℝ] P' → ℝ}

theorem posPart_pencil (c : P → Chain n) (𝔭) : (fast c - (Graph.step 𝔭)⁻¹ • Summit.Cover.leg c 𝔭)⁺ = fast c := funext fun p => by
  have := Graph.GraphBandOrders.step_pos (v := 𝔭)
  obtain z | z := (Summit.Cover.leg_nonneg c 𝔭 p).eq_or_lt'
  · simpa [z] using! div_nonneg (c p).z_nonneg (Nat.cast_nonneg _)
  · simp [fast_eq.2 (Summit.Cover.sharp_of_leg z)]; positivity

variable (c₀) in
def ArePencils (u v : units P₀) : Prop := ∀ {P : Type} [Divisors P] {c : P → _} {ℓ}, IsAbove c₀ c ℓ → ∀ t > (0 : ℝ), t • (t⁻¹ • ℓ u)⁺ = fast c ∧ t • (t⁻¹ • ℓ v)⁺ = slow c

theorem ArePencils.mem {u v} (h : ArePencils c₀ u v) : -u.1 ∈ polar c₀ ∧ -v.1 ∈ polar c₀ := by
  have key {u : units P₀} (g) (pos : 0 ≤ g) (e : u.1⁺ = plane (fast c₀) (slow c₀) g) : -u.1 ∈ polar c₀ :=
    ⟨u.1⁺ - u.1, g, ⟨⟨pos, sub_nonneg.2 (le_posPart _)⟩, by simp [e]⟩, by rw [e]; abel⟩
  have := h (ℓ := .id) ⟨id, id, ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, id⟩ 1 one_pos
  exact ⟨key (1, 0) (by simp [Prod.le_def]) (by simpa using this.1), key (0, 1) (by simp [Prod.le_def]) (by simpa using this.2)⟩

theorem exists_pencils (k : IsChains c₀) (𝔭 : GaussianFoundations.Ideles.Place (Fld n)) : ∃ u v, ArePencils c₀ u v := by
  have s := (Graph.GraphBandOrders.step_pos (v := 𝔭)).ne'
  have unit {c : P₀ → Chain n} (f u) : fast c - (Graph.step 𝔭)⁻¹ • Summit.Cover.leg c 𝔭 ∈ units P₀ :=
    Set.mem_of_eq_of_mem (funext fun p => by dsimp [fast, Summit.Cover.leg]; field_simp; ring) (neg_mem (Period.Plain.leg_convex (c := c) f u 𝔭).1)
  refine ⟨⟨_, unit k.fixed (unit_fast k)⟩, (fdeg n : ℝ) • ⟨_, unit (k.fixed · |>.isFixed_fieldMirror) (unit_slow k)⟩, fun {P _ c ℓ} l t pos => ?_⟩
  have smul {t : ℝ} (p : 0 ≤ t) (u : P → ℝ) : (t • u)⁺ = t • u⁺ := funext fun _ => by simp [posPart_def, mul_max_of_nonneg _ _ p]
  simp only [smul (inv_nonneg.2 pos.le), smul_inv_smul₀ pos.ne', Submodule.coe_smul, map_smul, map_sub, l.leg, l.leg', l.poles, posPart_pencil, true_and]
  have e {P : Type} (c : P → Chain n) : fast (c · |>.fieldMirror) = (fdeg n : ℝ)⁻¹ • slow c := funext fun _ => by simp [fast, slow, Chain.fieldMirror_z, inv_mul_eq_div]
  rw [e, map_smul, l.poles.2, ← e, smul (Nat.cast_nonneg _), posPart_pencil, e, smul_inv_smul₀ (FormsAsCovers.Cover.Link.field_degree_pos (n := n)).ne']

variable [Ring A] [Ring A'] [Ring 𝔽] [Algebra ℚ A] [Algebra ℚ A'] [Algebra ℚ 𝔽] {d d' : ℕ} {F : Tests.Filtration (convex P) d A}
  {F' : Tests.Filtration (convex P') d' A'}

variable (F) in
structure IsModel : Prop extends IsWhole F where
  exact ⦃L x⦄ : F.IsChart L x → ∀ Q, IsConvex Q → IsExact x fun n => F.sec (Q + n • L)
  copies : HasCopies F
  scalar {u : P → ℝ} : u ∈ units P → ∃ x : (Subring.center A)ˣ, x.1.1 ∈ F.sec (-u) ∧ x⁻¹.1.1 ∈ F.sec u

set_option maxHeartbeats 1000000 in
theorem Jets.exists_both [F.IsWhole] (J : Jets A' 𝔽 F) (h : IsModel F) (h' : IsModel F') (l : IsAbove c₀ c ℓ) (l' : IsAbove c₀ c' ℓ')
    {u v} (pencil : ArePencils c₀ u v) {𝓤 : Submodule ℚ (P₀ → ℝ)} (mem : u.1 ∈ 𝓤 ∧ v.1 ∈ 𝓤) (m : ∀ D, ∀ g ≥ 0, D - plane (fast c₀) (slow c₀) g ∈ 𝓤 → J.Matches F' (ℓ D) (ℓ' D))
    {H : (convex P).Convex} {z z' : Deg H} (poles : z.1 = fast c ∧ z'.1 = slow c) :
    ∃ (O : Over (F.deg H)) (𝔸 : Language.Rich (O.axes (F.axes H))) (α : Acts F' (fast c') (slow c') O (F.cox H) z z') (φ : O.B' →+* ℕ → 𝔽), 
      𝔸.nef = (F.cox H).nef ∧ Nonempty (Rate.Moves O.deg .univ) ∧
      (∃ L : Deg H, 0 ≤ L.1 ∧ ∀ g, ∀ x ∈ O.deg g, ∀ᶠ ρ : ℕ in atTop, ∀ q : ℕ, φ x q ∈ J.near ↑(g + (ρ / (q + 1) : ℝ) • L)) ∧
      (∀ g : Deg H, ∀ s ∈ F.sec g, φ (O.hom (F.of g s)) = fun _ => J.left s) ∧ (∀ g ≥ 0, ∀ s ∈ F'.sec (plane (fast c') (slow c') g), φ (α.of g s) = fun _ => J.right s) ∧
      ∀ h, Transport.IsAmple 𝔸 h → Both c c' c₀ 𝓤 ℓ ℓ' α {ρ | φ ρ.x = 0 ∧ Transport.Dom 𝔸 h ρ.g} := by
  obtain ⟨X, scale, axes⟩ := exists_product h.1 h'.1 (⟨_, l.unit u.2⟩, ⟨_, l.unit v.2⟩) (⟨_, l'.unit u.2⟩, ⟨_, l'.unit v.2⟩) H h.exact
  have legs : X.Legs z z' (fast c') (slow c') := ⟨fun q => by rw [(scale q).1, poles.1, poles.2]; exact pencil l _ q.cast_add_one_pos,
    fun q => (scale q).2 ▸ pencil l' _ q.cast_add_one_pos⟩
  have sq {P : Type} [Divisors P] {c : P → _} {ℓ} (l : IsAbove c₀ c ℓ) (q ρ : ℕ) (i k) : square ((q + 1 : ℝ)⁻¹ • (⟨_, l.unit u.2⟩, ⟨_, l.unit v.2⟩)) ρ i k =
      ℓ ((q + 1 : ℝ)⁻¹ • ((i - ρ) • u.1 + (k - ρ) • v.1 + plane (fast c₀) (slow c₀) (2 * ρ, 2 * ρ))) := by
    have e := pencil l _ q.cast_add_one_pos
    have abs (u : P → ℝ) : |u| = (2 : ℝ) • u⁺ - u := by linear_combination (norm := module) -posPart_add_negPart u - posPart_sub_negPart u
    simp only [← eq_inv_smul_iff₀ (q.cast_add_one_pos (α := ℝ)).ne'] at e
    simp only [square, abs, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, e, plane_apply, map_smul, map_add, map_zsmul, l.poles]; module
  obtain ⟨e, φ, val, near, eq⟩ := J.exists_hom X (fun q ρ i k => by
    rw [(scale q).1, (scale q).2, sq l, sq l']
    exact m _ ((q + 1 : ℝ)⁻¹ • ((2 * ρ, 2 * ρ) : ℝ × ℝ)) (smul_nonneg (by positivity) (by simp [Prod.le_def])) (by
      rw [map_smul, ← smul_sub, add_sub_cancel_right]; simpa only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
        𝓤.smul_mem (q + 1)⁻¹ (add_mem (zsmul_mem mem.1 (i - ρ)) (zsmul_mem mem.2 (k - ρ))))) H
  obtain ⟨⟨𝔸, nef⟩, α, of⟩ := And.intro (legs.exists_rich_nef_eq J.Scalars axes) (legs.exists_acts J.Scalars)
  have left (g : Deg H) (s) (k : s ∈ F.sec g) : φ ((legs.alg _).hom (F.of g s)) = fun _ => J.left s :=
    (congrArg φ (Map.alg_of _ k)).trans ((eq ((X.map H _).mem k)).trans (funext fun _ => (val ..).trans (by simp [J.map_one])))
  have right (g) (pos : g ≥ 0) (s) (k : s ∈ F'.sec (plane (fast c') (slow c') g)) : φ (α.of g s) = fun _ => J.right s := by
    obtain ⟨p, k⟩ := legs.exists_spreads pos k
    rw [of pos k, eq (legs.mem_deg _ pos k)]
    refine funext fun q => k.1 q ▸ ?_
    induction p q using Polynomial.induction_on' with
    | add _ _ a b => simp only [RingHom.map_add, AddMonoidHom.map_add, a, b]
    | monomial => simp [val, atOne]
  refine ⟨_, 𝔸, α, φ, nef, X.nonempty_moves _ H h.copies h'.copies, ⟨⟨_, legs.square_mem 0 2 0 0⟩, (square_mono zero_le_two).trans' (by simp [square]), fun g x k => ?_⟩,
    left, right, fun a ⟨t, t0, ample⟩ => ⟨poles, h'.scalar, fun {E g D} cls tied ord => ?_⟩⟩
  · obtain ⟨s, sec, rfl⟩ := exists_of k
    refine Eventually.mono sec fun ρ m q => eq sec ▸ (congrArg (e (s q) ∈ J.near ·) ?_).mp (near (m q))
    simp only [Submodule.coe_add, Submodule.coe_smul, (scale _).1, sq l, plane_apply, map_smul, map_add, map_zsmul]; module
  wlog small : Transport.Dom 𝔸 a D generalizing E g D
  · obtain ⟨N, N0, -, dom⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const t0).eventually (eventually_dom 𝔸 D))).exists
    have N1 : (N : ℝ) ≠ 0 := by positivity
    obtain ⟨e, tie, x, y⟩ := this (D := (N : ℝ)⁻¹ • D) (cls.smul (inv_nonneg.2 N.cast_nonneg))
      (by simpa only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast, smul_sub, map_smul] using! 𝓤.smul_mem (N : ℚ)⁻¹ tied) (by rw [map_smul, map_smul, ord]) (by
      simpa [smul_smul, N1] using (dom_smul dom (abs_of_nonneg (inv_nonneg.2 N.cast_nonneg)).le).add (dom_smul (.refl ample) (abs_zero.trans_le zero_le_one)))
    exact ⟨N • e, ⟨(l.nonneg cls.1.2).trans ord.ge, by
      rw [AddChar.map_nsmul_eq_pow, ← smul_inv_smul₀ N1 D, ((legs.alg _).cox (F.cox H)).form_smul tie.1]; exact tie.2.pow N⟩, by simp only [map_nsmul, x, y, map_smul ℓ', ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ N1, and_self]⟩
  have u := cls.2
  obtain ⟨⟨x, a⟩, y, b⟩ := And.intro (h.scalar (l.unit u)) (h'.scalar (l'.unit u))
  obtain ⟨s, ratio⟩ := J.exists_scalar x y a b (m _ 0 le_rfl (by rwa [map_zero, sub_zero])) (by rw [← map_neg, ← map_neg]; exact m _ 0 le_rfl (by rwa [map_zero, sub_zero, neg_mem_iff]))
  have p : 0 ≤ (F.cox H).ord D := (l.nonneg cls.1.2).trans ord.ge
  replace a : x.1.1 ∈ F.sec ↑(-(D - plane z z' g)) ∧ x⁻¹.1.1 ∈ F.sec ↑(D - plane z z' g) := by simpa [l.poles, poles, show D.1 = _ from ord] using a
  let w := legs.scalar J.Scalars
  let o : Axes.Form (F.deg H) := .of (F.cen (D - plane z z' g) x⁻¹.1) (of_mem ..)
  have unit : IsUnit o.x := isUnit_iff_exists.2 ⟨F.of _ x.1.1, (of_mul a.2 a.1 (add_neg_cancel _)).symm.trans (congr(F.of 0 $(x.inv_mul).1).trans of_one),
    (of_mul a.1 a.2 (neg_add_cancel _)).symm.trans (congr(F.of 0 $(x.mul_inv).1).trans of_one)⟩
  let E' : eqns F' (fast c') (slow c') := ⟨(g, ℓ' E, .ofMul y), (l'.inClass cls).1, (l'.inClass cls).2, by simpa [l'.poles] using b⟩
  refine ⟨E', ⟨p, tied_of φ ((legs.alg _).form o * w s) ((unit.map _).mul (isUnit_iff_exists.2 ⟨(w (-s)).x, by simp only [← mul_x, ← w.map_add_eq_mul]; simp; rfl⟩))
    (by change D - _ + 0 + plane z z' g = D; abel) ?_ fun ρ e z => ⟨z, e ▸ small⟩⟩, rfl, rfl⟩
  rw [mul_x, mul_x, φ.map_mul, φ.map_mul, show φ (α.form E').x = _ from right g cls.1.1 _ (Acts.mem_sec E'), show φ ((legs.alg _).form o).x = _ from left _ _ a.2,
    show φ (w s).x = fun _ => J.val s from (eq (legs.scalar_mem _ s)).trans (funext fun _ => (val ..).trans (by simp [J.map_one])),
    show (((legs.alg _).cox (F.cox H)).form D).x = _ from ite_eq_left p, mul_assoc]
  exact .trans (funext fun _ => (congrArg _ ratio).trans ((J.left.map_mul ..).symm.trans congr(J.left $(x.inv_mul).1))) (left D 1 (F.one p)).symm

end FormsAsCovers.Summit.Fibres.Finer
