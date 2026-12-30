import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.DegreeGrid
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.CyclicRowSubmodule

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Filter Topology Set
open GaussianFoundations.Laurent hiding reach
open Grand.Limit (Divisors)
open Transport (fixed ground)
open RamanujanBound (GrMod)
open Covers (Cvx)
open Robustness.Exact (off)
open Weak (ample)

variable {P κ J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

local notation "Scalar" => Subring.center X.self.Ring

theorem scalar_lies (z : Scalar) (T) : Lies T z.1 := ⟨∅, empty_subset _, countable_empty, fun g _ => Summit.Prime.Inner.central_fixed g z⟩

theorem lies_times {T} {s t : X.self.Ring} (k : Lies T s) (l : Lies T t) : Lies T (s * t) := 
  let ⟨A, a, x, p⟩ := k; let ⟨B, b, y, q⟩ := l
  ⟨A ∪ B, union_subset a b, x.union y, fun g f => (smul_mul' ..).trans (congrArg₂ (· * ·) (p g (f · <| .inl ·)) (q g (f · <| .inr ·)))⟩

def HasFraction (T : Set Site) (θ : ℝ) (e : Deg H) (l : Deg H × X.F) : Prop := ∃ σ τ, (Lies T σ ∧ Lies T τ) ∧
  σ ∈ X.self.all.sec e ∧ τ ∈ X.self.all.sec ↑(l.1 + e) ∧ 1 - θ ≤ ‖X.self.fn σ‖ ∧ ‖ground X.self l.2 * X.self.fn σ - X.self.fn τ‖ ≤ θ

def Wish.IsSound (𝒲 : Wish X H J) (T : Set Site) : Prop := ∀ i, letI s := 𝒲.letter i; (s.1 ∈ 𝒲.all ∧ s.2.1 ∈ 𝒲.all) ∧ s.2.2 ∈ X.self.all.sec ↑(s.2.1 - s.1) ∧ Lies T s.2.2

def cube (w q h u : Deg H) (L : ℝ) : Set (Deg H) := {a | ∃ x ∈ Icc 0 L, ∃ y ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc 2⁻¹ L, ∃ t ∈ Icc 0 L, x • w + y • q + z • h + t • u = a}

structure FreeCoverSmallKernel {W : Bool → _} (𝒲 : Wish X H J) (Γ : Values.Bed H 𝕋) (ι : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Γ.n a) → 𝕋.base.C) (g : ∀ j, M ⟶ W j) (p : Deg H) (S : Set (Deg H))
    (E : Deg H) (D : ℕ) (B θ : ℝ)
    (ω : ℝ → ℝ) (Y : X.F) (ε : ℝ) : Prop where
  of : Γ.R.IsRowMatrixModel M ι
  odd (j : Bool) {a : Deg H} : ample H a → LiesOn (.range TestsBoundedBy.odd) (((g j).app a).hom.ker.map (ι a))
  modulus {a : Deg H} : a ∈ S → ∀ t ≥ (0 : ℝ), Γ.R.dim (a + t • E) ≤ B ∧ ∀ x ∈ Icc θ 1, Γ.R.Kernels (a + t • E) (x • p) (ω x)
  level : ∀ a ∈ 𝒲.rows, ∀ x ≥ (0 : ℝ), bulk M (a + x • E) = bulk M a
  scalar : fixed X.self Y ∈ Subring.center _ ∧ fixed X.self Y ∈ X.self.all.sec ((D : ℝ)⁻¹ • E).1
  step {a : Deg H} : 𝒲.IsRowPlusBaseMultiple E a → off Rk (hit M a (a + (D : ℝ)⁻¹ • E) (fixed _ Y)) ≤ .ofReal ε

theorem Facts.exact_of {𝒲 : Wish X H J} {W : Bool → _} {g : ∀ j, M ⟶ W j} {U m η i a b s} (F : Facts 𝒲 g U m η) (e : 𝒲.letter i = (a, b, s)) :
    Rk ((U a).map (hit M a b s)) (U b) ≤ .ofReal η := (congrArg (fun s => Rk ((U s.1).map (hit M s.1 s.2.1 s.2.2)) (U s.2.1)) e).ge.trans (F.exact i)

theorem Wish.IsRowPlusBaseMultiple.add {𝒲 : Wish X H J} {E a : Deg H} {t : ℝ} (z : 0 ≤ t) : 𝒲.IsRowPlusBaseMultiple E a → 𝒲.IsRowPlusBaseMultiple E (a + t • E) | ⟨b, m, x, p, e⟩ => ⟨b, m, _, add_nonneg p z, by rw [← e]; module⟩

theorem off_pow {𝒲 : Wish X H J} {y : Scalar} {E b c : Deg H} {t : ℝ} {π ε η} (deg : y.1 ∈ X.self.all.sec (t • E).1) (z : 0 ≤ t) (step : ∀ {a}, 𝒲.IsRowPlusBaseMultiple E a → off Rk (hit M a (a + t • E) y) ≤ ε)
    (last : π ∈ X.self.all.sec (b - c).1 ∧ off Rk (hit M c b π) ≤ η) : ∀ (k : ℕ) {a : Deg H}, 𝒲.IsRowPlusBaseMultiple E a → a + k • t • E = c →
    π * y.1 ^ k ∈ X.self.all.sec (b - a).1 ∧ off Rk (hit M a b (π * y.1 ^ k)) ≤ k * ε + η
  | 0, a, _, e => by obtain rfl : a = c := (by simpa using e); rwa [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add]
  | k + 1, a, on, e => by
    obtain ⟨m, l⟩ := off_pow deg z step last k (on.add z) (by rw [← e]; module)
    replace deg := Summit.Model.Over.mem_step deg a
    rw [pow_succ, ← mul_assoc, ← show hit M _ _ _ ∘ₗ hit M _ _ _ = _ from LinearMap.ext (sectionAction_sectionAction deg m)]
    exact ⟨X.self.all.mul_mem_sub deg m, (off_both ..).trans ((add_le_add (step on) l).trans_eq (by push_cast; ring))⟩

theorem Grid.exists_narrow {O : Order X H} {𝒳 w q u E R D Y} {𝓛 : κ → _} {𝒲 : Wish X H J} {W : Bool → _} {g : ∀ j, M ⟶ W j} {n : Deg H → ℕ} {N U T V} {p : Deg H} {γ : ℝ}
    {ι : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (n a) → 𝕋.base.C} (G : Grid O 𝒳 w q u E R D Y 𝓛) (S : Still 𝒲 O g U) (beam : BaseSurjectionDatum ι N U T O V) (i : γ ∈ Ioc 0 1) (cv : Cvx O.p)
    (k : Cvx (O.p - p) ∧ Cvx (p - γ • O.p)) : ∃ O' : Order X H, O'.p = p ∧ Grid O' 𝒳 w q u E R D Y 𝓛 ∧ Still 𝒲 O' g U ∧ BaseSurjectionDatum ι N U T O' V ∧
    ∀ {W C η θ θ'} (A : LatticeWithQuotients O' 𝕋 W C η θ), θ' ∈ Ioc 0 (γ * θ) → ∃ B : LatticeWithQuotients O 𝕋 W C η θ', B.Γ = A.Γ ∧
      ((∀ j a, Function.Surjective ((A.g j).app a).hom) → ∀ j a, Function.Surjective ((B.g j).app a).hom) := by
  have less {θ} (z : 0 < θ) : γ * θ ≤ θ := mul_le_of_le_one_left z.le i.2
  have ratio {θ θ' a e f σ q} (m : θ' ∈ Ioc 0 (γ * θ)) (r : Covers.IsRatio (Y := X.self) O.p θ' a e f σ q) : Covers.IsRatio p θ a e f σ q :=
    have z := pos_of_mul_pos_right (m.1.trans_le m.2) i.1.le
    ⟨r.convex, show Cvx _ from (((Cvx.of r.narrow).add (k.2.smul z.le)).add (cv.smul (sub_nonneg.2 m.2))).congr, r.den, r.num,
      by linarith only [r.rank, m.2, less z], r.near.trans (m.2.trans (less z))⟩
  refine ⟨{ O with p }, rfl, { G with }, { S with }, { beam with base := fun a m x p y z b b' e e' δ δ0 θ θ0 => (beam.base a m x p y z b b' e e' δ δ0 _ (mul_pos i.1 θ0)).mono fun f l s t => ?_ },
    fun A m => ⟨{ A with letters := fun a x b y l _ _ _ r => A.letters a x b y l (ratio m r), base := fun a m x z l δ δ0 => ?_ }, rfl, id⟩⟩
  · obtain ⟨e, τ, β, c, x, y, z, le⟩ := l s t
    exact ⟨e, τ, β, ⟨c.1, (c.2.add (k.2.smul θ0.le)).congr⟩, x, y, ⟨by linarith only [z.1, less θ0], z.2.trans (less θ0)⟩, le⟩
  obtain ⟨θ, old, (z : 0 < θ)⟩ := ((A.base a m x z l δ δ0).and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT (mul_pos i.1 z)] with _ m using old.mono fun f k s t _ _ _ r => k s t (ratio m r)

theorem exists_chains {p c : Deg H} {L m : ℕ} (X : Summit.Model P d) (rows steps : Finset (Deg H)) (good : ∀ a ∈ rows, ample H a ∧ Cvx (L • p - a)) (short : ∀ v ∈ steps, ample H v ∧ Cvx (p - v))
    (cv : Cvx p ∧ Cvx c) (le : L < m) (many : Cvx (m • c - ((d + 1) * L) • p)) : ∃ R ⊇ rows, ∃ S ⊇ steps, R.card + S.card ≤ (m + 2) * rows.card + steps.card ∧
    (∀ a ∈ R, ample H a ∧ Cvx (L • p - a)) ∧ (∀ v ∈ S, ample H v ∧ Cvx (p - v)) ∧
    ∀ a ∈ rows, ample H (a - c) → ∃ v ∈ S, c + m • v = a ∧ ∀ i < m, c + i • v - d • v ∈ R := by
  classical
  have m0 : (0 : ℝ) < m := mod_cast le.pos; have inv := inv_pos.2 m0
  let V := (rows.filter (ample H <| · - c)).image fun a => (m : ℝ)⁻¹ • (a - c)
  have each : ∀ v ∈ V, ample H v ∧ Cvx (L • p - c - (m : ℝ) • v) := Finset.forall_mem_image.2 fun a k =>
    ⟨Transport.IsAmple.smul (A := X.self.all.rich H) (Finset.mem_filter.1 k).2 inv, (good a (Finset.mem_filter.1 k).1).2.congr (by rw [smul_inv_smul₀ m0.ne']; module)⟩
  refine ⟨rows ∪ Finset.image₂ (fun v i => c + i • v - d • v) V (.range m), Finset.subset_union_left, steps ∪ V, Finset.subset_union_left, by
    grw [Finset.card_union_le, Finset.card_union_le, Finset.card_image₂_le, show V.card ≤ rows.card from Finset.card_image_le.trans (Finset.card_filter_le ..), Finset.card_range]; linarith,
    Finset.forall_mem_union.2 ⟨good, Finset.forall_mem_image₂.2 fun v k i l => ?_⟩, Finset.forall_mem_union.2 ⟨short, fun v k => ?_⟩, fun a k am => ?_⟩
  · have cv : Cvx v := Weak.isConvex_of_ample (each v k).1
    exact ⟨(congrArg _ (by match_scalars <;> field_simp <;> ring)).mp ((ample H).add (each v k).1 ((((each v k).2.add ‹Cvx p ∧ Cvx c›.2).smul (d + 1).cast_nonneg |>.add many).smul inv.le
      |>.add (cv.smul i.cast_nonneg))), ((each v k).2.add (cv.smul (add_nonneg (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_range_le l))) d.cast_nonneg))).congr⟩
  · exact ⟨(each v k).1, ((((each v k).2.add cv.2).add (cv.1.smul (sub_nonneg.2 (Nat.cast_le.2 le.le)))).smul inv.le).congr (by match_scalars <;> field_simp <;> ring)⟩
  have mem : _ ∈ V := Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨k, am⟩)
  exact ⟨_, Finset.mem_union_right _ mem, by match_scalars <;> field_simp <;> ring, fun i l => Finset.mem_union_right _ (Finset.mem_image₂_of_mem mem (Finset.mem_range.2 l))⟩

set_option maxHeartbeats 2400000 in
variable (d) in
theorem exists_wished (K : ℕ) {s : ℝ} (s2 : 2 ≤ s) : ∃ L A : ℕ, 0 < L ∧ ∀ C ≥ 1, ∀ δ > 0, ∃ η > 0, ∀ {P : Type} [Divisors P] (X : Summit.Model P d) {H} {w q h : Deg H} (𝒳 : Finset (ℝ × ℝ × ℝ)) {μ : ℝ},
    (∀ x ∈ 𝒳, x.1 ∈ Icc (2 : ℝ) K ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2 ∈ Icc 2 (K - μ)) → 0 ≤ μ → X.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ ample H h →
    ∀ B ω, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ₁ in 𝓝[>] 0, ∃ Λ : ℝ, ∀ u : Deg H, 0 ≤ u.1 ∧ ample H u ∧ Cvx (h - Λ • u) → ∃ rows steps : Finset (Deg H),
    rows.card + steps.card ≤ A * 𝒳.card + 2 * A ∧ (∀ a ∈ rows, ample H a ∧ Cvx (L • (w + h) - a)) ∧ (∀ v ∈ steps, ample H v ∧ Cvx (w + h - v)) ∧
    ∀ γ ∈ Ioc (0 : ℝ) 2⁻¹, ∀ᶠ D : ℕ in atTop, ∀ᶠ θ in 𝓝[>] 0, ∀ {κ : Type} {o : Deg H} {T} {𝓛 : κ → _},
      (∀ l, HasFraction (X := X) T θ (u + o) (𝓛 l)) → ∃ letter : 𝒳 × 𝒳 × Fin (d + 1) × Bool × Option (κ ⊕ κ) → _, letI 𝒲 : Wish X H _ := ⟨rows, steps, {0, o}, letter⟩; 𝒲.IsSound T ∧
      ∀ {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {W : Bool → _} {g : ∀ j, M ⟶ W j} {Γ ι O E R Y U V m},
        Grid O 𝒳 w q u E R D Y 𝓛 → O.p = s⁻¹ • O.k ∧ Cvx E ∧ 0 ≤ E.1 → (∃ x ∈ Icc 0 (1 / D : ℝ), x • E = o) → Facts 𝒲 g U m η → 4 * C * m ≤ 1 → Still 𝒲 O g U →
        FreeCoverSmallKernel 𝒲 Γ ι g (s⁻¹ • (w + γ • E + u) + h) (cube w q h u L) E D B θ₁ ω Y (η / (2 * (L * D))) →
        BaseSurjectionDatum ι (fun j a => ((g j).app a).hom.ker) U 𝒲.all O V → letI c := (4 : ℝ) • h + μ • E
        ∃ (W' : Bool → _) (e : ∀ j, W' j ⟶ W j) (S : LatticeWithQuotients O 𝕋 (fun j => GrMod.twist (W' j) c) C δ θ),
          (∀ j a, Function.Surjective ((S.g j).app a).hom) ∧
        (∀ j a, Function.Injective ((e j).app a).hom ∧ ((e j).app a).hom.range = ((Products.GradedSubmodules.gen (M := M) (a := (2 * s)⁻¹ • w + (2 : ℝ)⁻¹ • h) ⊤).1 a).map ((g j).app a).hom) ∧
          ∀ a, S.Γ.R.dim a ≤ Γ.R.dim (a + c) ∧ ∀ ⦃v ω⦄, Values.Hall Γ.R (a + c) v ω → Values.Hall S.Γ.R a v ω := by
  classical
  have s1 := one_le_two.trans s2
  obtain ⟨n, c, store⟩ := exists_store d
  obtain ⟨L, long⟩ : ∃ L, K + (n + d + 1) + 7 ≤ L := ⟨_, le_rfl⟩
  obtain ⟨m, many, more, most⟩ := ((eventually_gt_atTop ((d + 1) * K)).and ((eventually_gt_atTop L).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((d + 1) * L * (2 * s))))).exists
  have s0 := one_pos.trans_le s1
  have tiny (c : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x ≤ ε := (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds).eventually_le_const p
  refine ⟨L, (m + 2) * ((m + 2) * ((n + d + 2) * 4) + 1), by omega, fun C C1 δ δ0 => ?_⟩
  obtain ⟨ε, l₁, l₂, l₃, (ε0 : 0 < ε)⟩ := ((tiny (4 * C) one_pos).and ((tiny (2 * C * (c * ((2 ^ (d + 1) + 4) * (2 ^ (d + 1) + (d + 4))))) one_pos).and
    ((tiny (c * ((2 ^ (d + 1) + 4) * (2 ^ (d + 1) + (d + 4)))) δ0).and self_mem_nhdsWithin))).exists
  obtain ⟨η, four, costly, (η0 : 0 < η)⟩ := ((tiny 4 ε0).and ((tiny ((d + 2) ^ m) ε0).and self_mem_nhdsWithin)).exists
  obtain ⟨L₁, main⟩ := store ((2 ^ (d + 1) + 4) * ((2 ^ (d + 1) + (d + 4)) * ε)) (by positivity) (2 * K) (by positivity)
  refine ⟨η, η0, ?_⟩
  rintro P _ X H w q h 𝒳 μ box μ0 ⟨big, cq, cwq, ah⟩
  have cw : Cvx w := (cwq.add cq).congr; have ch : Cvx h := Weak.isConvex_of_ample ah
  have amp {v a} (c : Cvx v) (e : (4 : ℝ) • h + v = a) : ample H a := e ▸ (ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) ah four_pos) c
  have m0 : (0 : ℝ) < m := mod_cast many.pos; have K0 := K.cast_nonneg (α := ℝ); have n0 := n.cast_nonneg (α := ℝ); have d0 := d.cast_nonneg (α := ℝ)
  have room : K + (n + d + 1) + 7 ≤ (L : ℝ) := mod_cast long; have L0 : (0 : ℝ) < L := by linarith only [room, K0, n0, d0]
  intro B ω lim
  replace lim : Tendsto (fun x => B * x + ω x) (𝓝[>] 0) (𝓝 0) := by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := .Ioi 0) (a := (0 : ℝ)))).const_mul B).add lim
  obtain ⟨N, far'⟩ := exists_nat_ge (d * (L + 2) * (2 * s))
  obtain ⟨ω', lim', inner⟩ := Values.exists_inner d lim B N
  obtain ⟨ζ, thin', thin, narrow⟩ := ((lim'.eventually_le_const η0).and <| (lim.eventually_le_const (half_pos (half_pos η0))).and (Ioc_mem_nhdsGT one_pos)).exists
  have ζ0 := narrow.1
  filter_upwards [main (X := X) lim', inner ((2 ^ (d + 1) + (d + 4)) * ε) (by positivity), Ioc_mem_nhdsGT ζ0,
    lim.eventually_le_const (half_pos ε0)] with θ last inside slender faint
  have θ0 := slender.1
  clear main store inner
  obtain ⟨Λ, a₆, a₀, a₁, a₂, a₃, a₄, a₅⟩ := ((eventually_ge_atTop (n + d + 1 : ℝ)).and <| (eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_ge_atTop (K / θ)).and ((eventually_ge_atTop (L₁ / ζ)).and ((eventually_ge_atTop ((d + 1) * L₁)).and
    ((eventually_ge_atTop (L₁ + L₁ + n)).and (eventually_ge_atTop (K * (d + 1) : ℝ)))))).exists
  refine ⟨Λ, ?_⟩
  rintro u ⟨u0, au, less⟩
  have cu : Cvx u := Weak.isConvex_of_ample au; have cv := cu.smul (x := 2⁻¹) (by simp)
  replace less (x t : ℝ) (p : 0 < t) (l : x / t ≤ Λ) : Cvx (t • h - x • u) := ((less.smul p.le).add (cu.smul (sub_nonneg.2 ((div_le_iff₀ p).1 l)))).congr
  have am {x : ℝ} {v a} (p : 0 < x) (c : Cvx v) (e : x • h + v = a) : ample H a := e ▸ (ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) ah p) c
  have one := less 1 1 one_pos (by simpa)
  have slim₀ : Cvx (h - (n + d + 1) • (2 : ℝ)⁻¹ • u) := ((less (n + d + 1) 1 one_pos (by simpa)).add (cv.smul (n + d + 1).cast_nonneg)).congr
  obtain ⟨first, count, early⟩ : ∃ S : Finset (Deg H), S.card ≤ 𝒳.card * ((n + d + 2) * 4) ∧
      ∀ a, a ∈ S ↔ ∃ x ∈ 𝒳, ∃ i ≤ n + d + 1, ∃ l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹], x.1 • w + x.2.1 • q + (4 : ℝ) • h + i • (w + (2 : ℝ)⁻¹ • u) + l • h = a :=
    ⟨𝒳.biUnion fun x => (Finset.Iic (n + d + 1)).biUnion fun i => [0, 1, 2, (d + 1 : ℝ)⁻¹].toFinset.image (x.1 • w + x.2.1 • q + (4 : ℝ) • h + i • (w + (2 : ℝ)⁻¹ • u) + · • h),
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => (Finset.card_biUnion_le_card_mul _ _ 4 fun _ _ => Finset.card_image_le.trans (List.toFinset_card_le _)).trans_eq (by simp),
      fun _ => by simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Iic, List.mem_toFinset]⟩
  have boxed a (mem : a ∈ first) : a ∈ cube w q h u L ∧ ample H a ∧ Cvx (L • (w + h) - a) := by
    obtain ⟨x, k, i, le, l, j, rfl⟩ := (early a).1 mem
    obtain ⟨a, b, -⟩ := box x k
    replace j : l ∈ Icc 0 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at j
      rcases j with rfl | rfl | rfl | rfl; exacts [by simp, by simp, by simp, ⟨by positivity, (inv_le_one_of_one_le₀ (by simp)).trans one_le_two⟩]
    replace le : (i : ℝ) ≤ n + d + 1 := mod_cast le
    exact ⟨by refine ⟨x.1 + i, ⟨?_, ?_⟩, _, b, 4 + l, ⟨?_, ?_⟩, i / 2, ⟨?_, ?_⟩, by module⟩ <;> linarith only [a.1, a.2, j.1, j.2, le, room, i.cast_nonneg (α := ℝ)],
      amp ((((cw.smul (add_nonneg (zero_le_two.trans a.1) i.cast_nonneg)).add (cq.smul b.1)).add (ch.smul j.1)).add (cv.smul i.cast_nonneg)) (by module),
      (((((cw.smul (x := L - x.1 - i - 1) (by linarith only [room, le, a.2])).add cwq).add (cq.smul (sub_nonneg.2 b.2))).add
        (ch.smul (x := L - 5 - l) (by linarith only [room, j.2, K0, n0, d0]))).add (slim₀.add (cv.smul (sub_nonneg.2 le)))).congr⟩
  have vast := sub_nonneg.2 ((le_div_iff₀ (by positivity)).2 most)
  have huge : (0 : ℝ) ≤ m / 2 - (d + 1) * L := by grw [← most, ← s1]; simp
  have lead : Cvx ((3 : ℝ) • h - (2 : ℝ)⁻¹ • u) := ((one.add cv).add (ch.add ch)).congr
  obtain ⟨rows₀, old₀, steps₀, few₀, total₀, good, short, chain₀⟩ := exists_chains (c := w + (4 : ℝ) • h - (2 : ℝ)⁻¹ • u) X first {w + (2 : ℝ)⁻¹ • u, h} (boxed · · |>.2)
    ((Finset.forall_mem_insert ..).2 ⟨⟨add_comm _ w ▸ (ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) au (inv_pos.2 two_pos)) cw, (one.add cv).congr⟩,
      fun _ e => by rw [Finset.mem_singleton.1 e]; exact ⟨ah, cw.congr⟩⟩) ⟨cw.add ch, ((cw.add ch).add lead).congr⟩ more
    (((cw.add ch).smul (add_nonneg huge (half_pos m0).le)).add (lead.smul m0.le)).congr
  obtain ⟨rows, old₁, steps, few₁, total, good, short, chain⟩ := exists_chains (c := (2 * s)⁻¹ • w + (2 : ℝ)⁻¹ • h) X rows₀ steps₀ good short
    ⟨cw.add ch, (cw.smul (by positivity)).add (ch.smul (by positivity))⟩ more ((cw.smul vast).add (ch.smul huge)).congr
  have old := Finset.Subset.trans old₀ old₁; have few := Finset.Subset.trans few₀ few₁
  have has a k := old ((early a).2 k)
  refine ⟨rows, steps, ?_, good, short, fun γ share => ?_⟩
  · grw [count, Finset.card_le_two] at total₀
    nlinarith only [total, Nat.mul_le_mul_left (m + 2) total₀, (m * steps₀.card).zero_le, (m * 𝒳.card).zero_le, ((m + 2) * ((m + 2) * (n + d + 2))).zero_le]
  have γ0 := share.1; have part := share.2
  replace share : γ ∈ Ioc 0 1 := ⟨γ0, part.trans (by norm_num)⟩
  obtain ⟨θ₂, last, solutionsNearlyGenerate₂⟩ := ((last ((L + 2) * (s / γ)) (by positivity)).and (Ioc_mem_nhdsGT θ0)).exists
  filter_upwards [eventually_ge_atTop 1, (tendsto_const_div_atTop_nhds_zero_nat (2 * (s / γ))).eventually_le_const θ0] with D D1 fine
  filter_upwards [Ioc_mem_nhdsGT (mul_pos γ0 solutionsNearlyGenerate₂.1)] with θ' sharp
  have finer := sharp.2.trans (mul_le_of_le_one_left solutionsNearlyGenerate₂.1.le share.2)
  intro κ o T 𝓛 fraction
  choose σ τ lies fraction using fraction
  choose z chart _ using fun x : 𝒳 => X.self.all.params (less x.1.2.2 (d + 1)⁻¹ (by positivity) (by grw [div_inv_eq_mul, (box _ x.2).2.2.2, sub_le_self _ μ0, a₅]))
  let base (x : 𝒳) := x.1.1 • w + x.1.2.1 • q + (4 : ℝ) • h
  have row (x : 𝒳) (l) (k : l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹]) : base x + l • h ∈ rows := has _ ⟨x, x.2, 0, by simp, l, k, by rw [zero_smul, add_zero]⟩
  obtain ⟨letter, sound, all⟩ : ∃ letter : 𝒳 × 𝒳 × Fin (d + 1) × Bool × Option (κ ⊕ κ) → _, (Wish.mk (X := X) rows steps {0, o} letter).IsSound T ∧
      ∀ x x' i p l, letI a := base x + cond p o 0; letI b := base x' + (d + 1 : ℝ)⁻¹ • h + o; letI s := (z x' i).1 * l.elim 1 (Sum.elim σ τ)
        s ∈ X.self.all.sec ↑(b - a) → letter (x, x', i, p, l) = (a, b, s) := by
    refine ⟨fun (x, x', i, p, l) => letI a := base x + cond p o 0; letI b := base x' + (d + 1 : ℝ)⁻¹ • h + o; letI s := (z x' i).1 * l.elim 1 (Sum.elim σ τ)
      (a, b, if s ∈ X.self.all.sec ↑(b - a) then s else 0), fun (x, x', i, p, l) => ⟨⟨⟨base x, by simpa using row x 0 (by simp), _, by cases p <;> simp, rfl⟩,
        _, row x' _ (by simp), o, .inr rfl, rfl⟩, ?_⟩, fun _ _ _ _ _ k => by simp only [k, ite_true]⟩
    dsimp only; split_ifs with k
    · exact ⟨k, lies_times (scalar_lies _ T) (by rcases l with _ | l | l; exacts [scalar_lies 1 T, (lies l).1, (lies l).2])⟩
    exact ⟨zero_mem _, scalar_lies 0 T⟩
  refine ⟨letter, sound, ?_⟩
  rintro 𝕋 M W g Γ ι O₀ E R Y U V _ G₀ ⟨polar, cE, E0⟩ multiple F light S₀ bed beam₀
  have c₁ := (cw.add (cE.smul γ0.le)).add cu
  obtain ⟨O, ep, G, S, beam, back⟩ := G₀.exists_narrow (p := s⁻¹ • (w + γ • E + u)) S₀ beam₀ share (by rw [polar]; exact (Cvx.of O₀.ample.nef).smul (inv_pos.2 s0).le)
    (by rw [polar, G₀.eq.1]; exact ⟨((cE.smul (sub_nonneg.2 share.2)).smul (inv_pos.2 s0).le).congr, (((cw.add cu).smul (sub_nonneg.2 share.2)).smul (inv_pos.2 s0).le).congr⟩)
  rw [← ep] at bed
  have cp : Cvx O.p := ep ▸ c₁.smul (inv_pos.2 s0).le
  replace ep := (eq_inv_smul_iff₀ s0.ne').1 ep
  have half : Cvx (w + E + u - (2 : ℝ) • O.p) := ((cp.smul (sub_nonneg.2 s2)).add (cE.smul (sub_nonneg.2 share.2))).congr (by linear_combination (norm := module) ep)
  have whole : Cvx ((s / γ) • O.p - (w + E + u)) := ((cw.add cu).smul (sub_nonneg.2 ((one_le_inv₀ γ0).2 share.2))).congr (by
    rw [div_eq_inv_mul, mul_smul, ep]; match_scalars <;> field_simp <;> ring)
  have flat {t : ℝ} (l : 0 ≤ 2 / D - t) : Cvx (θ • O.p - t • E) := (((cE.smul l).add (((whole.add cw).add cu).smul (x := 2 / D) (by positivity))).add (cp.smul (sub_nonneg.2 fine))).congr
  have _ : Fact (X.IsBig H.1) := ⟨big⟩
  have D0 : (0 : ℝ) < D := Nat.cast_pos.2 D1
  have slight : Cvx (h - K • u) := (less K 1 one_pos (by grw [← a₅, ← d0]; simp)).congr
  have top {b} (c : Cvx (L • (w + E + h) - b)) : Cvx ((L + 2) • (w + E + h) - b - (O.p + h)) := ((((c.add half).add cp).add (cw.add cE)).add (less 1 1 one_pos (by simpa))).congr
  have clean {a c} {t : ℝ} (p : ample H a) (k : a ∈ cube w q h u L) (z : 0 ≤ t) (e : a + t • E = c) : bulk M c ≤ B ∧ ∀ x ∈ Icc θ 1, Injects M (O.p + h) x (B * x + ω x) c := by
    obtain ⟨⟨size, ker⟩, p⟩ := e ▸ And.intro (bed.modulus k t z) ((ample H).add p (cE.smul z))
    have _ := S.slim (Weak.isConvex_of_ample p)
    exact ⟨(Γ.dim_top_eq_dim bed.of (Γ.good p)).trans_le size, fun x i _ _ cv narrow m l => (Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal
      ((Γ.ker_le bed.of S.slim p (ker x i) cv narrow m l).trans (by linarith only [mul_le_mul_of_nonneg_right size (θ0.le.trans i.1)])))⟩
  have move ⦃a b : Deg H⦄ ⦃t : ℝ⦄ (k : ℕ) (π : Subring.center X.self.Ring) (le : (k : ℝ) ≤ L * D) (on : Wish.IsRowPlusBaseMultiple ⟨first, steps, {0, o}, letter⟩ E a) (e : a + (k / D : ℝ) • E + t • E = b) (i : 0 ≤ t ∧ 0 ≤ 2 / D - t)
      (unit : π.1 ∈ X.self.all.sec (t • E).1 ∧ IsUnit π.1) (fit : Cvx (b - (w + E + (3 : ℝ) • h)) ∧ Cvx (L • (w + E + h) - b)) :
      off Rk (hit M a b ((⟨_, bed.scalar.1⟩ : Subring.center X.self.Ring) ^ k * π).1) ≤ .ofReal η := by
    obtain ⟨low, high⟩ := fit
    subst e; rw [mul_comm]
    refine (off_pow (y := ⟨_, bed.scalar.1⟩) (η := .ofReal (η / 2)) bed.scalar.2 (inv_pos.2 D0).le (𝒲 := ⟨first, steps, {0, o}, letter⟩) (fun k => bed.step (k.imp fun _ => .imp_left (old ·)))
      ⟨Summit.Model.Over.mem_step unit.1 _, ?_⟩ k on (by module)).2.trans ?_
    · obtain ⟨r, mem, x, z, e⟩ := on.add (t := k / D) (by positivity)
      rw [← e] at low high ⊢
      have cv := (Cvx.of (Weak.isConvex_of_ample (boxed r mem).2.1)).add (cE.smul z)
      obtain ⟨eq, gap⟩ := off_eq S.slim cv (cv.add (cE.smul i.1)) (hit M _ _ π)
      have same := bed.level r (old mem) _ (add_nonneg z i.1); rw [add_smul, ← add_assoc] at same
      have small : Cvx (ζ • (O.p + h) - t • E) := (((flat i.2).add (cp.smul (sub_nonneg.2 slender.2))).add (ch.smul ζ0.le)).congr
      have : Products.Rough.dm (hit M (r + x • E) (r + x • E + t • E) π).ker ≤ η / 2 / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity)
        (((clean (boxed r mem).2.1 (boxed r mem).1 z rfl).2 ζ ⟨slender.2, narrow.2⟩ (cE.smul i.1).congr small.congr (Summit.Model.Over.mem_step unit.1 _)
          ((sub_le_self _ ζ0.le).trans (isUnit_iff_rank.1 (unit.2.map X.self.fn)).ge)).trans (ENNReal.ofReal_le_ofReal thin))
      exact eq.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [this, gap, same, thin, bed.level r (old mem) x z]))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul k.cast_nonneg, ← ENNReal.ofReal_add (by positivity) (half_pos η0).le]
    exact ENNReal.ofReal_le_ofReal (by grw [le]; exact le_of_eq (by field_simp; ring))
  obtain ⟨low, t₀, t, β, y, source, far, bounds⟩ := G.exists_source (y := ⟨_, bed.scalar.1⟩) (θ := θ) (σ := σ) (τ := τ) (𝒲₀ := ⟨first, steps, {0, o}, letter⟩) (𝒲 := ⟨rows, steps, {0, o}, letter⟩) old
    F S beam η0.le four costly (zero_le_one.trans C1) light D1 long box μ0
    ⟨cq, cwq, ch, cu, cE⟩ ⟨u0, E0⟩ (less K θ θ0 a₁).congr ⟨⟨.inl rfl, .inr rfl⟩, by
      obtain ⟨x, i, rfl⟩ := multiple
      exact ⟨cE.smul i.1, (cE.smul (sub_nonneg.2 i.2)).congr, flat (sub_nonneg.2 (by grw [i.2, ← one_le_two]))⟩⟩ (boxed · · |>.2.1) ⟨few (by simp), few (by simp)⟩
    (fun x i => ⟨fun j p l k => (early _).2 ⟨x, i, j, p, l, k, rfl⟩,
      (chain₀ _ ((early _).2 ⟨x, i, 0, by simp, 0, by simp, by module⟩) ((congrArg _ (by module)).mp ((ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) au (inv_pos.2 two_pos))
        (((cw.smul (sub_nonneg.2 (box x i).1.1)).add cw).add (cq.smul (box x i).2.1.1))))).imp fun _ k => ⟨few₁ k.1, k.2.1, fun i l => old₁ (k.2.2 i l)⟩⟩) slim₀ rfl bed.scalar.2 multiple move
    (fun l => (fraction l).imp_right (.imp_right (.imp (sub_le_sub_left (finer.trans solutionsNearlyGenerate₂.2) 1).trans (·.trans finer)))) solutionsNearlyGenerate₂.2
    (fun _ ⟨r, mem, _, z, e⟩ => ((clean (boxed r mem).2.1 (boxed r mem).1 z e).2 θ ⟨le_rfl, slender.2.trans narrow.2⟩).mono (𝟙 M) (fun _ _ => id) faint)
    fun x' k => ⟨z ⟨x', k⟩, Products.Spans.divides_of_isChart _ (chart ⟨x', k⟩), by
      rintro i x j p mem s on _ _ rfl rfl deg
      obtain ⟨p, rfl⟩ : ∃ b, cond b o 0 = p := by rcases mem with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨l, rfl⟩ : ∃ l : Option (κ ⊕ κ), l.elim 1 (Sum.elim σ τ) = s := by rcases on with rfl | ⟨l, e⟩ | ⟨l, e⟩; exacts [⟨none, rfl⟩, ⟨some (.inl l), e⟩, ⟨some (.inr l), e⟩]
      have := all ⟨x, j⟩ ⟨x', k⟩ i p l
      dsimp only [base] at this
      exact F.exact_of (this deg)⟩
  have above {a} m := amp (a := low a) ((bounds a m).2.1.add ((cw.add cE).smul zero_le_two)) (by module)
  have stock := source.exists_stock (V := V) (ι := ι) ⟨beam.row, beam.exact, fun a m x p y z b b' e e' δ δ0 θ θ0 => (beam.base a m x p y z b b' e e' δ δ0 θ θ0).mono fun f k i j =>
    (k i j).imp fun _ => .imp fun _ => .imp fun _ => .imp_left (.imp_right fun c => (c.add (ch.smul θ0.le)).congr)⟩ S.slim ε0.le (zero_le_one.trans C1) l₁
  have full {r b} {t : ℝ} (mem : r ∈ first) (late : Cvx (r - (w + (3 : ℝ) • h))) (i : t ∈ Icc (1 : ℝ) L) (e : r + t • E = b) :
      lack g (Products.GradedSubmodules.gen (a := (2 * s)⁻¹ • w + (2 : ℝ)⁻¹ • h) ⊤) b ≤ .ofReal η + .ofReal ε := by
    obtain ⟨v, step, eq, all⟩ := chain r (old₀ mem) ((congrArg _ (by module)).mp ((ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) ah (inv_pos.2 two_pos))
      ((late.add (ch.smul zero_le_two)).add (cw.smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le one_le_two s1)))))))
    have p := Nat.floor_le (mul_nonneg (zero_le_one.trans i.1) D0.le); have z := sub_nonneg.2 ((div_le_iff₀ D0).2 p)
    exact (lack_le _ _).trans (add_le_add (move ⌊t * D⌋₊ 1 (by grw [p, i.2]) ⟨r, mem, 0, le_rfl, by simp⟩ (by rw [← e]; module)
      ⟨z, (add_nonneg (sub_nonneg.2 ((le_div_iff₀ D0).2 (Nat.lt_floor_add_one (t * D)).le)) (one_div_pos.2 D0).le).trans_eq (by ring)⟩
      ⟨X.self.all.one (smul_nonneg z E0), isUnit_one⟩ ⟨(late.add (cE.smul (sub_nonneg.2 i.1))).congr (by rw [← e]; module),
        ((good r (old mem)).2.add (cE.smul (sub_nonneg.2 i.2))).congr (by rw [← e]; module)⟩)
      ((F.gen step m all eq).trans (by grw [← costly, ENNReal.ofReal_mul' η0.le]; norm_cast)))
  have rest : O.k - ((w + (2 : ℝ)⁻¹ • u) + E) = (2 : ℝ)⁻¹ • u := by rw [G.eq.1]; module
  have more : 4 * ε ≤ (2 ^ (d + 1) + (d + 4)) * ε := by
    linarith only [show 0 ≤ (2 ^ (d + 1) + d) * ε by positivity]
  obtain ⟨_, W', _, e, _, Δ, _, of, slim, firm, stock, smaller, image, lies, odd, steady⟩ := inside (c := (2 * s)⁻¹ • w + (2 : ℝ)⁻¹ • h) Γ bed.of S.slim stock (fun a m => by
      beta_reduce; rw [sub_self, add_zero]
      obtain ⟨mem, move⟩ := by simpa only [add_zero] using ((source.ties a m).2 0 (.head _)).imp_right (·.2.mem)
      rw [← Submodule.map_comp, show ι _ ∘ₗ hit M _ (low a) (y a) = Mx.lin (Γ.R.act (t a + β a • O.Z) (low a) (y a)) ∘ₗ ι _ from
        LinearMap.ext fun u => (bed.of.comm (Γ.good (bounds a m).1.1) (Γ.good (above m)) move u).symm, Submodule.map_comp]
      exact (beam.row _ mem _ (source.ties a m).1 _ rfl).1.map subset_union_left fun i j =>
        (Weak.lies_of_spare countable_empty fun g _ => congrFun₂ ((Γ.smul g move).symm.trans (congrArg _ ((scalar_lies (y a) ∅).fixed nofun))) i j).mono (by simp))
    (fun j a m => bed.odd j ((bounds a m).2.2.2.elim fun x k => k.2 ▸ (ample H).add (above m) (cu.smul (zero_le_two.trans k.1.1)))) (by
      rintro a m v k _ rfl
      obtain ⟨x, mem, t, ⟨p, q⟩, e⟩ := (bounds a m).1.2
      obtain ⟨i, le, l, ⟨z, j⟩, rfl⟩ : ∃ i ≤ n + d + 1, ∃ l, (0 ≤ l ∧ l ∈ [0, 1, 2, (d + 1 : ℝ)⁻¹]) ∧ v = i • ((w + (2 : ℝ)⁻¹ • u) + E) + l • h := by
        obtain e | e | ⟨i, l, rfl⟩ := k
        exacts [⟨0, by simp, 1, by simp [e]⟩, ⟨0, by simp, (d + 1)⁻¹, ⟨by positivity, by simp⟩, by simp [e]⟩, ⟨i, l, 0, by simp⟩]
      refine ⟨((Cvx.of (Weak.isConvex_of_ample (above m))).add ((((cw.add cv).add cE).smul i.cast_nonneg).add (ch.smul z))).congr, (full (t := t + i) ((early _).2 ⟨x, mem, i, le, l, j, rfl⟩)
        ((((cw.smul (sub_nonneg.2 (box x mem).1.1)).add (cq.smul (box x mem).2.1.1)).add (cw.smul (i + 1).cast_nonneg)).add ((ch.add (ch.smul z)).add (cv.smul i.cast_nonneg))).congr
        ⟨by linarith only [p, i.cast_nonneg (α := ℝ)], by rify at le; linarith only [q, le, room]⟩ (by rw [e]; module)).trans ?_⟩
      rw [← ENNReal.ofReal_add η0.le ε0.le]; exact ENNReal.ofReal_le_ofReal (by linarith only [more, four, ε0]))
    (fun a m => by
      obtain ⟨mem, -, move⟩ := (source.ties a m).2 ((d + 1 : ℝ)⁻¹ • h) (by simp)
      beta_reduce; rw [add_sub_cancel_left]
      refine (move.both (beam.row _ mem _ (source.ties a m).1 _ rfl).2.1).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul' ε0.le]; exact ENNReal.ofReal_le_ofReal (by linarith only [more, ε0]))
    (F := E) (S := (L + 2) • (w + E + h)) (fun t i => have t0 := (inv_pos.2 two_pos).trans_le i.1; have le := sub_nonneg.2 (div_le_one_of_le₀ (i.2.trans s1) s0.le)
      clean (t := 1 + t * γ / s) (am t0 ((cw.add cu).smul (div_pos t0 s0).le) rfl) (have k : t / s ∈ Icc (0 : ℝ) L := ⟨by positivity, by linarith only [le, room, K0, n0, d0]⟩
        ⟨_, k, 0, by simp, t, ⟨i.1, by linarith only [room, K0, n0, d0, i.2]⟩, _, k, by module⟩) (by positivity) (by dsimp only; rw [(eq_inv_smul_iff₀ s0.ne').2 ep]; module))
    ⟨cE, have z : 0 ≤ (N + 1) / (2 * s) - d * (L + 2) := sub_nonneg.2 ((le_div_iff₀ (by positivity)).2 (far'.trans (by simp)))
      (((((cw.add cE).add ch).smul z).add (((cE.smul γ0.le).add cu).smul (x := (N + 1) / (2 * s)) (by positivity))).add ((((cE.add ch).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ s1))).add cE).smul
        (x := (N + 1) / 2) (by positivity))).congr (by dsimp only; rw [(eq_inv_smul_iff₀ s0.ne').2 ep]; module)⟩
    (fun a m => (((((bounds a m).2.1.add half).add one).add cw).add ch).congr) ⟨am (inv_pos.2 two_pos) (cw.smul (by positivity)) (add_comm ..), am one_pos cp (by module),
      (((cE.smul γ0.le).add cu).smul (x := (2 * s)⁻¹) (by positivity)).congr (by dsimp only; rw [(eq_inv_smul_iff₀ s0.ne').2 ep]; match_scalars <;> field_simp <;> ring),
      am (x := 1 / 2) (by simp) ((cw.smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le one_le_two s1)))).add ((cE.add (cE.smul μ0)).add lead)) (by module), zero_le_one.trans C1⟩ fun a m => by
      obtain ⟨-, p, q, x, i, e⟩ := bounds a m
      exact ⟨(cu.smul (zero_le_two.trans i.1)).congr (eq_sub_of_add_eq' e), ((far a m).add cv).congr, ((((p.add half).add (less 1 1 one_pos (by simpa))).add (cw.add cE)).add ch).congr,
        top ((q.add ((cw.add cE).smul (x := L - K - 1) (by linarith only [room, n0, d0]))).add (ch.smul (x := L - 4) (by linarith only [room, K0, n0, d0]))).congr⟩
  have stout {a b : Deg H} {π : X.self.Ring} (low : Cvx (a - E - (O.p + h))) (c : Cvx (L • (w + E + h) - b)) (x : Cvx (b - a)) (y : Cvx (ζ • (O.p + h) - (b - a)))
      (m : π ∈ X.self.all.sec (b - a).1) (unit : IsUnit π) := (firm ζ narrow (b := b) low ((top c).add (cp.add ch)).congr x y m
    ((sub_le_self _ ζ0.le).trans (isUnit_iff_rank.1 (unit.map X.self.fn)).ge)).trans (ENNReal.ofReal_le_ofReal ((congrArg ω' (max_eq_left slender.2)).trans_le thin'))
  obtain ⟨old, rfl, covers⟩ := last slim Δ of lies odd stock (by
      constructor <;> dsimp only <;> rw [rest]
      · exact ⟨smul_nonneg (inv_pos.2 two_pos).le u0, cv, (((less ((d + 1) * L₁) 1 one_pos (by rwa [div_one])).add ch).smul (inv_pos.2 two_pos).le).congr⟩
      · exact fun a m => (bounds a m).2.2.2.elim fun x k => ⟨2 * x, ⟨by linarith only [k.1.1], by linarith only [k.1.2]⟩, .trans (by module) k.2⟩
      intro a m e k x i y j
      replace k : Cvx e ∧ Cvx (n • ((w + (2 : ℝ)⁻¹ • u) + E) + h - e) := by
        obtain rfl | ⟨i, l, rfl⟩ := k
        exacts [⟨ch, (((cw.add cv).add cE).smul n0).congr⟩, ⟨(((cw.add cv).add cE).smul i.cast_nonneg).congr, ((((cw.add cv).add cE).smul (sub_nonneg.2 (Nat.cast_le.2 (mem_Iic.1 l)))).add ch).congr⟩]
      exact ((stout (((((((bounds a m).2.1.add k.1).add (cv.smul i.1)).add half).add (less 1 1 one_pos (by simpa))).add (cw.add cp)).add (ch.smul zero_le_two)).congr
        (((((bounds a m).2.2.1.add k.2).add (((less (x + y + n) 1 one_pos (by grw [div_one, i.2, j.2, a₄])).add ch).smul (inv_pos.2 two_pos).le)).add ((cw.add cE).smul (x := L - K - 1 - n) (by linarith only [room, d0]))).add
          (ch.smul (x := L - 6) (by linarith only [room, K0, n0, d0]))).congr (cv.smul j.1).congr (((less y ζ ζ0 (by grw [j.2, a₂])).add (cv.smul j.1)).add (cp.smul ζ0.le)).congr
        (one_mem (v := y • (2 : ℝ)⁻¹ • u) (smul_nonneg j.1 (smul_nonneg (inv_pos.2 two_pos).le u0)) rfl) isUnit_one).trans (ENNReal.ofReal_le_ofReal 
          ((le_mul_of_one_le_left (by positivity) (le_add_of_le_of_nonneg (one_le_pow₀ one_le_two) (by positivity))).trans' (by linarith only [more, four, ε0])))))
    firm cE (fun a m => let ⟨_, p, _, x, i, e⟩ := bounds a m; ((((p.add (cu.smul (sub_nonneg.2 i.1))).add ((cp.smul (sub_nonneg.2 s2)).smul zero_le_two)).add
      ((cE.smul (sub_nonneg.2 part)).smul zero_le_two))).congr (by dsimp only; linear_combination (norm := module) e + (2 : ℝ) • ep)) steady ⟨big, am (a := O.p + h) one_pos cp (by module), (cw.add cv).add cE, ch, C1, by linarith only [l₂]⟩ (show Cvx O.Z from G.eq.2.1 ▸ cE.smul (inv_pos.2 (one_pos.trans_le G.eq.2.2)).le)
    (((whole.add cu).add (ch.smul (sub_nonneg.2 ((one_le_div γ0).2 (share.2.trans s1))))).smul (L + 2).cast_nonneg).congr
    (show _ = (4 : ℝ) • h + μ • E by dsimp only; rw [rest]; module) fun a m => by
      obtain ⟨-, p, q, x, i, e⟩ := bounds a m
      refine ⟨above m, ((p.add (half.smul zero_le_two)).add (cu.smul (sub_nonneg.2 i.1))).congr (by linear_combination (norm := module) e), top (((((q.add slight).add (cu.smul (sub_nonneg.2 i.2))).add
        ((cw.add cE).smul (x := L - K - 1) (by linarith only [room, n0, d0]))).add (ch.smul (x := L - 5) (by linarith only [room, K0, n0, d0]))).congr (by linear_combination (norm := module) -e))⟩
  obtain ⟨new, twisted, same⟩ := old.exists_twist (δ := δ) ((ch.smul zero_le_four).add (cE.smul μ0)) ch solutionsNearlyGenerate₂.1.le (by linarith only [l₃])
  obtain ⟨final, eq, widened⟩ := back new sharp
  exact ⟨W', e, final, widened (twisted covers), image, eq ▸ fun a => ⟨(same a).1.trans_le (smaller _).1, fun _ _ k => (same a).2 ((smaller _).2 _ _ k)⟩⟩

end FormsAsCovers.Summit.Robustness.Compare
