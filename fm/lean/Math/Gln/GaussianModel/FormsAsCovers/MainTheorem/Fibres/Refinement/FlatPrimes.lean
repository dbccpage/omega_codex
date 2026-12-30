import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThetaTail
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.LiesOver

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Period Filter NumberField
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (IsGauss IsChains IsFinite band RankOne)
open GaussianFoundations.Ideles (Place)
open scoped ContDiff

section
variable {P : Type} {Y : Space P} {S u : P → ℝ}

theorem eventually_nef {p : Sheaves P → Prop} (h : ∀ᶠ T in Y.rich, p T) : ∀ᶠ T₀ in Y.rich, ∀ T : Sheaves P, T.Nef = T₀.Nef → p T :=
  mem_countableGenerate_iff.2 <| (mem_countableGenerate_iff.1 h).imp fun _ ⟨l, c, k⟩ => ⟨l, c, fun _ m T e => k fun s x => by
    obtain ⟨u, -, rfl⟩ := l x
    exact e.ge (m _ x)⟩

theorem eventually_mem (m : u ∈ Y.Convex) : ∀ᶠ T in Y.rich, u ∈ T.Nef := CountableGenerateSets.basic ⟨u, m, rfl⟩

theorem twist_smul {v} (s : S ∈ Y.Div) (pos : 0 ≤ S) (a : u ∈ Y.Div) (b : v ∈ Y.Div) (e : ∀ p, 0 < S p → u p = v p) :
    ∀ᶠ T in Y.rich, ∀ (t : ℝ) M, T.LiesOn S M → T.twist (t • u) M = T.twist (t • v) M := by
  filter_upwards [eventually_div s, eventually_div a, eventually_div b, eventually_div (sup_div a b), eventually_div (inf_div a b)] with T s a b x y t M on
  refine twist_congr on ⟨s, pos⟩ (T.Div.smul_mem t a) (T.Div.smul_mem t b) ?_ fun p z => congrArg (t * ·) (e p z)
  obtain l | l := le_total 0 t
  exacts [Set.mem_of_eq_of_mem (funext fun _ => (mul_max_of_nonneg _ _ l).symm) (T.Div.smul_mem t x),
    Set.mem_of_eq_of_mem (funext fun _ => (antitone_mul_left l).map_min.symm) (T.Div.smul_mem t y)]

theorem flat_of (s : S ∈ Y.Div) (pos : 0 ≤ S) (a : u ∈ Y.Div) : Y.FlatOn {p | 0 < S p} u → ∀ᶠ T in Y.rich, T.Flat S u := fun ⟨⟨v, x, e⟩, w, y, k⟩ => by
  filter_upwards [eventually_div a, twist_smul s pos a (Space.mem_div x) fun _ q => e q, twist_smul s pos (Y.Div.neg_mem a) (Space.mem_div y) fun _ q => k q,
    eventually_mem x, eventually_mem y] with T d e k x y
  refine ⟨d, fun t => (le_total 0 t).elim (fun l => ⟨t • v, T.Nef.smul_mem l x, e t⟩) fun l => ⟨-t • w, T.Nef.smul_mem (neg_nonneg.2 l) y, fun M on => ?_⟩⟩
  rw [← k (-t) M on, neg_smul_neg]

end

variable {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (c : P → Chain n)

def fast (p : P) : ℝ := (c p).z / fdeg n
def slow (p : P) : ℝ := (c p).mirror.z
abbrev leg₂ := Summit.Cover.leg (c · |>.fieldMirror)

structure IsWide (𝔭 : Place (Fld n)) (S : P → ℝ) : Prop where
  div : S ∈ (total P).Div
  mem : S ∈ Set.Icc (Summit.Cover.special c 𝔭) (Summit.Cover.leg c 𝔭)
  finite (p : P) : 0 < S p → IsFinite (c p)

structure Fits (𝔭 : Place (Fld n)) (S : P → ℝ) (T : Sheaves P) : Prop where
  div : S ∈ T.Div ∧ Summit.Cover.leg c 𝔭 ∈ T.Div ∧ Summit.Cover.special c 𝔭 ∈ T.Div
  nef : fast c ∈ T.Nef
  flat : T.Flat S (fast c) ∧ T.Flat S (slow c) ∧ T.Flat S (leg₂ c 𝔭)
  steady (M : T.Ob) : T.LiesOn S M → ∀ a b : ℝ, T.twist (a • fast c + b • slow c) M = M
  grows : ∃ C ≥ 0, ∀ M, T.LiesOn (Summit.Cover.leg c 𝔭) M → ∀ a : ℝ, ∀ b ≥ 0, T.mass M + T.mass (T.twist (-(a • fast c + b • slow c)) M) ≤ C * T.mass M * (b + 1)

structure IsPlain (W : ℝ → ℝ) (U : P → ℝ) : Prop where
  continuous : Continuous W
  compact : HasCompactSupport W
  nonneg : 0 ≤ U
  eq (p : P) : (c p).z = 0 → U p = band (c p) W
  flat : (total P).FlatOn {p | IsFinite (c p)} U
  dom : ∃ L, (total P).Dominates L U ∧ (total P).ConvexOn {p | IsFinite (c p)} (-L)

class HasPlainBands where
  plain : (ℝ → ℝ) → P → ℝ
  spec {W : ℝ → ℝ} : ContDiff ℝ ∞ W → (∀ σ, 0 ≤ W σ) → (∃ U, IsPlain c W U) → IsPlain c W (plain W)

instance (priority := low) : HasPlainBands c := ⟨fun W => Classical.epsilon (IsPlain c W), fun _ _ => Classical.epsilon_spec⟩

def plain [HasPlainBands c] (W : ℝ → ℝ) : P → ℝ := HasPlainBands.plain c W

variable {c} [NeZero n] [IsGauss (Fld n)] [RankOne n] (k : IsChains c) {𝔭 : Place (Fld n)} {S U : P → ℝ} {W : ℝ → ℝ}
include k

theorem unit_fast (b) : (fun p => (c p).fieldAnomaly b) ∈ units P := Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (c p) b).symm) (k.unit _)
theorem unit_slow (b) : (fun p => (c p).fieldMirror.fieldAnomaly b) ∈ units P := Set.mem_of_eq_of_mem (funext fun p => (Graph.val_fmirror_anomalyExponent (c p) b).symm) (k.unit _)

theorem convex_slow (𝔭 : Place (Fld n)) : slow c ∈ (total P).Convex := by
  convert (total P).Convex.smul_mem (Module.finrank ℚ (Fld n)).cast_nonneg (Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) (unit_slow k) 𝔭).2.2
  ext p; simp [slow, Chain.fieldMirror_z, mul_div_cancel₀, Module.finrank_pos.ne']

theorem IsWide.fits (h : IsWide c 𝔭 S) : ∀ᶠ T in (total P).rich, Fits c 𝔭 S T := by
  obtain ⟨⟨-, l, z⟩, u, l', -⟩ := And.intro (Plain.leg_convex k.fixed (unit_fast k) 𝔭) (Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) (unit_slow k) 𝔭)
  have pos : 0 ≤ S := le_trans (Summit.Cover.special_nonneg c 𝔭) h.mem.1
  have z' := convex_slow k 𝔭
  have a (p) (q : 0 < S p) : fast c p = 0 := by simp [fast, (h.finite p q).1]
  have b (p) (q : 0 < S p) : slow c p = 0 := (h.finite p q).2
  have null {u} (m : u ∈ (total P).Convex) (e : ∀ p, 0 < S p → u p = 0) := flat_of h.div pos (Space.mem_div m) ⟨⟨0, zero_mem _, e⟩, 0, zero_mem _, fun p q => neg_eq_zero.2 (e p q)⟩
  filter_upwards [eventually_div h.div, eventually_div (Space.mem_div l), eventually_div (inf_div (Space.mem_div l) (Space.mem_div l')), eventually_mem z,
    null z a, null z' b, flat_of h.div pos (Space.mem_div l') ⟨⟨_, l', fun _ _ => rfl⟩, _, Divisors.unit_mem (Submodule.smul_mem _ (-Graph.step 𝔭) u), fun p q => by
      simp [Chain.fieldMirror_z, (h.finite p q).2, mul_comm]⟩,
    twist_smul h.div pos (Space.mem_div z) (zero_mem _) a, twist_smul h.div pos (Space.mem_div z') (zero_mem _) b,
    twist_smul (Space.mem_div l) (Summit.Cover.leg_nonneg c 𝔭) (Space.mem_div z) (zero_mem _) fun p q => by simp [Summit.Cover.sharp_of_leg (c := c) q],
    mass_pencil (slow := slow c) (by simpa [Chain.fieldMirror_z] using! isFlat_pole (k.fixed · |>.isFixed_fieldMirror) (unit_slow k) one_pos) one_pos] with T d₁ d₂ d₃ nef f₁ f₂ f₃ t₁ t₂ t₃ mass
  obtain ⟨R, one, dom⟩ := exists_dom f₂.1
  have p := cost_cut_constant_pos (T := T) one; have q := cost_cut_constant_pos (T := T) le_rfl
  have add (a b : ℝ) := T.twist_add (T.Div.smul_mem a f₁.1) (T.Div.smul_mem b f₂.1)
  simp only [smul_zero, T.twist_zero, one_smul] at t₁ t₂ t₃ mass
  refine ⟨⟨d₁, d₂, d₃⟩, nef, ⟨f₁, f₂, f₃⟩, fun M on a b => (add a b M).trans (by rw [t₂ b M on, t₁ a M on]), 1 + T.cost R + T.cost R * (T.cost 1 * (T.cost R + 1)),
    by positivity, fun M on a b pos => ?_⟩
  have m := T.mass_nonneg M
  erw [neg_add, ← neg_smul, ← neg_smul, add, t₃ _ _ ((thick_liesOn _).twist _ on), neg_smul]
  linarith [mass R one dom M b pos, show 0 ≤ (1 + T.cost R) * T.mass M * b + T.cost R * (T.cost 1 * (T.cost R + 1)) * T.mass M by positivity]

theorem exists_isPlain (d : ContDiff ℝ ∞ W) (s : HasCompactSupport W) (pos : ∀ σ, 0 ≤ W σ) : ∃ U, IsPlain c W U := by
  obtain ⟨⟨H, K, h, h', e⟩, N, u, le, fin⟩ := And.intro (k.flatOn_finite_band d s) (k.exists_cover d.continuous s)
  have M : H ⊔ N ∈ (total P).Convex := Divisors.sup_mem h (Divisors.unit_mem u)
  have A : (H + N) ⊔ (H ⊔ N) ∈ (total P).Convex := Divisors.sup_mem (Divisors.add_mem h (Divisors.unit_mem u)) M
  have eq : H ⊓ N ⊔ 0 = (H + N) ⊔ (H ⊔ N) - H ⊔ N := funext fun p => by dsimp; grind only [max_def, min_def]
  have all (p f) := And.intro (e p f) (And.intro (le p f) (Graph.band_nonneg (c p) pos))
  refine ⟨H ⊓ N ⊔ 0, d.continuous, s, le_sup_right, fun p z => ?_, ⟨⟨H, h, fun p f => ?_⟩, K, h', fun p f => ?_⟩, (H + N) ⊔ (H ⊔ N) + H ⊔ N,
    ⟨by rw [eq, add_add_sub_cancel]; exact add_mem A A, by rw [eq, add_sub_sub_cancel]; exact add_mem M M⟩, K + -(N + N),
    Divisors.add_mem h' (Divisors.unit_mem (neg_mem (add_mem u u))), fun p f => ?_⟩
  · by_cases f : IsFinite (c p)
    · simp [← (e p f).1, le p f, Graph.band_nonneg _ pos]
    simp [FormsAsCovers.Cover.Link.band_eq_zero_of_not_isFinite (k.fixed p) f, not_lt.1 (mt (fin p (.inl z)) f)]
  all_goals have := all p f; dsimp at *; clear * - this; grind only [max_def, min_def]

theorem IsPlain.holds (u : IsPlain c W U) (h : IsWide c 𝔭 S) : ∃ L, ∀ᶠ T in (total P).rich, T.Flat S U ∧
    (∀ M, T.LiesOn (Summit.Cover.leg c 𝔭) M → T.LiesOn U M → T.LiesOn (Summit.Cover.special c 𝔭) M) ∧
    T.Flat S L ∧ ∀ v ∈ [U, slow c, leg₂ c 𝔭], L + v ∈ T.Nef ∧ L - v ∈ T.Nef := by
  obtain ⟨⟨-, l, -⟩, -, l', -⟩ := And.intro (Plain.leg_convex k.fixed (unit_fast k) 𝔭) (Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) (unit_slow k) 𝔭)
  obtain ⟨⟨L, dom, flat⟩, C, one, meet⟩ := And.intro u.dom (Plain.exists_meet u.1 u.2 𝔭)
  have pos : 0 ≤ S := le_trans (Summit.Cover.special_nonneg c 𝔭) h.mem.1
  have nef {u} (m : u ∈ (total P).Convex) : ∀ᶠ T in (total P).rich, u ∈ T.Nef := eventually_mem m
  use L + slow c + leg₂ c 𝔭
  filter_upwards [h.fits k, flat_of h.div pos dom.div (u.flat.mono h.finite), eventually_inf (Space.mem_div l) dom.div,
    flat_of h.div pos (Space.mem_div dom.convex) ⟨⟨L, dom.convex, fun _ _ => rfl⟩, flat.mono h.finite⟩, nef dom.1, nef dom.2, nef dom.convex, nef (u := leg₂ c 𝔭) l', nef (convex_slow k 𝔭)]
    with T fits a inf b x y w l z
  refine ⟨a, fun M a b => (inf M a b).of_le C fun p q => ?_, (b.add fits.flat.2.1).add fits.flat.2.2, ?_⟩
  · rw [Summit.Cover.special, Pi.inf_apply _ (leg₂ c 𝔭), mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (inf_le_left.trans (le_mul_of_one_le_left (Summit.Cover.leg_nonneg ..) one))
      (by rw [Pi.inf_apply, u.eq p (Summit.Cover.sharp_of_leg (c := c) (lt_min_iff.1 q).1)]; exact meet _ (k.fixed p))
  simp only [List.forall_mem_cons]
  exact ⟨⟨by convert add_mem (add_mem x z) l using 1; abel, by convert add_mem (add_mem y z) l using 1; abel⟩,
    ⟨add_mem (add_mem (add_mem w z) l) z, by convert add_mem w l using 1; abel⟩, ⟨add_mem (add_mem (add_mem w z) l) l, by simpa using add_mem w z⟩, nofun⟩

omit k in
def noBoxes (F : Type) [Field F] [NumberField F] (Z : GaussianFoundations.Flow) : Boxes F Z Empty := ⟨nofun, nofun, nofun⟩

theorem exists_base [HasPlainBands c] {Z : GaussianFoundations.Flow} {𝒯 : AddSubmonoid (Z → ℝ)} (h : ∀ {ψ}, ψ ∈ 𝒯 → ψ ∈ Plain.smooth Z ∧ 0 ≤ ψ) :
    ∃ D : Base (noBoxes (Fld n) Z) (total P) 𝒯, (∀ ψ, D.band ψ = plain c (Plain.trace ψ)) ∧ D.z = Summit.Cover.leg c ∧ D.z' = leg₂ c ∧ ∀ ψ ∈ 𝒯, IsPlain c (Plain.trace ψ) (D.band ψ) := by
  obtain ⟨D, -, -, legs, eq⟩ := Plain.exists_base k (noBoxes (Fld n) Z) (fun {J} => J.elim) h
  let U (ψ : Z → ℝ) := plain c (Plain.trace ψ)
  have plain (ψ) (m : ψ ∈ 𝒯) : IsPlain c (Plain.trace ψ) (U ψ) := HasPlainBands.spec (h m).1.1 (fun _ => (h m).2 _) (exists_isPlain k (h m).1.1 (h m).1.2 fun _ => (h m).2 _)
  refine ⟨{ D with band := U, band_mem_div := (plain _ · |>.dom.choose_spec.1.div), bandFunctionNonneg := (plain _ · |>.nonneg), leBandFunction := nofun, band_le := fun m t l 𝔭 p q => ?_ },
    fun _ => rfl, funext₂ (legs · · |>.1), funext₂ (legs · · |>.2), plain⟩
  have z := Summit.Cover.sharp_of_leg (c := c) (q.trans_eq (legs 𝔭 p).1)
  rw [(plain _ m).eq p z, ← eq _ m p z]; exact D.band_le m t l 𝔭 p q

end FormsAsCovers.Summit.Fibres.Finer
