import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Defs
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.LiouvilleFinite
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Height
import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.PassageToModels
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Statement
import Gln.GaussianModel.SteinbergForms.Theta.Torus.PolarisationClasses

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian hiding Model
open GaussianFoundations Maass Legs Legs.Ordinary Filter Topology Matrix Finset
open scoped Pointwise ComplexOrder Matrix.Norms.Elementwise
open Real (log)

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype α] {A : Torus V ι} {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}
  {G H : Matrix ι ι ℂ} {y z : Polarised A} {a : α → V} {Y : α → L.Sub Unit} {w s t ν δ c h : ℝ} {p₀ q : ℕ}

theorem mor_of_acts {κ : τ → Type} {R : Chart κ} {m f K} (acts : Acts W R m f) (whole : Whole K c m) (p : 0 ≤ c) : f.Mor 0 fun _ => c • W.rat.div none := by
  obtain ⟨n, b, adm, e, rfl⟩ := acts.exists
  have one := W.sum_part (algebraMap (Motives.Fields.layer n) Motives.Qbar) (Rat.castHom _) none
  rw [show Adic.placesAbove₂ _ none = {none} by ext (_ | _) <;> simp, Subsingleton.elim (RingHom.comp _ (Rat.castHom _)) (Rat.castHom _)] at one
  simp only [sum_singleton, AllFields.part, Motives.Fields.NumberFieldEmbedding.weight, Module.finrank_self, Nat.cast_one, one_smul] at one
  rw [← one, smul_smul, mul_comm]
  exact Lin.Map.mor_iff.2 ⟨Wide.bdl_graph _ R adm, by
    simpa [Degrees.ht_top, Pi.zero_def, -Finsupp.single_mul] using ((W.wide (algebraMap _ _)).deg_graph R adm (whole.below p e).sizeLe).ge⟩

theorem exists_above (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (p : G.PosDef) (r : G ∈ Submodule.span ℝ {H | A.Rational H}) {U : Matrix ι ι ℂ → Prop} (u : ∀ᶠ H in 𝓝 G, U H) :
    ∃ H, A.Ample Λ H ∧ ∃ s > (0 : ℝ), (s • H - G).PosDef ∧ U (s • H) := by
  obtain ⟨c, o, u⟩ := (((by fun_prop : Continuous fun c : ℝ => c • G).tendsto' 1 G (one_smul ..)).eventually u.eventually_nhds).exists_gt
  obtain ⟨H, h⟩ := Theta.exists_classes A Λ .factorial (Submodule.smul_mem _ c r)
  obtain ⟨i, amp, u, l⟩ := ((h.ample (p.smul (one_pos.trans o))).and <| (h.tendsto.eventually u).and <| (h.tendsto.sub_const G).eventually <|
    eventually_posDef (by simpa only [sub_smul, one_smul] using p.smul (sub_pos.2 o))).exists
  have z : (0 : ℝ) < (Scale.factorial.N i : ℝ)⁻¹ := inv_pos.2 (mod_cast Scale.N_pos _ i)
  exact ⟨_, amp, _, z, l ((amp.posDef.smul z).1.sub p.1), u⟩

def cost (q : ℕ) (S r : ℝ) : ℝ := log q + log S + (1 + log r) ^ 2

structure Bounds (y : Polarised A) (S l r : ℝ) : Prop where
  frame : FrameLe y.frame S
  pos : 0 < l
  le_one : l ≤ 1
  one_le : 1 ≤ r
  weight (i) : y.weight i ∈ Set.Icc l (r * l)

theorem Bounds.cost_one_le_constant {S l r} (b : Bounds y S l r) (q) : 1 ≤ cost q S r := by
  have := Real.log_nonneg b.frame.one_le; have := Real.log_nonneg b.one_le; have := Real.log_natCast_nonneg q
  unfold cost; nlinarith

omit [Fintype α] in
theorem HasModel.mono {x : Problem V ι α} {ρ b R R'} : HasModel x p₀ ρ b R → R ≤ R' → HasModel x p₀ ρ b R'
  | ⟨s, K, D, p, gen, val, h⟩, l => ⟨s, K, D, p, gen, val, fun n z a d => (h n z a d).imp fun _ => .imp_right <| .imp_right <| .imp_right fun h e =>
    (h e).imp fun _ => .imp_right fun h f B k => by
      have : 0 ≤ B := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h f B k)) (by positivity)
      have : 0 ≤ Finsupp.weight x.weight d := by simpa using Congr.degree_le_weight (fun i => (x.weight_pos i).le) d
      grw [h f B k, l]⟩

variable [A.Algebraic]

abbrev problem (y : Polarised A) (h : A.Ample y.Λ H) (a : α → V) (ν : ℝ) : Problem V ι α := { y with A, H, ample := h, site := a, order _ := ν }

variable (A) in
theorem exists_hasModel' (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ C ≥ 1, ∀ᶠ p₀ in atTop, ∀ {α : Type} [Finite α] {y : Polarised A} {H} (h : A.Ample y.Λ H) {a : α → V} {q : ℕ} {S l r s : ℝ},
    y.Λ = Λ → 0 < q → (∀ p, p.Prime → p ∣ q → p ≤ p₀) → (∀ i, q • a i ∈ Λ) → Bounds y S l r → 0 < s →
      ∃ (k : ℕ) (p : 0 < k), ∀ ν, HasModel (problem y (h.nsmul p) a ν) p₀ (q : ℝ)⁻¹ (s⁻¹ * k) (C * (cost q S r / l)) := by
  obtain ⟨C, all⟩ := exists_hasModel A Λ
  refine ⟨|C| + Fintype.card ι + 2, by grw [← abs_nonneg, ← Nat.cast_nonneg]; simp, all.mono fun p₀ all α _ y H h a q S l r s e pq small site b ps => ?_⟩
  obtain ⟨k, p, m⟩ := all (problem y h a 0) rfl e pq small site b.frame b.pos b.one_le b.weight (inv_pos.2 ps)
  refine ⟨k, p, fun ν => (m fun _ => ν).mono ?_⟩
  have := Real.log_nonneg b.frame.one_le; have := Real.log_nonneg b.one_le; have := Real.log_natCast_nonneg q; have := b.pos
  rw [← mul_div_assoc]; gcongr ?_ / _
  nth_grw 1 [le_abs_self C]
  rw [← sub_nonneg, cost]; ring_nf; positivity

variable (A) in
theorem exists_heightLe (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ C ≥ (0 : ℝ), ∀ {α : Type} {x : Problem V ι α} {s b}, x.A = A → x.Λ = Λ → x.Generators s →
    (∀ F ∈ s, ValuesLe F (.exp b)) → ∀ n > 0, ∀ F ∈ s ^ n, F ∈ x.Θ n ∧ ValuesLe F (.exp (b * n)) ∧ ∀ a e ρ, SupLe ρ (.exp ((b + C * ‖x.H‖ * ρ ^ 2) * n)) ((F a).map e) := by
  refine (exists_supLe A Λ).imp fun C => .imp_right ?_
  rintro sup α x s b rfl rfl gen val n p F m
  obtain ⟨m, v⟩ := Problem.pow_induction (Q := fun n F => F ∈ x.Θ n ∧ ValuesLe F (.exp (b * n)))
    (fun F m => by simpa [Problem.Θ] using ⟨gen.span.le (Submodule.subset_span m), val F m⟩) (fun n F E f e => ⟨by
      rw [Problem.Θ, add_smul]; exact Torus.mul_mem_Θ f.1 e.1, fun a σ => by simpa [mul_add, Real.exp_add] using norm_mul_le_of_le (f.2 a σ) (e.2 a σ)⟩) p F m
  refine ⟨m, v, fun a e ρ => ?_⟩
  convert sup (x.ample.nsmul p) m v a e ρ using 1
  rw [← Real.exp_add, RCLike.norm_nsmul ℝ, nsmul_eq_mul]; ring_nf

variable [Nonempty ι] [DecidableEq ι] [HasAdic W]

theorem abs_solutions_le (p : 0 < w) (p' : 0 < s) (e : y.Λ = z.Λ) (i : y.ideal = z.ideal) (l : (s • z.pol - w • y.pol).PosSemidef) :
    |y.solutions W w ν a Y - z.solutions W s ν a Y| ≤ 1 - A.vol y.Λ (w • y.pol) / A.vol y.Λ (s • z.pol) :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (Polarised.below_of_le W _ p p' e l a (fun _ n _ => (congrFun i (ν * n)).le) Y),
    sub_le_iff_le_add'.2 (Polarised.below_of_ge W _ p p' e l a (fun _ n _ => (congrFun i (ν * n)).ge) Y)⟩

theorem solutions_le_add (p : 0 < s) (o : δ < 1) (l : |t - s| ≤ δ * s) : y.solutions W s ν a Y ≤ y.solutions W t ν a Y + Fintype.card ι * δ := by
  have key {s t : ℝ} (p : 0 < s) (l : s ≤ t) (k : t - s ≤ δ * t) : |y.solutions W s ν a Y - y.solutions W t ν a Y| ≤ Fintype.card ι * δ := by
    have q := p.trans_le l
    grw [abs_solutions_le p q rfl rfl (sub_smul t s y.pol ▸ y.posDef.posSemidef.smul (sub_nonneg.2 l)), Torus.vol_smul, Torus.vol_smul,
      mul_div_mul_right _ _ (Torus.vol_pos y.posDef).ne', ← div_pow, ← one_add_mul_sub_le_pow (le_trans (by simp) (div_pos p q).le), ← (div_le_iff₀ q).2 k]
    exact le_of_eq (by field)
  obtain ⟨a, b⟩ := abs_le.1 l
  obtain k | k := le_total s t
  · linarith [(abs_le.1 (key p k (by nlinarith))).2]
  · linarith [(abs_le.1 (key (by nlinarith) k (by linarith))).1]

structure Splits (P : QPlace) (S : Finset ι) (z y : Polarised A) : Prop where
  frame : z.frame = y.frame
  pol : z.pol = y.pol
  weight (i) : z.weight i = if i ∈ S then y.weight i / P.p else y.weight i
  le : z.Λ ≤ y.Λ
  index : z.Λ.toAddSubgroup.relIndex y.Λ.toAddSubgroup = P.p ^ #S
  proj : Legs.IsLimit P A y.Λ y.Λ (y.frame * diagonal (fun i => if i ∈ S then 1 else 0) * y.frame⁻¹)
  up : Legs.IsLimit P A y.Λ z.Λ (y.frame * diagonal (fun i => if i ∈ S then (P.p : Qbar) else 1) * y.frame⁻¹)
  down : Legs.IsLimit P A z.Λ y.Λ (y.frame * diagonal (fun i => if i ∈ S then (P.p : Qbar)⁻¹ else 1) * y.frame⁻¹)

variable (W) in
def Inherits (y : Polarised A) (w ν δ : ℝ) (a : α → V) (p₀ : ℕ) (h : ℝ) : Prop :=
  ∀ ⦃Y : α → L.Sub Unit⦄ ⦃S : Finset ι⦄ ⦃t : Finset ℕ⦄ ⦃u l m : ℝ⦄, (∀ i, Neutral (Y i)) → 0 < u → (∀ i, y.weight i = if i ∈ S then u else l) → (∀ p ∈ t, p.Prime ∧ p₀ < p) →
    (∀ P : QPlace, P.p ∈ t → ∃ z b, Splits P S z y ∧ (∀ i, b i - a i ∈ y.Λ ∧ z.Λ.mkQ (b i) ∈ tame z.Λ P.p) ∧ m ≤ z.solutions W w ((1 + 2 * δ) * ν) b Y) →
      (m - (Fintype.card ι + 4) * δ - y.solutions W w ((1 - δ) * ν) a Y) * (δ * ν / u / 2 * ∑ p ∈ t, log p) ≤ h

theorem inherits (amp : A.Ample y.Λ H) (pw : 0 < w) (ps : 0 < s) (pν : 0 < ν) (pδ : 0 < δ) (oδ : δ < 1) (above : (s • H - w • y.pol).PosSemidef)
    (near : 1 - A.vol y.Λ (w • y.pol) / A.vol y.Λ (s • H) ≤ δ) (height : (problem y amp a (ν / s)).HeightLe p₀ c) (ph : 0 ≤ h) (lt : c * s < h) : Inherits W y w ν δ a p₀ h := by
  intro Y S t u l m neutral pu two large many
  have config (z : Polarised A) (amp : A.Ample z.Λ H) (b : α → V) (t k) :
      ((problem z amp b (ν / s)).config W (.id _) t (k * s)).count Y = (problem z amp b (ν / s)).polarised.solutions W t (k * ν) b Y := by
    simp only [Problem.config, show k * s * (ν / s) = k * ν by field]; rfl
  obtain ⟨I⟩ := height.nonempty_rows τ (ν := (1 - δ) * s) ps (by nlinarith) (by nlinarith) lt
  obtain ⟨R, full⟩ := Problem.exists_full W I.basis ps
  choose f act ker using fun a => exists_acts full (.id _) (I.whole a).adm
  let M : Model L α := ⟨R.sites, R.sites.countable_toSet, fun a => (f a).graph, fun a => (act a).on⟩
  have same : M.config.Equiv ((problem y amp a (ν / s)).config W (.id _) s ((1 - δ) * s)) := .trans (Config.equiv_of_ker (funext fun a => (ker a).trans
    ((admissibleCommonKer_mono ((I.ker a).mono fun _ h => h.le)).antisymm (admissibleCommonKer_mono ((I.ker a).mono fun _ h => h.ge))))) ((I.basis.equiv _ ps full).comap _)
  have main := le_count_of_specialises (W := W) (I := M) (fun _ => rfl) ph (fun a => mor_of_acts (act a) ((I.whole a).map _) ph) neutral (t := t.subtype _)
    (Δ := δ * (ν / s) / u / 2 * s) (ε := 2 * δ) (s := m - (Fintype.card ι + 1) * δ) (by positivity) fun P mem => by
    obtain ⟨Q, has⟩ := P.exists_has
    replace mem : Q.p ∈ t := has.p_eq ▸ mem_subtype.1 mem
    obtain ⟨z, b, split, site, many⟩ := many Q mem
    have vol (H) : A.vol z.Λ H = Q.p ^ #S * A.vol y.Λ H := by rw [Torus.vol, Torus.covol_of_le split.le, split.index, Nat.cast_pow, mul_assoc]; rfl
    have splits : Problem.Splits Q S (problem z (amp.mono split.le) b (ν / s)) (problem y amp a (ν / s)) :=
      ⟨⟨⟨fun i j e => by simp only [two, e], split.weight, rfl, vol H, fun i => (site i).2⟩, rfl, rfl, split.le, fun i => (site i).1⟩, split.frame, split.proj, split.up, split.down⟩
    obtain ⟨t, close, k, pk, h⟩ := (splits.specialises pδ oδ.le pu (Δ := δ * (ν / s) / u / 2) (fun i m => by simp [two, m])
      fun _ _ => half_lt_self (by positivity)).exists_matrices W I (large _ mem).2 Function.surjective_id (fun _ => rfl) ps one_pos (by positivity) pδ oδ
    obtain ⟨B, d, fb⟩ := exists_isFull W (ι := fun _ => Fin k) (.const _) (.of_forall fun _ => ⟨0, pk⟩) R.sites.countable_toSet
    rw [Finset.disjoint_coe] at d
    obtain ⟨J, cong, below⟩ := h _ (isFull_tens full fb d)
    choose K _ whole using fun a => (cong a).1
    choose g act' ker' using fun a => exists_acts (isFull_tens full fb d) (.id _) (whole a).adm
    rw [one_mul] at close below
    let M' : Model L α := ⟨_, Finset.countable_toSet _, fun a => (g a).graph, fun a => (act' a).on⟩
    have same : M'.config.Equiv (.ofSubspaces W (.id _) (R.tens B d) fun a i => LinearMap.ker (J a i).mulVecLin) := Config.equiv_of_ker (funext ker')
    refine ⟨(problem z (amp.mono split.le) b (ν / s)).config W (.id _) t ((1 + 2 * δ) * s), ?_, M',
      fun Y => (below (.id _) Y).trans_eq (congrArg (· + _) (same id Y).symm), fun a =>
      (act' a).congruent has ((act a).copies fb d) ((whole a).map _) ((I.whole a).map _).copies (by positivity) (cong a).2⟩
    have one := abs_solutions_le (W := W) (ν := (1 + 2 * δ) * ν) (a := b) (Y := Y) (y := z) (z := (problem z (amp.mono split.le) b (ν / s)).polarised) pw ps rfl rfl (split.pol ▸ above)
    rw [vol, vol, mul_div_mul_left _ _ (pow_ne_zero _ (mod_cast Q.prime.ne_zero)), split.pol] at one
    have two := solutions_le_add (W := W) (ν := (1 + 2 * δ) * ν) (a := b) (Y := Y) (y := (problem z (amp.mono split.le) b (ν / s)).polarised) ps oδ close
    rw [config]; linarith [(abs_le.1 (one.trans near)).2]
  rw [show δ * (ν / s) / u / 2 * s = δ * ν / u / 2 by field, show M.config.count Y = _ from (same id Y).trans (config ..)] at main
  have one := (abs_solutions_le (W := W) (ν := (1 - δ) * ν) (a := a) (Y := Y) (y := y) (z := (problem y amp a (ν / s)).polarised) pw ps rfl rfl above).trans near
  rw [← sum_subtype_of_mem (fun p : ℕ => log p) fun p m => (large p m).1]
  exact (mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 one).1]) (by positivity)).trans main

omit [A.Algebraic] [Nonempty ι] [DecidableEq ι] in
theorem eventually_vol (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (p : G.PosDef) (pδ : 0 < δ) : ∀ᶠ H in 𝓝 G, 1 - A.vol Λ G / A.vol Λ H < δ ∧ ‖H‖ < ‖G‖ + 1 := by
  have z := (Torus.vol_pos (A := A) (Λ := Λ) p).ne'
  have c : Continuous (A.vol Λ) := by unfold Torus.vol; fun_prop
  exact (((tendsto_const_nhds.div (c.tendsto G) z).const_sub 1).eventually_lt_const (by simpa [z])).and (tendsto_norm.eventually_lt_const (lt_add_one _))

variable (W y a) in
theorem exists_inherits (pw : 0 < w) (pν : 0 < ν) (pδ : 0 < δ) (oδ : δ < 1) : ∃ p₀ h, Inherits W y w ν δ a p₀ h := by
  obtain ⟨H, amp, s, ps, above, near, -⟩ := exists_above y.Λ (y.posDef.smul pw) (Submodule.smul_mem _ _ y.real) (eventually_vol (A := A) y.Λ (y.posDef.smul pw) pδ)
  obtain ⟨c, pc, p₀, h⟩ := (problem y amp a (ν / s)).exists_heightLe₂
  exact ⟨p₀, _, inherits amp pw ps pν pδ oδ above.posSemidef near.le h (by positivity) (lt_add_one _)⟩

variable (W A) in
theorem eventually_inherits (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] {B : ℝ} (pB : 0 ≤ B) : ∀ᶠ C in atTop, ∀ᶠ p₀ in atTop, ∀ {α : Type} [Fintype α] {y : Polarised A} {a : α → V} {q : ℕ} {S l r ν δ : ℝ},
    y.Λ = Λ → 0 < q → (∀ p, p.Prime → p ∣ q → p ≤ p₀) → (∀ i, q • a i ∈ Λ) → Bounds y S l r → ‖y.pol‖ ≤ B / l → ν ∈ Set.Ioc 0 3 → δ ∈ Set.Ioo 0 1 →
      Inherits W y (q ^ 2) ν δ a p₀ (C * (cost q S r / l)) := by
  obtain ⟨C₁, o, model⟩ := exists_hasModel' A Λ
  obtain ⟨C₂, p, sup⟩ := exists_heightLe A Λ
  filter_upwards [eventually_gt_atTop (3 * C₁ + 1 + C₂ * (B + 1))] with C big
  filter_upwards [model] with p₀ model α _ y a q S l r ν δ e pq small site b size hν hδ
  have pw : (0 : ℝ) < q ^ 2 := by positivity
  obtain ⟨H, amp, s, ps, above, near, norm⟩ := exists_above y.Λ (y.posDef.smul pw) (Submodule.smul_mem _ _ y.real) (eventually_vol (A := A) y.Λ (y.posDef.smul pw) hδ.1)
  obtain ⟨k, pk, model⟩ := model amp e pq small site b ps
  obtain ⟨g, K, D, pD, gen, val, model⟩ := model (ν / (s / k))
  have eq : (s / k) • k • H = s • H := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by positivity)]
  have pl := b.pos; have pν := hν.1
  have inv : 1 / l ≤ cost q S r / l := by grw [b.cost_one_le_constant q]
  have one := (one_le_one_div pl b.le_one).trans inv
  generalize cost q S r / l = h at *
  have : 0 < C := big.trans_le' (by positivity)
  refine inherits (W := W) (amp.nsmul pk) (s := s / k) (c := C₁ * h * (ν / (s / k)) + (s⁻¹ * k + C₂ * ‖k • H‖ * (q : ℝ)⁻¹ ^ 2)) pw (by positivity) pν hδ.1 hδ.2 (eq ▸ above.posSemidef) (eq ▸ near.le)
    ⟨g, K, D, gen, fun n pn i d lt => ?_⟩ (by positivity) ?_
  · obtain ⟨μ, lead, int, rat, bound⟩ := model n pn i d
    refine ⟨μ, lead, int, fun F m => ⟨rat F m, fun σ => ?_⟩⟩
    obtain ⟨φ, eφ, bound⟩ := bound σ
    grw [← eφ, bound _ _ ((sup rfl e gen val n pn F m).2.2 _ σ _), lt, mul_assoc D, ← Real.exp_add, ← mul_assoc (C₁ * h), ← add_mul]
  have le : s * ‖H‖ * (q : ℝ)⁻¹ ^ 2 ≤ (B + 1) * h := by
    rw [norm_smul_of_nonneg ps.le, norm_smul_of_nonneg pw.le] at norm
    grw [norm, size, div_eq_mul_one_div B, inv]; field_simp; nlinarith [show (1 : ℝ) ≤ q ^ 2 from mod_cast pow_pos pq 2]
  calc _ = C₁ * h * ν + 1 + C₂ * (s * ‖H‖ * (q : ℝ)⁻¹ ^ 2) := by rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]; field
    _ < _ := by grw [le, hν.2]; nlinarith

end SteinbergForms.Theta.Many
