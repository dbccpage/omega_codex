import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Layers
import Gln.GaussianModel.AllRanks.Volume.SystemsNearUnits
import Gln.GaussianModel.AllRanks.Variety.StructureModule
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Field

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Place Grand.Volume Filter Topology MeasureTheory
open Grand.Variety (Consts Serves emb ideal emb_mk)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {d : ℕ} {c c' : I → F} {ε Λ : ℝ}

variable (K F) in
@[reducible] def withConsts [Serves K F] : CField F where
  const := (emb K F).toRingHom.range
  isClosed_const := (emb K F).isometry.isClosedEmbedding.isClosed_range
  smul_const := by rintro g _ ⟨c, rfl⟩; exact ⟨g • c, map_smul (emb K F) g c⟩
  regular_const := by rintro _ ⟨c, rfl⟩; obtain ⟨d, e⟩ := OpField.regular c; exact ⟨_, ⟨d, rfl⟩, by simp only [← map_mul, e]⟩
  fraction_const := let ⟨c, h⟩ := OpField.exists_fraction (R := K); ⟨emb K F c, ⟨c, rfl⟩, by rwa [OpHom.rank_map]⟩
  swaps_const g T x c f := let ⟨θ, u, l, e⟩ := Serves.out (K := K) g T x c f; ⟨emb K F θ, ⟨θ, rfl⟩, u.map _, (OpHom.lies_iff _).2 l, e⟩

def Graded.Has (𝓦 : Graded 𝓒) (c : I → F) : Prop := ∃ a, 𝓒.Sub (single c) (𝓦.W a)

namespace Graded.Has
variable {𝓦 : Graded 𝓒}

theorem of_mem {V a} (h : 𝓒.Sub V (𝓦.W a)) (m : ∀ᶠ i in 𝒰, c i ∈ sp K (V i)) : 𝓦.Has c := ⟨a, .trans (.of_span (m.mono fun _ m => finsetSpan_le.2 (by simpa using m))) h⟩

theorem const (x : I → K) : 𝓦.Has (coeff F x) := of_mem (𝓦.one 0) <| .of_forall fun i => by
  simpa using (sp K (1 : Finset F)).smul_mem (.op (x i)) (Submodule.subset_span (Finset.mem_singleton_self 1))

theorem add (h : 𝓦.Has c) (k : 𝓦.Has c') : 𝓦.Has (c + c') := let ⟨a, h⟩ := h; let ⟨b, k⟩ := k
  of_mem ((h.trans (𝓦.mono (a.le_add_right b))).sup (k.trans (𝓦.mono (b.le_add_left a))))
    (.of_forall fun _ => add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))

theorem copy (h : 𝓦.Has c) (g : I → 𝔖) : 𝓦.Has (g • c) := h.imp fun _ h => (copy_single g c ▸ h.copy g).trans (𝓦.copy _ _)

theorem mul [Serves K F] (h : 𝓦.Has c) (k : 𝓦.Has c') : 𝓦.Has (c * c') := by
  have unit {c} (h : 𝓦.Has c) (u : IsUnit c) : 𝓦.Has (c * c') := by
    obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k
    obtain ⟨g, o⟩ := exists_separatedFamilies_smul (𝓦.W b) (single c)
    exact ⟨_, map_mul single c c' ▸ ((k.trans (𝓦.le_copy g b)).unit_mul u.val_inv_mul).trans (𝓦.mul h (𝓦.copy g b) o.symm)⟩
  have (i : I) : ∃ γ : K, IsUnit (c i - emb K F γ) ∧ IsUnit (0 - emb K F γ) := by
    let _ := withConsts K F
    obtain ⟨γ, g⟩ := (CField.serves F).exists_generic (Set.to_countable {c i, 0})
    obtain ⟨x, e : emb K F x = γ⟩ := γ.mem
    obtain ⟨_, -, a⟩ := (g.mono (B := {c i}) (by simp)).resolvent
    obtain ⟨_, -, b⟩ := (g.mono (B := {0}) (by simp)).resolvent
    exact ⟨x, e ▸ ⟨.of_mul_eq_one _ a, .of_mul_eq_one _ b⟩⟩
  choose γ u u' using this
  simpa [add_mul] using (unit (h.add (const (-γ))) (Pi.isUnit_iff.2 (by simpa [sub_eq_add_neg] using u))).add (unit (const γ) (Pi.isUnit_iff.2 (by simpa using u')))

end Graded.Has

variable [Countable I]

local notation "lim" => UltraPower.mk 𝒰

theorem tail_near (p : 0 < Λ) (c c' : I → F) (M N) : 𝓒.tail (single c * M ⊔ N) Λ ≤ ‖lim c - lim c'‖ + 𝓒.tail (single c' * M ⊔ N) Λ :=
  𝓒.tail_le_add p (map_sub lim c c' ▸ UltraPower.tendsto_rank 𝒰 (c - c')) <| .of_forall fun i => finsetSpan_le.2 fun s m => by
    obtain m | m := Finset.mem_union.1 m
    · obtain ⟨_, a, x, b, rfl⟩ := Finset.mem_mul.1 m
      exact Submodule.mem_sup.2 ⟨c' i * x, Submodule.subset_span (Finset.mem_union_left _ (Finset.mul_mem_mul (by simp) b)), (c - c') i * x, ⟨x, rfl⟩, by
        simp [Finset.mem_singleton.1 a, sub_mul]⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_union_right _ m))

structure Functions (𝓦 : Polar 𝓒 d) where
  L : Type
  [field : CField L]
  j : InPower K F L 𝒰
  const (x : I → K) : ∃ s ∈ consts L, lim (coeff F x) = j.hom s
  mem {c : I → F} : 𝓦.Has c → ∃ s, lim c = j.hom s
  dense : Fractions fun s => ∃ q, 𝓦.Sec j q s

attribute [instance] Functions.field

variable [GaussianFoundations.Unbounded (𝒰 : Filter I)] {𝓦 : Polar 𝓒 d}

theorem exists_ore [Serves K F] (p : 0 < ε) : ∃ δ > 0, ∀ c q β σ, 𝓦.Has β → 𝓦.Has σ → lim (q * σ) = lim c → ‖1 - lim (q * β)‖ ≤ δ →
    ∃ β' σ', 𝓦.Has β' ∧ 𝓦.Has σ' ∧ IsUnit (lim σ') ∧ σ' ⫫ c ∧ ‖lim c * lim σ' - lim β'‖ ≤ ε := by
  obtain ⟨θ, θ0, move⟩ := exists_move (K := K) (F := F) (𝒰 := 𝒰) p
  refine ⟨θ / 4, by positivity, fun c q β σ ⟨a, hβ⟩ ⟨b, hσ⟩ e near => ?_⟩
  obtain ⟨t, t0, large⟩ := ((eventually_gt_atTop 0).and ((((tendsto_const_div_atTop_nhds_zero_nat (a + b : ℝ)).add_const 1).pow d).eventually_lt_const
    (u := 1 + θ / 2) (by simpa))).exists
  obtain ⟨g, o⟩ := exists_separatedFamilies_smul (𝓦.W t) (single c ⊔ single β ⊔ single σ)
  have le := 𝓦.copy g t
  have mult := (𝓦.mult t).congr le.le (𝓦.le_copy g t).le
  generalize g • 𝓦.W t = V at *
  obtain ⟨P, κ, one, base, reads⟩ := 𝓒.bases (Set.to_countable {single c, 1 ⊔ V, single c * (1 ⊔ V) ⊔ (1 ⊔ V)})
  replace le := (𝓦.one t).sup le
  replace mult := mult.sup (M := 1) (fun Λ p => ((le.le.tail_le p).trans_eq (mul_left_cancel₀ p.ne' ((𝓦.mult t Λ p).trans (mult Λ p).symm))))
  replace o := Apt.one.sup o
  have v0 : 0 < 𝓦.vol * t ^ d := by have := 𝓦.pos; positivity
  have Λ0 := add_pos v0 v0
  have r := (reads (1 ⊔ V) (by simp)).1
  have o' := (reads (single c) (by simp)).1.apart
  have h := move 𝓒 (single c) _ _ P κ _ _ mult mult v0 (le_sup_left.trans (le_mul_of_one one _))
    (by rw [sup_idem]; exact separatedFamilies_sup_right.2 ⟨(separatedFamilies_sup_right.1 (separatedFamilies_sup_right.1 o).1).1.symm, o'⟩) r r (reads _ (by simp)).1 <| by
    grw [tail_near Λ0 c (q * σ), e, sub_self, norm_zero, zero_add, sup_comm]
    nth_rw 1 [← one_mul (1 ⊔ V)]
    nth_rw 1 [← map_one single]
    grw [tail_near Λ0 1 (q * β), map_one, near, map_mul single, map_mul single, mul_assoc (single q), mul_assoc (single q), ← mul_sup', 𝓒.tail_single_mul Λ0,
      (((𝓦.mul hβ le (separatedFamilies_sup_right.1 (separatedFamilies_sup_right.1 o).1).2.symm).trans (𝓦.mono (s' := a + b + t) (by omega))).sup
        ((𝓦.mul hσ le (separatedFamilies_sup_right.1 o).2.symm).trans (𝓦.mono (by omega)))).le.tail_le Λ0, mul_add, 𝓦.mult _ _ Λ0, min_le_left]
    rw [div_add_one (by positivity), div_pow, div_lt_iff₀ (by positivity)] at large
    push_cast; nlinarith [𝓦.pos]
  obtain ⟨σ', h⟩ := h.choice
  obtain ⟨g, away⟩ := exists_apart_copy σ' c
  obtain ⟨x, k⟩ := Eventually.choice (r := fun i (x : 𝔖 × F) => x.2 ∈ sp K (((1 ⊔ V) * P) i) ∧ ‖c i * g • σ' i - x.1 • x.2‖ ≤ ε) <| h.mono fun i ⟨_, _, s, y, n, l⟩ => by
    obtain ⟨π, e, f⟩ := (s (c i) (by simp) (σ' i) (by simp)).exists_glue (g := 1) (h := g) (by simpa using (away.apply i).symm.apply i)
    obtain ⟨x, m, _, ⟨z, rfl⟩, q⟩ := Submodule.mem_sup.1 (finsetSpan_le.1 l (c i * σ' i) (by simp))
    refine ⟨(π, x), m, ?_⟩
    grw [← one_smul 𝔖 (c i), ← e, ← f, ← smul_mul', ← smul_sub, rank_smul, ← q, add_sub_cancel_left, rank_mul_le_left, n]
  have sub := (Counter.Sub.of_base one base r.apart).trans le
  refine ⟨_, _, (Graded.Has.of_mem (c := (x · |>.2)) sub (k.mono fun _ => And.left)).copy (x · |>.1), (Graded.Has.of_mem sub (h.mono fun _ => And.left)).copy fun _ => g,
    isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank ..) (tendsto_nhds_of_eventually_eq (h.mono fun _ h => by simpa using isUnit_iff_rank.1 h.2.1))), away, ?_⟩
  rw [← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank ..) (k.mono fun _ => And.right)

instance [Serves K F] : Nonempty (Functions 𝓦) := by
  let _ := withConsts (UltraPower K 𝒰) (UltraPower F 𝒰)
  have const {x} : x ∈ consts (UltraPower F 𝒰) ↔ ∃ c : I → K, lim (coeff F c) = x :=
    (UltraPower.mk_surjective 𝒰).exists.trans (exists_congr fun c => (emb_mk c).congr_left)
  let B : CSubring (UltraPower F 𝒰) := {
    carrier := {x | ∃ c, 𝓦.Has c ∧ lim c = x}
    zero_mem' := ⟨_, .const 0, by simp⟩
    one_mem' := ⟨_, .const 1, by simp⟩
    neg_mem' := fun ⟨c, h, e⟩ => ⟨_, h.mul (.const (-1)), by simp [e]⟩
    add_mem' := fun ⟨c, h, e⟩ ⟨c', k, f⟩ => ⟨_, h.add k, by simp [e, f]⟩
    mul_mem' := fun ⟨c, h, e⟩ ⟨c', k, f⟩ => ⟨_, h.mul k, by simp [e, f]⟩
    smul_mem' g _ := fun ⟨c, h, e⟩ => ⟨g • c, h.copy fun _ => g, by rw [mk_copy, e]⟩
    const_le _ m := let ⟨c, e⟩ := const.1 m; ⟨_, .const c, e⟩ }
  let Near (x : UltraPower F 𝒰) (ε : ℝ) (z : UltraPower F 𝒰 × UltraPower F 𝒰) := ∃ β ∈ B, ∃ σ ∈ B, IsUnit σ ∧ σ ⫫ z ∧ ‖x * σ - β‖ ≤ ε
  have fresh {x ε} (h : Near x ε (x, x)) (z) : Near x ε z := by
    obtain ⟨β, m, σ, n, u, o, l⟩ := h
    obtain ⟨g, p⟩ := exists_apart_copy σ (x, z)
    obtain ⟨π, e, f⟩ := (apart_prod.1 o).1.exists_glue (g := g) (h := 1) (by simpa using (apart_prod.1 p).1)
    exact ⟨π • β, B.smul_mem π m, π • σ, B.smul_mem π n, isUnit_copy_iff.2 u, e ▸ (apart_prod.1 p).2, by
      rwa [← one_smul 𝔖 x, ← f, ← smul_mul', ← smul_sub, rank_smul]⟩
  have mem {x} (m : x ∈ B) (ε) (p : 0 < ε) (z) : Near x ε z := ⟨x, m, 1, one_mem B, isUnit_one, one_apart, by simp [p.le]⟩
  let R : ConstSubfield (UltraPower F 𝒰) := {
    carrier := {x | ∀ ε > 0, ∀ z, Near x ε z}
    zero_mem' := mem (zero_mem B)
    one_mem' := mem (one_mem B)
    const_le _ m := mem (B.const_mem m)
    neg_mem' h ε p z := let ⟨β, m, σ, n, u, o, l⟩ := h ε p z; ⟨-β, neg_mem m, σ, n, u, o, by rwa [neg_mul, ← neg_sub', norm_neg]⟩
    add_mem' {x y} h k ε p z := by
      obtain ⟨β, m, σ, n, u, o, l⟩ := h _ (half_pos p) (x + y, x + y)
      obtain ⟨β', m', σ', n', u', o', l'⟩ := k _ (half_pos p) (x + y, σ)
      rw [apart_prod] at o'
      refine fresh ⟨_, add_mem (mul_mem m n') (mul_mem m' n), _, mul_mem n n', u.mul u', o.mul (apart_prod.2 ⟨o'.1, o'.1⟩), ?_⟩ z
      grw [show (x + y) * (σ * σ') - (β * σ' + β' * σ) = (x * σ - β) * σ' + (y * σ' - β') * σ by linear_combination (norm := noncomm_ring) -y * o'.2.commute.eq,
        norm_add_le, rank_mul_le_left, rank_mul_le_left, l, l', add_halves]
    mul_mem' {x y} h k ε p z := by
      obtain ⟨β, m, σ, n, u, o, l⟩ := h _ (half_pos p) (x * y, y)
      obtain ⟨β', m', σ', n', u', o', l'⟩ := k _ (half_pos p) (x * y, x * y)
      rw [apart_prod] at o
      refine fresh ⟨_, mul_mem m m', _, mul_mem n n', u.mul u', (apart_prod.2 ⟨o.1, o.1⟩).mul o', ?_⟩ z
      grw [show x * y * (σ * σ') - β * β' = (x * σ - β) * (y * σ') + β * (y * σ' - β') by linear_combination (norm := noncomm_ring) -x * o.2.commute.eq * σ',
        norm_add_le, rank_mul_le_left, rank_mul_le_right β, l, l', add_halves]
    smul_mem' g x h ε p z := let ⟨β, m, σ, n, u, o, l⟩ := h ε p (g⁻¹ • z)
      ⟨_, B.smul_mem g m, _, B.smul_mem g n, isUnit_copy_iff.2 u, by simpa using o.smul g, by rwa [← smul_mul', ← smul_sub, rank_smul]⟩
    isClosed' := isClosed_of_closure_subset fun x h ε p z => by
      obtain ⟨y, h, k⟩ := Metric.mem_closure_iff.1 h _ (half_pos p)
      obtain ⟨β, m, σ, n, u, o, l⟩ := h _ (half_pos p) z
      exact ⟨β, m, σ, n, u, o, by grw [norm_sub_le_norm_sub_add_norm_sub _ (y * σ), l, ← sub_mul, rank_mul_le_left, ← dist_eq_norm, k, add_halves]⟩
    inverse_mem' {x} h ε p := by
      by_cases i : IsUnit x
      swap; · exact Ring.inverse_non_unit x i ▸ mem (zero_mem B) ε p
      obtain ⟨δ, δ0, ore⟩ := exists_ore (𝓦 := 𝓦) p
      obtain ⟨_, ⟨β, m, rfl⟩, _, ⟨σ, n, rfl⟩, u, o, l⟩ := h δ δ0 (x, x)
      obtain ⟨c, e⟩ := UltraPower.mk_surjective 𝒰 (Ring.inverse x)
      obtain ⟨q, f⟩ := (UltraPower.mk_surjective 𝒰).exists.1 (i.mul u).exists_left_inv
      obtain ⟨β', σ', m, n, u, o, l⟩ := ore c q β σ m n (i.mul_right_cancel (by rw [e, map_mul, mul_assoc, (apart_prod.1 o).1.commute.eq, f, Ring.inverse_mul_cancel _ i]))
        (by grw [← f, map_mul, ← mul_sub, rank_mul_le_right, l])
      have k : lim σ' ⫫ lim c := ((o.of fun g f => by rw [← mk_copy, f]).symm.of fun g f => by rw [← mk_copy, f]).symm
      exact e ▸ fresh ⟨_, ⟨β', m, rfl⟩, _, ⟨σ', n, rfl⟩, u, apart_prod.2 ⟨k, k⟩, l⟩ }
  let j : InPower K F R.Field 𝒰 := ⟨R.incl, fun m => const.1 (R.incl_mem_consts.2 m)⟩
  have sec {x} (m : x ∈ B) : ∃ s, R.incl s = x ∧ ∃ q, 𝓦.Sec j q s := (R.exists_incl (mem m)).imp fun s f =>
    let ⟨c, ⟨a, h⟩, e⟩ := m; ⟨f, a, c, 1, 1 * a, a, e.trans f.symm, h, one_pos, by simp, fun _ => Graded.sub_power h⟩
  refine ⟨R.Field, j, fun x => (sec ⟨_, .const x, rfl⟩).imp fun s h => ⟨R.incl_mem_consts.1 (const.2 ⟨x, h.1.symm⟩), h.1.symm⟩,
    fun h => (sec ⟨_, h, rfl⟩).imp fun _ h => h.1.symm, fun x ε p => ?_⟩
  obtain ⟨β, m, σ, n, u, -, l⟩ := (show R.incl x ∈ R by simp) ε p 0
  obtain ⟨β, rfl, m⟩ := sec m
  obtain ⟨σ, rfl, n⟩ := sec n
  exact ⟨β, σ, ‹_›, ‹_›, (SubAux.isUnit_map R.incl).1 u, l⟩

namespace Functions
variable (Φ : Functions 𝓦)

abbrev Place := Pt (Entire Φ.L) × Bar

def value (x : Φ.Place) (c : I → F) : x.1.Field := special x.1 (Function.invFun Φ.j.hom (lim c))

def Moderate (μ : Measure Φ.Place) : Prop :=
  ∀ q s, 𝓦.Sec Φ.j q s → height μ.fst s ≤ .ofReal (10 * q) ∧ (IsUnit s → height μ.fst (Ring.inverse s) ≤ .ofReal (10 * q))

protected def Dominates (A : ℕ → ℕ → Set (I → F)) (b : I → F) : Prop := ∀ μ, IsProbabilityMeasure μ → Φ.Moderate μ →
  (∀ j t, ∀ c ∈ A j t, ∀ᵐ x ∂μ, (j * x.2 - 5 * t : ℝ) ≤ v (Φ.value x c)) → ∀ᵐ x ∂μ, (x.2 : ℝ) ≤ mean (Φ.value x b)

variable {Φ}

omit [GaussianFoundations.Unbounded (𝒰 : Filter I)] in
theorem value_eq {s} (e : lim c = Φ.j.hom s) (x) : Φ.value x c = special x.1 s := by rw [value, e, Function.leftInverse_invFun Φ.j.hom.injective]

omit [GaussianFoundations.Unbounded (𝒰 : Filter I)] in
theorem Moderate.finite {μ} (h : Φ.Moderate μ) (a : Φ.L) : ∀ᵐ y ∂μ.fst, a ∈ (special y).finite := ae_finite_of_closure <| Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨β, σ, ⟨q, m⟩, ⟨r, n⟩, u, d⟩ := Φ.dense a _ (half_pos p)
  exact ⟨β * Ring.inverse σ, (((height_mul_le ..).trans (add_le_add (h _ _ m).1 ((h _ _ n).2 u))).trans_lt (by finiteness)).ne,
    by rw [dist_eq_norm, rank_sub_fraction u]; linarith⟩

theorem Dominates.follows {𝔞 : Filtration 𝓦.toGraded} {b : I → F} (h : Φ.Dominates 𝔞.sec b) (deg : 𝓒.Sub (single b) (𝓦.W 1)) (unit : ∃ σ ∈ 𝔞.sec 1 0, IsUnit σ)
    (inv : IsUnit b) : Follows 𝓦 𝔞.sec b := by
  have units {y s} (e : lim y = Φ.j.hom s) (u : IsUnit y) : IsUnit s := (SubAux.isUnit_map Φ.j.hom).1 (e ▸ u.map _)
  have degs (j t c) (m : c ∈ 𝔞.sec j t) := Counter.Sub.trans m (𝔞.le j t)
  obtain ⟨s, e⟩ := Φ.mem ⟨1, deg⟩
  refine Rules.follows Φ.j (fun μ p m k => ?_) Φ.dense (let ⟨σ, m, u⟩ := unit; (Φ.mem ⟨_, degs _ _ σ m⟩).imp fun _ e => ⟨⟨σ, m, e⟩, units e u⟩) (units e inv) e deg degs
  simpa only [value_eq e] using h μ p m fun j t c m => let ⟨s, e⟩ := Φ.mem ⟨_, degs j t c m⟩; by simpa only [value_eq e] using k j t s ⟨c, m, e⟩

end Functions
end FormsAsCovers.Blur.Skoda
