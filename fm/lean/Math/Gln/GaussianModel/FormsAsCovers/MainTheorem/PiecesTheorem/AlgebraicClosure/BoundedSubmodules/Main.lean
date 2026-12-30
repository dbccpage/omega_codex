import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SequenceHeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.BoundedDegreeLimit
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels FormsAsCovers.Powers Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding SubField)
open Maass (FieldUltraproduct FieldUltrapower ulim uiter)
open Grand (Arith)
open Grand.Volume (Exact)

local notation "𝒰" => hyperfilter ℕ

section

variable {K : Lin} [Tensor K] [Complete K] [Products K] {ι : Type} (M : Kron K ι) (d : Op K)

structure IsSteady (t : K.Sub Unit → ℝ) (n₀ : ℕ) (η α δ : ℝ) : Prop where
  spectator {T X Z} : IsModuleOn M T X → On (M.sites ∪ M.spare ∪ T)ᶜ Z → irregularity d ⊥ X ≤ η → |t (X ⊓ Z) - rk Z * t X| ≤ α * rk Z
  robust {n : ℕ} {X X' : ℕ → K.Sub Unit} {Z Z' : K.Sub Unit} {R} : n ≤ n₀ → Monotone X → Monotone X' → X 0 = ⊥ → X' 0 = ⊥ →
    (∀ l, IsModule M (X l) ∧ X l ≤ Z) → (∀ l, IsModule M (X' l) ∧ X' l ≤ Z') → On (M.sites ∪ M.spare)ᶜ Z → On (M.sites ∪ M.spare)ᶜ Z' → δ ≤ rk Z → rk Z' = rk Z →
    ∑ l ∈ .range n, irregularity d (X l) (X (l + 1)) ≤ η * rk Z → ∑ l ∈ .range n, irregularity d (X' l) (X' (l + 1)) ≤ η * rk Z →
    Relates (n := n) M.letter (η * rk Z) X X' R → t (X' n) ≤ t (X n) + α * rk Z

variable {M d} {R : Set (Op K)} {c n n₀ : ℕ} {C α β γ γ₀ δ ε η ζ : ℝ} {t : K.Sub Unit → ℝ} {P Y : K.Sub Unit} {U : Set Site}

theorem Paired.test_le {Z Z' D D'} (h : Paired M ε γ U P Y n Z Z' D D') (s : IsSteady M d t ⌈ε / γ⌉₊ η α δ) (thick : δ ≤ rk Z)
    (mod : IsModuleOn M U P) (l : Lies (M.sites ∪ M.spare) d)
    (sq : d * d = 0) (C0 : 0 ≤ C) (γ0 : 0 < γ) (le : (4 * C + 1) * ε ≤ η) (pure : ∀ X, IsModule M X → irregularity d ⊥ X ≤ C * (rise M X + γ))
    (p : irregularity d ⊥ P ≤ η) (y : irregularity d ⊥ Y ≤ η) : t Y ≤ t P + 3 * α := by
  obtain ⟨⟨T, c, dT, a, a'⟩, o, ⟨V, mod', o'⟩, z, e, short, b, b', R, r⟩ := h
  have ε0 : 0 < ε := lt_of_lt_of_le (by positivity) short
  have same : up (.id K) d = d := Op.graph_inj.1 (by simp)
  have side {P Z D U} (mod : IsModuleOn M U P) (o : On (M.sites ∪ M.spare ∪ U)ᶜ Z) (a : M.IsChain T n D) (b : ∀ l, (n + 1) * rise M (P ⊓ Z ⊓ D l) ≤ ε * rk Z) :
      (∀ l, IsModule M (P ⊓ Z ⊓ D l) ∧ P ⊓ Z ⊓ D l ≤ Z) ∧ On (M.sites ∪ M.spare)ᶜ Z ∧
        ∑ l ∈ .range n, irregularity d (P ⊓ Z ⊓ D l) (P ⊓ Z ⊓ D (l + 1)) ≤ η * rk Z := by
    replace o := On.mono o (Set.compl_subset_compl.2 Set.subset_union_left)
    have w l : M.IsWild (.id K) (P ⊓ Z ⊓ D l) :=
      (((isWild_iff (j := .id K)).2 ⟨U, mod⟩).inf (.value (fun _ _ _ _ _ _ => rk_tens) o)).inf ((isWild_iff (j := .id K)).2 ⟨T, c, dT, a.keeps l⟩)
    have sum := sum_irregularity_le l sq C0 ε0.le (fun X x => by
      rw [same]; exact (pure X (isWild_iff.1 x)).trans_eq (by rw [← tilt_eq_rise M (.id K)]; rfl)) short w o (fun _ => inf_le_left.trans inf_le_right)
      fun l => le_of_eq_of_le (congrArg _ (tilt_eq_rise M (.id K))) (b l)
    rw [same] at sum
    exact ⟨fun l => ⟨isWild_iff.1 (w l), inf_le_left.trans inf_le_right⟩, o, sum.trans (mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg Z))⟩
  obtain ⟨m, v, sum⟩ := side mod o a b
  obtain ⟨m', v', sum'⟩ := side mod' o' a' (e ▸ b')
  have big : ε * rk Z ≤ η * rk Z := by gcongr; nlinarith
  have key := s.robust (n := n) (Nat.lt_ceil.2 ((lt_div_iff₀ γ0).2 (by linarith))).le (fun _ _ l => inf_le_inf_left (P ⊓ Z) (a.mono l))
    (fun _ _ l => inf_le_inf_left (Y ⊓ Z') (a'.mono l)) (by simp [a.zero]) (by simp [a'.zero]) m m' v v' thick e sum (e ▸ sum') ⟨r.low, r.high, r.total.trans big,
      r.onto.trans big, r.injective.trans big, r.single.trans big, fun i => (r.commutes i).imp fun _ => .imp_left big.trans'⟩
  simp only [a.last le_rfl, a'.last le_rfl, inf_top_eq] at key
  have := e ▸ (abs_le.1 (s.spectator mod' o' y)).1
  exact le_of_mul_le_mul_left (by linarith [(abs_le.1 (s.spectator mod o p)).2]) z

theorem inequalities (h : ∀ U P, IsModuleOn M U P → Reduces M d R c ε γ₀ ζ δ U P) (l : Lies (M.sites ∪ M.spare) d) (sq : d * d = 0) (C0 : 0 ≤ C) (ζ0 : 0 < ζ) (ζγ : ζ ≤ γ)
    (small : γ ≤ γ₀) (top : rise M ⊤ ≤ γ₀)
    (good : ∀ Y, IsModule M Y → IsShallow R c ζ Y → -γ ≤ rise M Y - ζ ∧ irregularity d ⊥ Y + ζ ≤ C * (rise M Y - ζ + γ)) :
    (∀ P, IsModule M P → -γ ≤ rise M P ∧ irregularity d ⊥ P ≤ C * (rise M P + γ)) ∧
    ∀ {t α β η}, (4 * C + 1) * ε ≤ η → IsSteady M d t ⌈ε / γ₀⌉₊ η α δ → 0 ≤ β + 3 * α → (∀ Y, IsModule M Y → IsShallow R c ζ Y → -β ≤ rise M Y + t Y) →
      ∀ P, IsModule M P → -γ ≤ t P → -β - 3 * α - ζ ≤ rise M P + t P := by
  have all P : IsModule M P → -γ ≤ rise M P ∧ irregularity d ⊥ P ≤ C * (rise M P + γ) := fun ⟨U, m⟩ => by
    obtain ⟨Y, s, r, y, i⟩ := (h U P m).shadow
    obtain ⟨a, b⟩ := good Y y s
    exact ⟨by linarith, by linear_combination i + b + C * r⟩
  refine ⟨all, fun {t α β η} le s z low P ⟨U, m⟩ bound => ?_⟩
  obtain big | tight := le_total γ (rise M P)
  · linarith
  obtain ⟨Y, shallow, r, n, _, _, _, _, thick, pair⟩ := (h U P m).twin ⟨fun X x => by linarith [(all X x).1], top, tight.trans small⟩
  have y : IsModule M Y := pair.right.imp fun _ => And.left
  have γε : γ ≤ ε := by nlinarith [pair.short, n.cast_nonneg (α := ℝ)]
  have reg {X} (x : IsModule M X) (r : rise M X ≤ 3 * ε) : irregularity d ⊥ X ≤ η := by
    linear_combination (all X x).2 + C * (r + γε) + le + ζ0.le + ζγ + γε
  linarith [low Y y shallow, pair.test_le s thick m l sq C0 (by linarith) le (fun X x => (all X x).2.trans (by gcongr)) (reg ⟨U, m⟩ (by linarith)) (reg y (by linarith))]

end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {ι J : Type} [Countable J]

structure Graded {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) (𝒮 : Ultrafilter J)
    [Unbounded (𝒮 : Filter J)] (S : Set Site) (R : ℕ → Set (Op (h.seqs 𝒮).lin)) (w : ℝ) (H : ℕ → ℝ → ℕ) : Prop where
  pos : 0 < w
  low {m a} : a ∈ R m → ∀ ε > 0, h.Low 𝒮 (H m ε * w) ε ((h.seqs 𝒮).incl a.graph)
  frac {m : ℕ} {a x} : Lies Sᶜ a → up (h.seqs 𝒮).incl a = ultraproductOpHom 𝒮 x → (∀ᶠ j in 𝒮, Spanned k σ (m * w) ![x j] ∧ Lies Sᶜ (x j)) → ∀ ε > 0, IsFrac (R (H m ε)) ε a

theorem Spanned.mono {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} {s t} {α : Type*} {a : α → Op Ω} (l : s ≤ t) :
    Spanned k σ s a → Spanned k σ t a | ⟨X, S, stock, size, rest⟩ => ⟨X, S, stock.imp_right (·.mono l), size.mono l, rest⟩

section

variable {Ω : ℕ → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Products (Ω n)] {k : ∀ n, SubField (Ω n)} [∀ n, Exact (k n)] {σ : ∀ n, SitedFieldEmbedding F.Sq (Ω n)}
  {h : ∀ n, IsGeneric (k n) (σ n)} {𝒮 : ℕ → Ultrafilter J} [∀ n, Unbounded (𝒮 n : Filter J)] {N : KroneckerSequence (fun n => ((h n).seqs (𝒮 n)).lin) ι} {w : ℕ → ℝ}
  {H : ℕ → ℝ → ℕ} {d : ∀ n, Op ((h n).seqs (𝒮 n)).lin} {R : ∀ n, ℕ → Set (Op ((h n).seqs (𝒮 n)).lin)}
  (f : ∀ n, Filtered (N.term n) (d n) (R n) (1 / (n + 1))) (g : ∀ n, Graded (h n) (𝒮 n) N.sites (R n) (w n) H)
include g

theorem exists_of_spanned {m : ℕ} {x : ∀ n, J → Op (Ω n)} (l : ∀ n j, Lies N.sitesᶜ (x n j)) (s : ∀ᶠ n in 𝒰, ∀ᶠ j in 𝒮 n, Spanned (k n) (σ n) (m * w n) ![x n j]) :
    ∃ a, ultralimitOperator a ∈ fractions (lowRing f) ∧ ∀ᶠ n in 𝒰, up (SubField.incl _) (a n) = ultraproductOpHom (𝒮 n) (x n) := by
  obtain ⟨a, e⟩ := skolem.1 <| s.mono fun n s => (range_graph_iff ((h n).seqs (𝒮 n)).incl (y := ultraproductOpHom (𝒮 n) (x n))).1 <| by
    rw [SubField.range_incl, graph_ultraproductOpHom]
    refine (isBounded (𝒮 n) (fun _ => h n) fun _ => one_pos).mem fun ε p => ?_
    obtain ⟨D, D0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop p).eventually_ge_atTop (m * w n))).exists
    exact ⟨D, D0, s.mono fun j ⟨X, S, _, size, r, one, mem⟩ => ⟨X, S, (size.le (by positivity)).trans (by simpa using big), r, one, _, mem 0, by simpa using p.le⟩⟩
  refine ⟨a, fun ε p U c => ?_, e⟩
  have ex n : ∃ τ b b', (Lies Uᶜ τ ∧ b ∈ R n (H m ε + 1) ∧ b' ∈ R n (H m ε + 1)) ∧
      (IsFrac (R n (H m ε)) ε (a n) → 1 - ε ≤ ‖τ‖ ∧ ‖τ - b‖ ≤ ε ∧ ‖a n * τ - b'‖ ≤ ε) := by
    by_cases q : IsFrac (R n (H m ε)) ε (a n)
    · obtain ⟨τ, o, big, ⟨b, u, v⟩, b', u', v'⟩ := q U c
      exact ⟨τ, b, b', ⟨o, (f n).mono (by simp) u, (f n).mono (by simp) u'⟩, fun _ => ⟨big, v, v'⟩⟩
    · exact ⟨0, 0, 0, ⟨.of_fixed smul_zero, (f n).zero _, (f n).zero _⟩, (absurd · q)⟩
  choose τ b b' mem near using ex
  replace near := (s.and e).mono fun n ⟨s, e⟩ => near n ((g n).frac ((up _).lies_iff.1 (e ▸ lies_ultraproductOpHom _ (l n))) e (s.mono fun j s => ⟨s, l n j⟩) ε p)
  refine ⟨ultralimitOperator τ, lies_ultralimitOperator (mem · |>.1), ge_of_tendsto (tendsto_norm_ultralimitOperator τ) (near.mono fun _ => And.left), ⟨_, ultralimitOperator_mem_lowRing f (mem · |>.2.1), ?_⟩, _,
    ultralimitOperator_mem_lowRing f (mem · |>.2.2), ?_⟩
  · rw [← map_sub]; exact le_of_tendsto (tendsto_norm_ultralimitOperator _) (near.mono fun _ h => h.2.1)
  · rw [← map_mul, ← map_sub]; exact le_of_tendsto (tendsto_norm_ultralimitOperator _) (near.mono fun _ h => h.2.2)

theorem exists_subfield : ∃ (E : SubField (FieldUltraproduct 𝒰 fun n => ((h n).seqs (𝒮 n)).lin)) (_ : Products E.lin),
    .uprod 𝒰 (fun n => ((k n).upow (𝒮 n)).preimage (SubField.incl _)) ≤ E ∧ AlgClosedIn E ⊤ ∧ (∀ a ∈ lowRing f, E a.graph) ∧
    ∀ a, E (Op.graph a) → Lies N.sitesᶜ a → a ∈ fractions (lowRing f) := by
  have inner n := isBounded (𝒮 n) (fun _ => h n) fun _ => one_pos
  have outer := isBounded (uiter 𝒰 𝒮) (w := (w ·.1)) (h ·.1) (g ·.1 |>.pos)
  let ψ := (Maass.FieldUltraproduct.flatten 𝒰 𝒮 fun n _ => Ω n).comp (.uprod 𝒰 fun n => ((h n).seqs (𝒮 n)).incl)
  let E := (bounded (uiter 𝒰 𝒮) (w ·.1) (h ·.1)).preimage ψ
  have := fun n => exact_preimage (k := (k n).upow (𝒮 n)) (inner n).const_le
  have const : .uprod 𝒰 (fun n => ((k n).upow (𝒮 n)).preimage ((h n).seqs (𝒮 n)).incl) ≤ E := by
    rintro _ _ _ ⟨X, _, x, rfl⟩
    exact outer.const_le ((Maass.FieldUltraproduct.uprod_flatten (F := fun n _ => k n)).2 ⟨_, inferInstance, x, by simp⟩)
  have eq {a : ∀ n, Op ((h n).seqs (𝒮 n)).lin} {x : ∀ p : ℕ × J, Op (Ω p.1)} (e : ∀ᶠ n in 𝒰, up (SubField.incl _) (a n) = ultraproductOpHom (𝒮 n) fun j => x (n, j)) :
      up ψ (ultralimitOperator a) = ultraproductOpHom (uiter 𝒰 𝒮) x := Op.graph_inj.1 <| by
    rw [graph_ofFEmb, graph_ultralimitOperator, graph_ultraproductOpHom, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.uprod_ultralimit]
    refine .trans (congrArg _ (Maass.ultralimit_eq_iff.2 (tendsto_const_nhds.congr' (e.mono fun n e => ?_)))) (Maass.FieldUltraproduct.flatten_ultralimit fun n j => (x (n, j)).graph)
    simp only [← graph_ofFEmb, e, graph_ultraproductOpHom, dist_self]
  have terms (a : ∀ n, Op ((h n).seqs (𝒮 n)).lin) : ∃ x : ∀ p : ℕ × J, Op (Ω p.1), ∀ n, up (SubField.incl _) (a n) = ultraproductOpHom (𝒮 n) fun j => x (n, j) := by
    choose x e using fun n => ultraproductOpHom_surjective (𝒮 n) (up (SubField.incl _) (a n))
    exact ⟨fun p => x p.1 p.2, (e · |>.symm)⟩
  have prod := Exact.hasProducts _ const
  refine ⟨E, prod.lin, const, fun _ _ X _ => outer.closed.preimage ψ prod.rich ?_, ?_, fun a m l => mem_fractions fun ε p U c => ?_⟩
  · obtain ⟨X, -, rfl⟩ := Maass.exists_ultralimit_eq X
    exact (Maass.FieldUltraproduct.uprod_flatten (F := fun n _ => k n ⊔ (σ n).range)).2 ⟨_, inferInstance, fun n => (inner n).le (SubField.incl_mem _ (X n)), by simp⟩
  · rintro _ ⟨m, a, mem, rfl⟩
    obtain ⟨x, e⟩ := terms a
    change (bounded _ _ _) (ψ _)
    rw [← graph_ofFEmb, eq (.of_forall e), graph_ultraproductOpHom, bounded_ultralimit_iff_eventually_small _ _ fun p : ℕ × J => (g p.1).pos]
    refine fun ε p => ⟨H m (ε / 2), pos_of_mul_pos_left ((g 0).low (mem 0) _ (half_pos p)).1 (g 0).pos.le,
      Maass.eventually_uiter.2 (.of_forall fun n => ((g n).low (mem n) _ (half_pos p)).eventually ?_)⟩
    rw [← graph_ofFEmb, e, graph_ultraproductOpHom, dist_self]; linarith
  obtain ⟨a, rfl⟩ := ultralimitOperator_surjective a
  obtain ⟨x, off, e⟩ : ∃ x : ∀ p : ℕ × J, Op (Ω p.1), (∀ p, Lies N.sitesᶜ (x p)) ∧ ultraproductOpHom (uiter 𝒰 𝒮) x = up ψ (ultralimitOperator a) := by
    obtain ⟨x, e⟩ := ultraproductOpHom_surjective _ (up ψ (ultralimitOperator a))
    obtain ⟨T, far, t, l⟩ := ((up ψ).lies_iff.2 l).exists_countable
    choose V v o using fun p => exists_lies (x p)
    obtain ⟨π, fix, sub⟩ := exists_move t (Set.countable_iUnion v) N.countable (by clear * - far; grind)
    exact ⟨(π • x ·), fun p => (((o p).mono (Set.subset_iUnion V p)).image π).mono sub, by rw [← smul_ultraproductOpHom, e, l.fixed fix]⟩
  obtain ⟨C, fr⟩ := outer.fraction (x := x) (by rw [← graph_ultraproductOpHom, e, graph_ofFEmb]; exact m) ε p
  have ex p : ∃ b τ : Op (Ω p.1), (Lies N.sitesᶜ b ∧ Lies (N.sites ∪ U)ᶜ τ) ∧ (IsFraction (k p.1) (σ p.1) (C * w p.1) ε (x p) →
      (Spanned (k p.1) (σ p.1) (⌈C⌉₊ * w p.1) ![b] ∧ Spanned (k p.1) (σ p.1) (⌈C⌉₊ * w p.1) ![τ]) ∧ 1 - ε ≤ ‖τ‖ ∧ ‖x p * τ - b‖ ≤ ε) := by
    by_cases q : IsFraction (k p.1) (σ p.1) (C * w p.1) ε (x p)
    swap; · exact ⟨0, 0, ⟨.of_fixed smul_zero, .of_fixed smul_zero⟩, (absurd · q)⟩
    obtain ⟨b, τ, s, o, big, near⟩ := q _ (N.countable.union c)
    replace s := s.mono (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (g p.1).pos.le)
    obtain ⟨π, fix, far⟩ := Lies.exists_copy (x := x p * τ) ((lying (Op _) N.sitesᶜ).mul_mem (off p) (o.mono (by simp))) N.countable (Nominal.lies b)
    exact ⟨π • b, τ, ⟨far, o⟩, fun _ => ⟨⟨s.copy π (by simp), s.copy 1 (by simp)⟩, big, by rwa [← fix, ← smul_sub, rank_smul]⟩⟩
  choose b τ o near using ex
  replace near := fr.mono near
  obtain ⟨b', mb, eb⟩ := exists_of_spanned f g (x := fun n j => b (n, j)) (fun _ _ => (o _).1) (Maass.eventually_uiter.1 (near.mono fun _ h => h.1.1))
  obtain ⟨τ', mτ, eτ⟩ := exists_of_spanned f g (x := fun n j => τ (n, j)) (fun _ _ => (o _).2.mono (by simp)) (Maass.eventually_uiter.1 (near.mono fun _ h => h.1.2))
  refine ⟨ultralimitOperator τ', (up ψ).lies_iff.1 (eq eτ ▸ lies_ultraproductOpHom _ fun p => (o p).2.mono (by simp)), ?_, ⟨_, mτ, by simp [p.le]⟩, _, mb, ?_⟩
  · rw [← (up ψ).rank_map, eq eτ]; exact ge_of_tendsto (tendsto_ultraproductOpHom ..) (near.mono fun _ h => h.2.1)
  · rw [← (up ψ).rank_map, map_sub, map_mul, eq eτ, eq eb, ← e, ← map_mul, ← map_sub]; exact le_of_tendsto (tendsto_ultraproductOpHom ..) (near.mono fun _ h => h.2.2)

end

theorem exists_degree (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {ε : ℝ} (pos : 0 < ε) : ∃ γ > 0, ∀ ζ > 0, ∃ c,
    ∀ (F : CoverField L) [IsCover F] (J : Type) [Countable J] (S T : Set Site) (H : ℕ → ℝ → ℕ), ∃ B : ℕ,
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] (_ : Emb k₀ k.lin) {σ : SitedFieldEmbedding F.Sq Ω} {h : IsGeneric k σ} {𝒮 : Ultrafilter J}
      [Unbounded (𝒮 : Filter J)] {M : Kron (h.seqs 𝒮).lin ι} {d R w}, M.sites = S → M.spare = T → Filtered M d R (1 / (B + 1)) → Graded h 𝒮 S R w H →
      ∀ U P, IsModuleOn M U P → Reduces M d (R B) c ε γ ζ (1 / (B + 1)) U P := by
  refine (eventually_reduces k₀ ι pos).imp fun γ => .imp_right fun all ζ p => (all ζ p).imp fun c all F _ J _ S T H => ?_
  by_contra! bad
  choose Ω _ _ _ k _ hard σ h 𝒮 _ M d R w sites spare f g U P mod bad using bad
  obtain ⟨l, t⟩ := exists_kroneckerSequence M
  let N : KroneckerSequence _ ι := ⟨M, S, T, sites 0 ▸ (M 0).countable, spare 0 ▸ (M 0).spare_countable, sites 0 ▸ spare 0 ▸ (M 0).disjoint, (sites · |>.le), (spare · |>.le), l, t⟩
  obtain ⟨E, _, const, alg, low, frac⟩ := exists_subfield (N := N) f g
  have mem n {κ : Type} [Finite κ] (X : k₀.Sub κ) : (k n).upow (𝒮 n) (Maass.udiag _ _ ((k n).incl (hard n X))) := SubField.subfieldUltrapower_udiag_iff.2 ((k n).incl_mem _)
  have le n := (isBounded (𝒮 n) (fun _ => h n) fun _ => one_pos).const_le
  let e n : Emb k₀ ((h n).seqs (𝒮 n)).lin := (SubField.toLin _).compEmb (((Maass.udiag _ _).comp (k n).incl).toEmb.comp (hard n)) fun _ _ X => le n (mem n X)
  obtain ⟨n, good⟩ := (all (N := N) f (E.toLin.compEmb (embLim e) fun _ _ X => const ⟨(e · X), inferInstance,
    fun n => (congrArg ((k n).upow (𝒮 n) ·) (SubField.incl_toLin (le n (mem n X)))).mpr (mem n X), rfl⟩) (e := E.incl) (by rwa [E.range_incl])
    (by rwa [E.range_incl]) (fun a l => frac _ (by rw [graph_ofFEmb]; exact E.incl_mem _) ((up _).lies_iff.2 l))
    (fun n => show Disjoint (S ∪ T) _ from sites n ▸ spare n ▸ (mod n).disjoint) mod).exists
  exact bad n good

end FormsAsCovers.Summit.Closed
