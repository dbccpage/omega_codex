import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.PairLimits
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.Main

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss Lines
open GaussianFoundations hiding Spot red
open FormsAsCovers.Blur.True (special)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {σ : Type} [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R : ℝ}

theorem box_pos (S : Gauss.Stage (matrices L) n σ β γ C R) : 0 < S.B ∧ 0 < S.M := by
  have := (Nat.cast_pos.2 S.p.2.pos).trans_le S.box.1
  constructor <;> exact Nat.pos_of_ne_zero fun e => by simp [e] at this

instance (S : Gauss.Stage (matrices L) n σ β γ C R) : NeZero S.B := .of_pos (box_pos S).1

instance (S : Gauss.Stage (matrices L) n σ β γ C R) : Nonempty S.grid.P :=
  Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun z => S.many.not_gt (by have := (box_pos S).2; rw [z, Nat.cast_zero, mul_zero]; positivity))

variable (b : Batch L σ β γ C R)

abbrev Pair : Type := b.Dir × (σ → Fin b.S.B) × b.Λ.H

def right (ω : Pair b) := b.S.right b.v b.Λ ω.1.1 ω.2.1 ω.2.2

abbrev pair (ω : Pair b) : Datum L n := ⟨b.S.p, b.v, b.left ω.1, b.scale, b.S.Z.model b.v (right b ω), fun _ _ => (Far.levels _).on_model⟩

instance : IsDirectedOrder (GenericityCondition L n × ℕ) := ⟨fun x y =>
  let ⟨d, a, b⟩ := exists_ge_ge x.1 y.1; ⟨(d, x.2 ⊔ y.2), ⟨a, le_sup_left⟩, b, le_sup_right⟩⟩

def PairMeetsCondition (x : GenericityCondition L n × ℕ) (ω : Pair b) : Prop := (b.S.Y.centre (b.S.grid.dir ω.1.1)).Meets x.1 ∧ (b.S.Z.centre (b.S.grid.slide ω.1.1 ω.2.1)).Meets x.1 ∧
  Linked (b.S.Y.centre (b.S.grid.dir ω.1.1)) (b.S.Z.centre (b.S.grid.slide ω.1.1 ω.2.1)) β x.2

open Classical in
def share (x : GenericityCondition L n × ℕ) (V : Set (Datum L n)) : ℝ := 𝔼 ω, if PairMeetsCondition b x ω ∧ pair b ω ∈ V then 1 else 0

variable {b} in
theorem PairMeetsCondition.mono {x y ω} (l : x ≤ y) : PairMeetsCondition b y ω → PairMeetsCondition b x ω
  | ⟨u, v, g, m, c, k, z, a, e⟩ => ⟨l.1 _ _ _ u, l.1 _ _ _ v, g, m, c, k, z, ⟨(Nat.cast_le.2 l.2).trans a.le, fun z h => a.out z (h.trans (Nat.cast_le.2 l.2))⟩, e⟩

variable [NeZero n]

def Surrounds (V : Set (Datum L n)) (U : Set (Touch L n)) : Prop := ∀ {I : Type} (𝒰 : Ultrafilter I) z, ∀ t ∈ U, Converges 𝒰 z t → ∀ᶠ i in 𝒰, z i ∈ V

theorem exists_pairs_near_contacts (k : IsCompact β) {V} (near : Surrounds V {t : Touch L n | t.label.1 ∈ β}) : ∃ x, ∀ γ C R, ∀ c ∈ Set.Ioc (0 : ℝ) 1, ∀ e : ∀ {p}, Root p → Root p,
    (∀ p (ε : Root p), (e ε).depth = c * ε.depth) → ∀ᶠ b in batchFilter L σ (β ∩ special n) γ C R, ∀ ω, PairMeetsCondition b x ω → { pair b ω with v := { b.v with ε := e b.v.ε } } ∈ V := by
  obtain ⟨d, B, s, key⟩ := exists_forall_meets_datum k (P := (· ∈ V)) fun 𝒰 z t m c => (near 𝒰 z t m c).exists
  refine ⟨(d, B), fun γ C R c ⟨c0, c1⟩ e depth => (eventually_spot (P := fun S v => ∀ y x, ∀ c ∈ s, |c.drift (S.Y.centre y) (S.Z.centre x) { v with ε := e v.ε }| ≤ 1 / (B + 1 : ℝ))
    fun S l near => eventually_all.2 fun y => eventually_all.2 fun x => s.eventually_all.2 fun t _ => ?_).mono fun b small ⟨⟨j, i⟩, k, i'⟩ ⟨x, y, z⟩ => ?_⟩
  · have k : Computes (l.map fun v => { v with ε := e v.ε }) S.𝕜.point := fun X Y θ =>
      tendsto_map'_iff.2 ((near X Y (θ * ⟨c, c0⟩)).congr fun v => by
        rw [Function.comp, Spot.count_eq, Spot.count_eq, show (θ * ⟨c, c0⟩).1 * v.unit = θ * Spot.unit { v with ε := e v.ε } by simp only [Spot.unit, depth, Positive.val_mul]; ring])
    exact eventually_map.1 ((show Tendsto (Gauss.Probe.drift t (S.Y.centre y) (S.Z.centre x)) _ _ from tendsto_drift k ..).abs.eventually_le_const (by rw [abs_zero]; positivity))
  have le := (depth _ b.v.ε).trans_le (mul_le_of_le_one_left b.v.ε.depth_pos.le c1)
  obtain ⟨D, u⟩ := b.S.Y.exists_disc (v := { b.v with ε := e b.v.ε }) (ε := b.v.ε) (by rwa [b.S.scale_left, one_mul]) (b.S.grid.dir j) b.Λ i (b.Λ.u i)
  obtain ⟨D', w⟩ := b.S.Z.exists_disc (v := { b.v with ε := e b.v.ε }) (ε := b.S.root b.v) (le.trans (b.S.scale_right ▸ (b.S.exists_root b.v).choose_spec.1))
    (b.S.grid.slide j k) b.Λ i' (b.Λ.u i')
  have := key _ _ _ _ _ x y z (small _ _) D D'
  simp only [datum, u, w] at this; exact this

variable (L) in
theorem exists_most (card : Fintype.card σ + 1 = frank n) (cell : β ∈ 𝓝 1) (k : IsCompact β) : ∃ γ ∈ linearGL n, absDet γ = 1 ∧ ∃ C > 0,
    ∀ x V, Surrounds V {t : Touch L n | t.label.1 ∈ β} → ∀ ε > 0, ∀ᶠ R in atTop, ∃ᶠ b in batchFilter L σ (β ∩ special n) γ C R, 1 - ε ≤ share b x V := by
  classical
  obtain ⟨γ, lin, det, C, C0, h⟩ := exists_batches L card cell
  refine ⟨γ, lin, det, C, C0, fun x V near ε p => ?_⟩
  obtain ⟨y, key⟩ := exists_pairs_near_contacts (σ := σ) k near
  obtain ⟨z, l, l'⟩ := exists_ge_ge x y
  refine (h z.1 z.2 ε p).mono fun R h => (h.and_eventually (key γ C R 1 (by simp) id (by simp))).mono fun b ⟨⟨bad, few, good⟩, mem⟩ => ?_
  refine le_trans ?_ (expect_le_expect (f := fun ω : Pair b => 1 - if (ω.1.1, ω.2.1) ∈ bad then (1 : ℝ) else 0) fun ω _ => ?_)
  · rw [expect_sub_distrib, Fintype.expect_const, sub_le_sub_iff_left]
    refine le_of_eq_of_le ?_ few
    have (f : _ → ℝ) : 𝔼 ω : Pair b, f (ω.1.1, ω.2.1) = 𝔼 j, f j := by simp only [← univ_product_univ, expect_product, Fintype.expect_const]
    rw [← expect_indicator_one, ← this]; simp only [Set.indicator_apply, mem_coe, Pi.one_apply]
  by_cases out : (ω.1.1, ω.2.1) ∈ bad
  · split_ifs <;> simp
  have fair : PairMeetsCondition b z ω := good _ _ out
  simp [out, fair.mono l, show pair b ω ∈ V from mem ω (fair.mono l')]

theorem exists_law {B : Set (Diagonal.Label n)} (h : ∀ x V, Surrounds V {t : Touch L n | t.label ∈ B} → ∀ ε > 0, ∀ᶠ R in atTop, ∃ᶠ b in batchFilter L σ β γ C R, 1 - ε ≤ share b x V) :
    ∃ μ : Law L n, μ.Within B ∧ ∀ x U V δ, Surrounds V U → δ < μ.prob U → ∃ᶠ R in atTop, ∃ᶠ b in batchFilter L σ β γ C R, δ < share b x V := by
  classical
  let K := {c : Set (Touch L n) × Set (Datum L n) × ℝ // Surrounds c.2.1 c.1 ∧ ∃ x, ∀ᶠ R in atTop, ∀ᶠ b in batchFilter L σ β γ C R, share b x c.2.1 ≤ c.2.2}
  have key (i : Finset K × ℕ) : ∃ s : (k : ℕ) × (Fin (k + 1) → Touch L n), (∀ j, (s.2 j).label ∈ B) ∧ ∀ c ∈ i.1, 𝔼 j, c.1.1.indicator 1 (s.2 j) ≤ c.1.2.2 + 1 / (i.2 + 1) := by
    let V := {z | ∃ t : Touch L n, t.label ∈ B ∧ ∀ c ∈ i.1, t ∈ c.1.1 → z ∈ c.1.2.1}
    obtain ⟨x, le⟩ := (i.1.image fun c => c.2.2.choose).exists_le
    obtain ⟨R, most, few⟩ := ((h x V (fun 𝒰 z t m k => (i.1.eventually_all.2 fun c _ => eventually_imp_distrib_left.2 (c.2.1 𝒰 z t · k)).mono fun _ x => ⟨t, m, x⟩) _
      (lt_min one_half_pos (Nat.one_div_pos_of_nat (n := i.2)))).and (i.1.eventually_all.2 fun c _ => c.2.2.choose_spec)).exists
    obtain ⟨b, most, few⟩ := (most.and_eventually (i.1.eventually_all.2 few)).exists
    obtain ⟨-, t₀, m₀, -⟩ : V.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => by norm_num [e, share] at most
    have pick : ∀ z, ∃ t : Touch L n, t.label ∈ B ∧ (z ∈ V → ∀ c ∈ i.1, t ∈ c.1.1 → z ∈ c.1.2.1) := fun z =>
      (em (z ∈ V)).elim (fun ⟨t, m, h⟩ => ⟨t, m, fun _ => h⟩) fun out => ⟨t₀, m₀, (out · |>.elim)⟩
    choose t mem near using pick
    let e := (Fintype.equivFinOfCardEq (Nat.succ_pred (Fintype.card_ne_zero (α := Pair b))).symm).symm
    refine ⟨⟨_, fun j => t (pair b (e j))⟩, fun _ => mem _, fun c m => ?_⟩
    rw [Fintype.expect_equiv e _ (fun ω => c.1.1.indicator (1 : Touch L n → ℝ) (t (pair b ω))) fun _ => rfl]
    refine le_trans ?_ (add_le_add (few c m) ((sub_le_comm.1 most).trans (min_le_right ..)))
    rw [← Fintype.expect_const (ι := Pair b) (1 : ℝ), share, share, ← expect_sub_distrib, ← expect_add_distrib]
    refine expect_le_expect fun ω _ => ?_
    have := (near (pair b ω) · c m); have fair := PairMeetsCondition.mono (ω := ω) (le _ (mem_image_of_mem _ m))
    simp only [Set.indicator_apply, Pi.one_apply]; split_ifs with x y _ z <;> first | exact (y ⟨fair z.1, this z.2 x⟩).elim | norm_num
  choose s mem small using key
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset K × ℕ))
  have t := tendsto_id.mono_left le
  refine ⟨⟨𝒰.map s⟩, eventually_map.2 (.of_forall mem), fun d U V δ near big => by_contra fun no => big.not_ge ?_⟩
  let f (s : (k : ℕ) × (Fin (k + 1) → Touch L n)) : ℝ := 𝔼 j, U.indicator 1 (s.2 j)
  have bound (i) : f (s i) ∈ Set.Icc 0 1 := expect_mem fun j => by rw [Set.indicator_apply]; split_ifs <;> simp
  obtain ⟨x, -, lim : Tendsto f (𝒰.map s).toFilter _⟩ := isCompact_Icc.ultrafilter_le_nhds ((𝒰.map s).map f) (le_principal_iff.2 (univ_mem' bound : _ ∈ 𝒰.toFilter))
  refine lim.limUnder_eq.trans_le ((le_of_tendsto_of_tendsto (b := 𝒰.toFilter) lim ((tendsto_one_div_add_atTop_nhds_zero_nat.comp t.snd).const_add δ) ?_).trans_eq (add_zero δ))
  exact (t.fst.eventually_ge_atTop {⟨(U, V, δ), near, d, by simpa using no⟩}).mono fun i l => small i _ (singleton_subset_iff.1 l)

end FormsAsCovers.Blur.Thick.Slides
