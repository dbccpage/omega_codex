import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.LinkedLattices

noncomputable section
namespace RankTwoForms.Heights.Complete.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology Complete.Frame Set

variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {𝓢 : Surface K P} {𝓕 : Frames 𝓢} {T : Set Site} {τ τ' : Kind} {θ ε : ℝ}

theorem Below.valid (b : 𝓕.Below τ τ') (v : τ.Valid) : τ'.Valid := by obtain rfl | ⟨σ, w, -, rfl⟩ := b; exacts [v, w.add v]

variable (𝓕) in
theorem neBot_off (v : τ.Valid) (c : T.Countable) : (𝓕.complete τ ⊓ 𝓟 {y | Off T y}).NeBot :=
  frequently_iff_neBot.1 fun h => (𝓕.exists_complete_off v h c).elim fun _ h => h.2 h.1

variable [Counted 𝓢]

theorem Below.dim_le (b : 𝓕.Below τ τ') (v : τ.Valid) (p : 0 < θ) : 𝓕.dim τ θ ≤ 𝓕.dim τ' θ := by
  obtain rfl | ⟨σ, w, g, rfl⟩ := b; exacts [le_rfl, 𝓕.dim_le_add v w g p]

theorem Below.vol_le (b : 𝓕.Below τ τ') (v : τ.Valid) : 𝓕.vol τ ≤ 𝓕.vol τ' := le_ciInf fun θ => (𝓕.vol_le v θ.2).trans (b.dim_le v θ.2)

section
variable (𝓕) {V : Space K P} {Λ : ℝ} (v : τ.Valid) (p : 0 < θ) (a : V.Valid) (pad : 𝓕.Pad V.toSample₂)
include v p a pad

theorem tendsto_padHull (pos : 0 < Λ) : Tendsto (padHull 𝓢 V (τ.k + θ) Λ) (𝓕.complete τ ⊓ 𝓟 {y | Off V.sites y}) (𝓝 (𝓕.hull τ θ V Λ)) := by
  have := 𝓕.neBot_off v a.countable; have := 𝓢.g.nonempty
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e0 => ?_⟩))
  obtain ⟨e, q, he⟩ := exists_pos_mul_lt e0 (4 * girth V + 6)
  obtain ⟨δ, ⟨𝒴, late, h⟩, -, hδ⟩ := ((𝓕.linked_same (𝒱 := {1, V}) v p.le a.countable (by simp [a, pad, 𝓕.pad_one, Space.Valid.one]) (.inl rfl)
    (finite_singleton Λ) (by simpa) q (toFinite _) le_rfl).and (eventually_small (7 * Λ) q)).exists
  refine ⟨_, image_mem_map (inter_mem_inf ((𝓕.eventually_holds τ one_pos).and late) (mem_principal_self _)), ?_⟩
  rintro _ ⟨y, ⟨⟨⟨x, -⟩, m⟩, o⟩, rfl⟩ _ ⟨y', ⟨⟨⟨x', -⟩, m'⟩, o'⟩, rfl⟩
  obtain ⟨z, k, mem⟩ := 𝓕.exists_complete_off v late ((a.countable.union x.countable).union (a.countable.union x'.countable))
  have near {y} (l : Linked 𝓢 V.sites {1, V} {Λ} (τ.k + θ) (τ.k + θ) (0 + 2 * e) δ y z) :
      dist (padHull 𝓢 V (τ.k + θ) Λ y) (padHull 𝓢 V (τ.k + θ) Λ z) < ε / 2 := by
    obtain ⟨Z, Y, l, d, ⟨f⟩, ⟨g⟩⟩ := l
    have := f.sharp V (.inr rfl) Λ rfl; have := g.sharp V (.inr rfl) Λ rfl; have := f.padHull_le (.inr rfl) a d pos.le; have := g.padHull_le (.inr rfl) a d pos.le
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  exact (dist_triangle_right ..).trans_lt ((add_lt_add (near (h y m z mem o (k.mono subset_union_left))) (near (h y' m' z mem o' (k.mono subset_union_right)))).trans_eq (add_halves ε))

theorem eventually_padHull (pos : 0 < Λ) (e : 0 < ε) : ∀ᶠ y in 𝓕.complete τ, Off V.sites y → |padHull 𝓢 V (τ.k + θ) Λ y - 𝓕.hull τ θ V Λ| < ε :=
  eventually_inf_principal.1 (Metric.tendsto_nhds.1 (𝓕.tendsto_padHull v p a pad pos) ε e)

omit p pad [Counted 𝓢] v in
theorem eventually_pad : ∀ᶠ y in 𝓕.complete τ ⊓ 𝓟 {y | Off V.sites y}, (V • y.1).Valid ∧ V.lat * y.2 ≲ (V • y.1).lat :=
  eventually_inf_principal.2 <| (𝓕.eventually_holds τ one_pos).mono fun _ ⟨x, y⟩ o => ⟨x.smul a o.1, .of_le (Space.mul_le_lat a x.1 o.1 le_rfl y.le a.lies o.2)⟩

theorem hull_mem (pos : 0 < Λ) : 𝓕.hull τ θ V Λ ∈ Icc 0 (girth V * (θ * 𝓕.dim τ θ)) := by
  have := 𝓕.neBot_off v a.countable; have := 𝓢.g.nonempty; have t := 𝓕.tendsto_padHull v p a pad pos
  refine ⟨ge_of_tendsto t ((𝓕.eventually_pad a).mono fun _ h => h.1.hull_nonneg 𝓢 _ _ _ h.2), le_of_tendsto_of_tendsto t
    (tendsto_inf_left ((𝓕.tendsto_hull v p.le (lt_max_of_lt_left pos) (le_max_right ..)).const_mul _)) (eventually_inf_principal.2 ?_)⟩
  filter_upwards [𝓕.eventually_holds τ one_pos] with y ⟨x, h⟩ o
  exact (x.padHull_le 𝓢 a o h.le _ Λ).trans (mul_le_mul_of_nonneg_left (x.hull_le_of_le 𝓢 _ (le_max_left ..) le_rfl (.of_le h.le)) (zero_le_one.trans (one_le_girth a)))

theorem monotoneOn_hull : MonotoneOn (𝓕.hull τ θ V) (Ioi 0) := fun _ b _ c l =>
  have := 𝓕.neBot_off v a.countable
  le_of_tendsto_of_tendsto (𝓕.tendsto_padHull v p a pad b) (𝓕.tendsto_padHull v p a pad c) ((𝓕.eventually_pad a).mono fun _ h => h.1.hull_le_of_le 𝓢 _ l le_rfl h.2 (le_of_lt b))

theorem concaveOn_hull : ConcaveOn ℝ (Ioi 0) (𝓕.hull τ θ V) := ⟨convex_Ioi 0, fun x b y c s t s0 t0 e => by
  have := 𝓕.neBot_off v a.countable
  refine le_of_tendsto_of_tendsto (((𝓕.tendsto_padHull v p a pad b).const_mul s).add ((𝓕.tendsto_padHull v p a pad c).const_mul t))
    (𝓕.tendsto_padHull v p a pad (convex_Ioi 0 b c s0 t0 e)) ((𝓕.eventually_pad a).mono fun z ⟨n, w⟩ => ?_)
  have := (𝓢.g.concaveOn_lenHull _ ((V • z.1).vanish fun _ => τ.k + θ) (.vanish (.const _) w)).2 (mul_pos b n.κ_pos).le (mul_pos c n.κ_pos).le s0 t0 e
  simpa only [padHull, Frame.hull, smul_eq_mul, add_mul, mul_assoc, add_div, mul_div_assoc] using div_le_div_of_nonneg_right this n.unit_pos.le⟩

variable {𝓕} in
theorem Below.hull_mem (b : 𝓕.Below τ τ') (pos : 0 < Λ) :
    𝓕.hull τ' θ V Λ ∈ Icc (𝓕.hull τ θ V Λ) (𝓕.hull τ θ V Λ + girth V * (θ * (𝓕.dim τ' θ - 𝓕.dim τ θ))) := by
  have le := mul_le_mul_of_nonneg_left (b.dim_le v p) p.le
  obtain rfl | ⟨σ, w, gen, rfl⟩ := b; · simp
  suffices h : ∀ ε > (0 : ℝ), _ ∧ _ from ⟨le_of_forall_pos_le_add fun ε e => (h ε e).1, le_of_forall_pos_le_add fun ε e => (h ε e).2⟩
  intro ε e0
  obtain ⟨e, ⟨q, e₁⟩, -, e₂⟩ := ((eventually_small (2 * girth V + 3) e0).and (eventually_small 4 e0)).exists
  obtain ⟨s, m, fills⟩ := 𝓕.exists_fills v p.le q
  obtain ⟨δ, fills, δ0, hδ⟩ := (fills.and (eventually_small (7 * Λ) q)).exists
  obtain ⟨y, o, ⟨fills, near, x, i⟩, mul⟩ := 𝓕.exists_complete_off v ((fills.and ((𝓕.eventually_padHull v p a pad pos q).and (𝓕.eventually_holds _ one_pos))).and
    (𝓕.exists_multiple v p.le w gen a.countable δ0 ((𝓕.hull_le_dim (w.add v) p.le (Λ := max ((θ * 𝓕.dim (σ + τ) θ + e) / δ) 1) (by positivity) q).and
      ((𝓕.eventually_padHull (w.add v) p a pad pos q).and (𝓕.eventually_holds _ one_pos))))) a.countable
  obtain ⟨z, F, U, ⟨top, near', n, j⟩, o', mul, c⟩ := mul o
  have up := ((c V a le_rfl).padHull_le a x n o o' i.le j.le mul pos.le).trans (add_le_add le_rfl (by linarith : Λ * δ ≤ 2 * e))
  obtain ⟨f⟩ := fills (𝒱 := {1, V}) (L := ∅) (F := F) o.2 j.le j.within o'.2 mul (.inl rfl) (fun W k => by
    refine (c W ?_ ?_).mono (by simp [m.1.le, m.2.le]) (Ioo_subset_Icc_self m) le_rfl <;> rcases k with rfl | rfl <;> simp [a, Space.Valid.one]) (by simp) le top
  have := f.padHull_le (.inr rfl) a o'.1 pos.le; have ⟨_, _⟩ := abs_lt.1 (near o); have ⟨_, _⟩ := abs_lt.1 (near' o')
  constructor <;> linarith

end

def hullSecondDifference (𝓕 : Frames 𝓢) (τ : Kind) (θ : ℝ) (V : Space K P) (Λ d : ℝ) : ℝ := 2 * 𝓕.hull τ θ V Λ - 𝓕.hull τ θ V (Λ - d) - 𝓕.hull τ θ V (Λ + d)

theorem eventually_share_rel (𝓕 : Frames 𝓢) (v : τ.Valid) (p : 0 ≤ θ) {Λ : ℝ} (pos : 0 < Λ) (h : 𝓕.vol (τ.raise θ) < Λ) (e : 0 < ε) :
    ∀ᶠ y in 𝓕.complete τ, y.1.share 𝓢.g (fun _ => τ.k + θ) (y.1.rel 𝓢 (τ.k + θ) Λ y.2) ≤ ε := by
  obtain ⟨c, lo, hi⟩ := exists_between (max_lt pos h); obtain ⟨c0, lo⟩ := max_lt_iff.1 lo
  filter_upwards [((𝓕.tendsto_hull v p pos h.le).sub (𝓕.tendsto_hull v p c0 lo.le)).eventually (ge_mem_nhds ((sub_self _).trans_lt (mul_pos (sub_pos.2 hi) e))),
    𝓕.eventually_holds τ one_pos] with y small ⟨x, i⟩
  exact le_of_mul_le_mul_left ((x.mul_share_rel_le 𝓢 _ Λ c _ (.of_le i.le)).trans small) (sub_pos.2 hi)

theorem Below.alike [Finite α] {V : α → Space K P} {Λ : Option α → ℝ} {d : α → ℝ} (b : 𝓕.Below τ τ') (v : τ.Valid) (p : 0 < θ) (pads : 𝓕.Pads T V) (Λ0 : 0 < Λ none)
    (above : ∀ σ ∈ ({τ, τ'} : Set _), 𝓕.vol (σ.raise θ) < Λ none) (hd : ∀ i : α, d i ∈ Ioo 0 (Λ i)) (jump : θ * (𝓕.dim τ' θ - 𝓕.dim τ θ) < ε)
    (gap : ∀ i : α, Λ i * (𝓕.hullSecondDifference τ' θ (V i) (Λ i) (d i) + 11 * girth (V i) * (θ * (𝓕.dim τ' θ - 𝓕.dim τ θ))) < d i * ε) :
    ∃ 𝒴 ∈ 𝓕.complete τ, ∃ 𝒴' ∈ 𝓕.complete τ', ∀ y ∈ 𝒴, ∀ y' ∈ 𝒴', Off T y → Off T y' →
      FinModule.Alike T (24 * ε) (y.1.module 𝓢 V (τ.k + θ) Λ y.2) (y'.1.module 𝓢 V (τ'.k + θ) Λ y'.2) := by
  have v' := b.valid v; have E0 := mul_nonneg p.le (sub_nonneg.2 (b.dim_le v p)); have := 𝓢.g.nonempty; have cT := pads.countable
  obtain ⟨E, hE⟩ : ∃ E, θ * (𝓕.dim τ' θ - 𝓕.dim τ θ) = E := ⟨_, rfl⟩
  rw [hE] at E0 jump gap
  let 𝒱 := insert 1 (range V); let L := insert (Λ none) (⋃ i : α, {Λ i, Λ i - d i, Λ i + d i})
  have f : 𝒱.Finite := toFinite _; have fL : L.Finite := toFinite _
  have all : ∀ W ∈ 𝒱, W.Valid ∧ W.sites ⊆ T ∧ 𝓕.Pad W.toSample₂ := by simp [𝒱, 𝓕.pad_one, Space.Valid.one, pads.valid, pads.sites, pads.pad]
  have mem (i : α) : Λ i ∈ L ∧ Λ i - d i ∈ L ∧ Λ i + d i ∈ L := by refine ⟨?_, ?_, ?_⟩ <;> exact .inr (mem_iUnion.2 ⟨i, by simp⟩)
  have mid : ∀ i, Λ i ∈ L := by rintro (_ | i); exacts [.inl rfl, (mem i).1]
  have prices : ∀ c ∈ L, 0 < c := by
    simp only [L, forall_mem_insert, mem_iUnion, Λ0, true_and]; rintro _ ⟨i, rfl | rfl | rfl⟩ <;> linarith [(hd i).1, (hd i).2]
  obtain ⟨e, ⟨q, e₁⟩, e₂⟩ := ((eventually_small 3 (sub_pos.2 jump)).and (Filter.eventually_all.2 fun i : α => eventually_small (Λ i * (27 * girth (V i))) (sub_pos.2 (gap i)))).exists
  have key : ∀ᶠ δ in 𝓝[>] 0, ∀ σ ∈ ({τ, τ'} : Set _), ∃ 𝒴 ∈ 𝓕.complete σ, ∀ᶠ y' in 𝓕.complete τ', ∀ y ∈ 𝒴, Off T y' →
      Linked 𝓢 T 𝒱 L (σ.k + θ) (τ'.k + θ) (E + 2 * e) δ y y' → FinModule.Alike T (4 * ε + 4 * ε) (y.1.module 𝓢 V (σ.k + θ) Λ y.2) (y'.1.module 𝓢 V (τ'.k + θ) Λ y'.2) := by
    filter_upwards [Filter.eventually_all.2 fun i => eventually_small (42 * Λ i) q] with δ small σ m
    refine ⟨_, 𝓕.eventually_share_rel (by rcases m with rfl | rfl <;> assumption) p.le Λ0 (above σ m) (small none).1, ?_⟩
    filter_upwards [𝓕.eventually_share_rel v' p.le Λ0 (above _ (.inr rfl)) (small none).1,
      Filter.eventually_all.2 fun i => fL.eventually_all.2 fun c m => 𝓕.eventually_padHull v' p (pads.valid i) (pads.pad i) (prices c m) q] with y' s' near y s o ⟨Z, Y, l, dT, ⟨f⟩, ⟨g⟩⟩
    refine f.alike (d := d) g cT (fun i => ⟨pads.valid i, pads.sites i⟩) (fun i => .inr ⟨i, rfl⟩) (.inl rfl) dT (fun i => Ioo_subset_Ioc_self (hd i)) mid
      (fun i => (prices _ (mid i)).le) s s' (E0.trans_lt jump) (by linarith [(small none).2]) fun i => ?_
    have ⟨m₀, m₁, m₂⟩ := mem i; have k : V i ∈ 𝒱 := .inr ⟨i, rfl⟩; have pos := (prices _ m₀).le; have e0 : 0 ≤ E + 2 * e := by positivity
    have near (c m) := abs_lt.1 (near i c m (o.mono (pads.sites i)))
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ 𝓕.hullSecondDifference τ' θ (V i) (Λ i) (d i) + 11 * girth (V i) * E + 27 * girth (V i) * e - (E + 2 * e)) pos).trans
      (by linarith [(e₂ i).2, mul_le_mul_of_nonneg_right (hd i).2.le e0])
    unfold hullSecondDifference
    linarith [(near _ m₀).2, (near _ m₁).1, (near _ m₂).1, g.sharp _ k _ m₁, g.sharp _ k _ m₂, g.padHull_le k (pads.valid i) (dT.mono_left (pads.sites i)) pos, (small i).2,
      mul_le_mul_of_nonneg_right (one_le_girth (pads.valid i)) E0, mul_le_mul_of_nonneg_right (one_le_girth (pads.valid i)) q.le]
  obtain ⟨𝒵, late, same⟩ : ∃ 𝒵 ∈ 𝓕.complete τ', ∀ y ∈ 𝒵, ∀ y' ∈ 𝒵, Off T y → Off T y' →
      FinModule.Alike T (16 * ε) (y.1.module 𝓢 V (τ'.k + θ) Λ y.2) (y'.1.module 𝓢 V (τ'.k + θ) Λ y'.2) := by
    obtain ⟨δ, key, 𝒵, late, link⟩ := (key.and (𝓕.linked_same v' p.le cT all (.inl rfl) fL prices q f E0)).exists
    obtain ⟨𝒴, highIterateCombination_smul, key⟩ := key τ' (.inr rfl)
    refine ⟨_, (𝓕.eventually_holds τ' one_pos).and (inter_mem late highIterateCombination_smul), fun y ⟨⟨x, _⟩, m⟩ y' ⟨⟨x', _⟩, m'⟩ o o' => ?_⟩
    obtain ⟨z, k, key, mem⟩ := 𝓕.exists_complete_off v' (key.and late) ((cT.union x.countable).union (cT.union x'.countable))
    have k₁ := k.mono subset_union_left; have k₀ := k₁.mono subset_union_left
    exact ((key y m.2 k₀ (link y m.1 z mem o k₁)).trans (key y' m'.2 k₀ (link y' m'.1 z mem o' (k.mono subset_union_right))).symm cT).mono (by linarith)
  obtain rfl | ⟨σ, w, gen, rfl⟩ := b
  · exact ⟨𝒵, late, 𝒵, late, fun y m y' m' o o' => (same y m y' m' o o').mono (by linarith)⟩
  obtain ⟨δ, key, link⟩ := (key.and (𝓕.linked_add v p.le cT all (.inl rfl) fL prices q w gen E0 (by linarith))).exists
  obtain ⟨𝒴, highIterateCombination_smul, key⟩ := key τ (.inl rfl)
  refine ⟨_, (link _ (key.and late)).and highIterateCombination_smul, 𝒵, late, fun y ⟨link, m⟩ y' m' o o' => ?_⟩
  obtain ⟨z, ⟨key, mem⟩, k, link⟩ := link o
  exact ((key y m k link).trans (same z mem y' m' k o') cT).mono (by linarith)

end RankTwoForms.Heights.Complete.Frames
