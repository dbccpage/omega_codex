import Gln.GaussianModel.RankTwo.Descent.Sides.CellMultiplicities
import Gln.GaussianModel.RankTwo.Descent.Frames.HullBase
import Gln.GaussianModel.RankTwo.Descent.Classes.Specialisation
import Gln.GaussianModel.RankTwo.Descent.Classes.Values

namespace RankTwoForms.Descent.Sides
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points ValuedField Filter Topology MeasureTheory
open scoped symmDiff
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} (f : SitedFieldEmbedding S.const.lin K) {τ η ε : ℝ}

theorem eventually_mul_le (c : ℝ) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, c * δ ≤ ε :=
  nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_le_const e)

theorem eventually_rough {good} (p : 0 < τ) (q : 0 < η) (g : good ∈ S.variety.pads τ) :
    ∀ᶠ e in 𝓝[>] 0, ∀ s ∈ roughPads S f τ η, ∃ t, ∀ T₀ (O : Base S T₀ t τ e), (sys O.N O.A, O.κ) ∈ s ∩ good := by
  obtain ⟨t₀, ε, e0, pad⟩ := S.variety.eventually_pads.1 g
  have grid := (Finset.range (⌊η⁻¹ / (η / 3)⌋₊ + 1)).eventually_all.2 fun j _ => S.eventually_base f (ε := η / 3) (Λ := j * (η / 3)) p (by positivity) (by positivity) η⁻¹
  filter_upwards [grid, Ioc_mem_nhdsGT e0, t₀.eventually_all.2 fun x _ => eventually_mul_le (1 + x.2) e0] with e grid ⟨pos, le⟩ small s m
  let l : Filter (Sys Ω × ℝ) := atTop.bind fun t => 𝓟 {q | ∃ (T₀ : _) (O : Base S T₀ t τ e), (sys O.N O.A, O.κ) = q}
  have rough : l ≤ roughPads S f τ η := by
    refine le_iInf fun X => le_iInf₂ fun o d => le_principal_iff.2 (mem_bind'.2 ?_)
    filter_upwards [(Finset.range _).eventually_all.2 fun j m => grid j m X o fun i => d i _ (by positivity)] with t h
    rintro _ ⟨T₀, O, rfl⟩ Λ ⟨l0, l1⟩
    obtain ⟨lo, hi⟩ := floor_mul_mem (δ := η / 3) (by positivity) l0
    have near {W : Sys (Fun K)} {κ : ℝ} (w : W.Over (S.surf.map f).V.const (S.surf.map f).V.field) (k : 0 < κ) :
        |W.hull (S.surf.map f).V.const (Λ * κ) / κ - W.hull (S.surf.map f).V.const (⌊Λ / (η / 3)⌋₊ * (η / 3) * κ) / κ| ≤ η / 3 := by
      have le := mul_le_mul_of_nonneg_right hi k.le
      rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.2 (Sys.hull_mono (by positivity) le)) k.le), div_le_iff₀ k]
      linear_combination w.hull_le_add (by positivity) le + κ * lo
    have := (S.surf.map f).V.pads_neBot p
    have lim := le_of_tendsto (((S.surf.map f).V.tendsto_pads τ o l0).sub ((S.surf.map f).V.tendsto_pads (Λ := ⌊Λ / (η / 3)⌋₊ * (η / 3)) τ o (by positivity))).abs
      (((S.surf.map f).V.pads_over τ).mono fun _ x => near (x.1.mul o) x.2)
    obtain ⟨B, b, e⟩ := O.box
    have own := near ((over_iff_fnField.2 (over_sysOver S f (X := sys O.N O.A) (e ▸ Sys.Over.prod fun i _ => b.over i))).mul o) O.pos
    have := h ⌊Λ / (η / 3)⌋₊ (Finset.mem_range_succ_iff.2 (by gcongr)) T₀ O
    simp only [toMap_eq_sysOver, abs_le] at lim own this ⊢
    constructor <;> linarith
  obtain ⟨t, h, sub⟩ := (Eventually.and (mem_bind'.1 (rough m)) (t₀.eventually_all.2 fun x _ => eventually_ge_atTop {x.1})).exists
  refine ⟨t, fun T₀ O => ⟨h ⟨T₀, O, rfl⟩, pad _ _ ⟨O.box.imp fun _ b => ⟨b.1.mono le le, b.2⟩, O.pos, fun x m o l => ?_⟩⟩⟩
  exact (O.hull _ (Finset.singleton_subset_iff.1 (sub x m)) o _ l).trans (by linarith [small x m])

variable {f} (Q : Quadrics S f) {U : Set Lattices.Lat} {s : ℝ × ℝ}

theorem sided_of_model (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U) (e : 0 < ε) : ∃ δ > 0, ∀ (Y : Presented K S) (M : Y.Fibre f) d X X', 0 ≤ d →
    2 * d ≤ s.1 * (2 - volume.real U) + s.2 * (1 + volume.real U) + δ → M.IsModel d X → M.HasType Q s U δ → Moves X X' → (family S f).Converges X' →
    ∀ᶠ a in atTop, ∀ᶠ p in late, ∀ τ : ℚ, 0 < τ → τ ≤ 1 → ∀ good ∈ S.variety.pads τ, ∀ η > 0, ∀ᶠ n in hyperfilter ℕ, Q.Sided s (X' n) U a p τ good η ε := by
  classical
  obtain ⟨s₁, s₂⟩ := s0
  obtain ⟨δ, ⟨d0, d1⟩, l₀, l₁, l₂⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) <| (eventually_mul_le 2 e).and <|
    (eventually_mul_le ((s.1 + 2 * s.2 + s.1 * (2 * s.2)) * 14) e).and (eventually_mul_le ((2 * s.1 + s.2 + 2 * s.1 * s.2) * 14) e)).exists
  refine ⟨δ, d0, fun Y M d X X' pos deg model ⟨V, v, near, h₁, h₂⟩ moves conv => ?_⟩
  obtain ⟨W₁⟩ := nonempty_separator Q u d0
  obtain ⟨W₂⟩ := nonempty_separator Q u.compl d0
  obtain ⟨θ, θ0, shares⟩ := model.shares
  have degree : ∀ᶠ n in hyperfilter ℕ, ∑ i, (S.surf.map f).degrees (X' n) i ≤ 2 * d + δ := by
    have t := tendsto_finsetSum .univ fun i _ => conv.tendsto i
    simp only [← Varieties.degree_cls conv.rational, ← moves.cls_eq model.rational.over conv.rational, Varieties.degree_cls model.rational] at t
    filter_upwards [t.eventually_le_const (model.deg.trans_lt (lt_add_of_pos_right _ d0)), conv.term] with n h r
    exact (Finset.sum_congr rfl fun i _ => (Varieties.degree_cls r i).trans (div_one _).symm).trans_le h
  filter_upwards [exists_reaches h₁ v u near W₁, exists_reaches h₂ v.compl u.compl (by rwa [compl_symmDiff_compl]) W₂, eventually_box S W₁.s (θ0 δ d0),
    eventually_box S W₂.s (θ0 δ d0), eventually_ge_atTop 1, eventually_ge_atTop ((d + 2) ^ 2 / δ)] with a r₁ r₂ b₁ b₂ a1 big
  rw [div_le_iff₀' d0] at big
  filter_upwards [r₁, r₂, b₁, b₂] with p ⟨G₁, P₁, o₁, r₁⟩ ⟨G₂, P₂, o₂, r₂⟩ b₁ b₂ τ t0 t1 good g η η0
  have t0' : (0 : ℝ) < τ := by positivity
  have t1' : (τ : ℝ) ≤ 1 := mod_cast t1
  have room : (a + τ + d) ^ 2 + δ * a ^ 2 ≤ (1 + 2 * δ) * a ^ 2 := by
    grw [t1']; linear_combination a * big + (d + 1) ^ 2 * a1 + a1
  obtain ⟨e, rough, ⟨e0, e1⟩, -, e2⟩ := ((eventually_rough f t0' η0 g).and (Eventually.and (Ioc_mem_nhdsGT d0) (Ioc_mem_nhdsGT t0'))).exists
  obtain ⟨N, A, B, le, rfl, rfl, close⟩ := moves
  filter_upwards [shares τ t0 t1 e e0 (Finset.image (fun s => (S.prod (blocksOf p a 0 + blocksOf p 0 a + s), (1 + 2 * δ) * a ^ 2, δ)) {W₁.s, W₂.s})
    (by simp only [Finset.forall_mem_image, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; exact ⟨⟨d0, a, a1, room, b₁⟩, d0, a, a1, room, b₂⟩),
    model.rational.over, conv.term, degree, close.eventually_le_const d0] with n h o fixed degree close
  obtain ⟨C, h⟩ := h (M.sites ∪ (P₁.T ∪ P₂.T)) (M.countable.union (P₁.countable.union P₂.countable)) (M.subset.trans Set.subset_union_left)
  replace o := over_iff_fnField.1 o
  obtain ⟨x₀, _, v₀, ox⟩ := Q.generic.exists_values_on (Sys.over_sys.1 (C.sys.symm ▸ o : (sys _ C.𝒜).Over _ _)).2.1 C.on_𝒜
  have vx : Q.Values Q.w C.𝒜 fun z => Y.source ⊓ C.G ⊓ x₀ z := by
    have := Tracks.inf (Q.values_const Q.w (Y.source ⊓ C.G)) v₀
    rwa [(inf_eq_right (b := C.𝒜)).2 (kernel_le_source_iff.1 (by rw [C.sys]; exact model.le n))] at this
  have lat := Presented.Fibre.isLattice_copy (M := M) Set.subset_union_left vx
  obtain ⟨⟨N₀, -, eN⟩, -, x0⟩ := Sys.over_sys.1 o
  rw [div_le_iff₀ x0] at close
  obtain ⟨L, lat', move⟩ := exists_lattice_move Q (N := N₀) (A := A n) (by rw [eN]; exact lat) (Sys.over_sys.1 (over_iff_fnField.1 (Surf.Fixed.isOver fixed))).2.1 (eN ▸ le n)
  rw [eN] at lat'
  refine ⟨fixed, by rw [Q.mass_above u]; linarith, L, lat', frequently_iff.2 fun m => ?_⟩
  obtain ⟨t, rough⟩ := rough _ m
  obtain ⟨O, h⟩ := h t
  refine ⟨_, (rough _ O.toBase).1, (rough _ O.toBase).2, fun i Λ l => (O.tilt i Λ l).trans (by linarith), fun T flat => ?_⟩
  have y0 : 0 < exc O.N O.A := by obtain ⟨B, b, e⟩ := O.box; exact (Sys.over_sys.1 (e ▸ Sys.Over.prod fun i _ => b.over i)).2.2
  have κ := O.pos
  have cell {U α β} (W : Separator Q U δ) (G : Probes Q a p α β δ) (P : Part Q (blocksOf p a 0 + blocksOf p 0 a + W.s) (G.Γ * G.Γ' * W.G))
      (r : M.Reaches P (a ^ 2) ((S.prod (blocksOf p a 0 + blocksOf p 0 a + W.s)).rank * a ^ 2 * ((Q.above U).mass - 3 * δ))) (off : Disjoint M.sites P.T)
      (sub : P.T ⊆ P₁.T ∪ P₂.T) (m : W.s ∈ ({W₁.s, W₂.s} : Finset _)) (l : (α + β + α * β) * 14 * δ ≤ ε) (α0 : 0 < α) (β0 : 0 < β) :
      Q.FullSides ((L * T).map red) ((sys (N n) (B n)).rank * (sys O.N O.A).rank) O.κ U a p α β ε := by
    obtain ⟨J, c⟩ := h _ (Finset.mem_image_of_mem _ m) ⊤ P.A (Class.top _) (On.mono P.on_A (Set.subset_sdiff.2 ⟨sub.trans Set.subset_union_right, off.symm.mono_right M.subset⟩)) P.sys
    have tr := r.transport (Λ' := O.κ * a ^ 2) off (Set.union_subset_union_right _ sub) vx
      (fun z => Class.inf _ (Class.inf _ (On.inl Y.on_source) (On.inr C.on_G)) (ox z)) (fun _ => inf_le_left) c flat.lattice (by positivity)
    obtain ⟨q, hq⟩ : ∃ q, Y.unit * O.ρ / (O.κ * exc O.N O.A * (sys (N n) (A n)).rank) = q := ⟨_, rfl⟩
    have unit := hq ▸ O.unit
    simp only [Samp.map_mul, Sys.rank_sys] at tr hq ⊢
    rw [(div_eq_iff (by positivity)).1 hq] at tr
    have d₁ : exc (B n) (A n) ≤ δ * exc (N n) (A n) := (excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans close)
    have d₂ := (excess_le_dist₂ (N n ⊓ A n) (B n)).trans ((dist_comm ..).trans_le close)
    exact fullSides_of_transport G W (x := exc (N n) (A n)) (q := q) (by simpa using lat.fibreRank) (by simpa using lat'.fibreRank)
      (by simpa using flat.lattice.fibreRank) (by simpa using flat.full a ⟨by linarith, le_rfl⟩ a ⟨by linarith, le_rfl⟩)
      (fun F r Λ k r0 l => (move F U r Λ k r0 l).trans (by gcongr)) (by linear_combination tr) ⟨by linarith [unit.1], by linarith [unit.2]⟩
      (by have := excess_triangle₄ (N n) (N n ⊓ A n) (B n); linarith [excess_of_ge₂ (inf_le_left : N n ⊓ A n ≤ _), excess_eq_rank_sub_rank_inf₂ (N n) (A n)])
      (by nlinarith) (by linarith) d1 x0 (exc_nonneg ..) y0.le κ (by linarith) α0 β0 d0.le
  exact ⟨cell W₁ G₁ P₁ r₁ o₁ Set.subset_union_left (by simp) l₁ s₁ (by positivity), cell W₂ G₂ P₂ r₂ o₂ Set.subset_union_right (by simp) l₂ (by positivity) s₂⟩

end RankTwoForms.Descent.Sides
