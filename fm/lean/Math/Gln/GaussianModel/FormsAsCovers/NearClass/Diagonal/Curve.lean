import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Jets
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.AlmostScalarMatrix
import Gln.GaussianModel.FormsAsCovers.Period.Places.Transfer
import Gln.GaussianModel.Foundations.CurveSquare.Main

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations Rules Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
open Grand (HasSize hasSize_perm)
variable {L : Lin} [World L] {E : L.Div} {R : L.Sub (Unit ⊕ Unit)} {d δ v w : ℝ} {I : Type}

structure Vanishing (E : L.Div) (δ d : ℝ) (R : L.Sub (Unit ⊕ Unit)) : Prop where
  error : δ ∈ Set.Ioc 0 1
  degree : d ∈ Set.Icc 0 1
  rank : rk R = 1
  size : HasSize R (d + δ) (δ ^ 2)
  zeros : lenAt (d • E) .snd R ≤ δ

protected theorem Vanishing.perm (h : Vanishing E δ d R) (g) : Vanishing E δ d (perm g R) := ⟨h.1, h.2, by simpa using h.3, by simpa [hasSize_perm] using h.4, by simpa using h.5⟩

def Jets.Light (J : Jets L I) : Prop := ∀ t : ℚ, 0 < t → t ≤ 1 → ∀ᶠ i in atTop, HasSize (J.K i 0 ⊓ J.V t) (2 * t * J.μ i) (2 * t * J.μ i)

variable [Sheaves L] [Places L] [RegularDivisors L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c]
  [GraphBoxes c] {α : Z → ℝ}

theorem exists_best {ι : Type} [Finite ι] [Nonempty ι] {R B : L.Sub ι} {S : Set Site} {Λ : ℝ} (a : c.Alg R) (s : S.Countable) (o : On Sᶜ R) (b : Bdl B) (p : 0 ≤ Λ) :
    ∃ X, c.Alg X ∧ Bdl X ∧ On Sᶜ X ∧ ht X + Λ * dist X R ≤ ht B + Λ * dist B R := by
  obtain ⟨T, t, oR⟩ := exists_on R; obtain ⟨U, u, oB⟩ := exists_on B
  obtain ⟨Φ, h, const, off⟩ := c.C.ample.exists_packing ι (s.union (t.union u))
  have iR : Indep R Φ := ⟨T, oR, On.mono off (by grind)⟩; have iB : Indep B Φ := ⟨U, oB, On.mono off (by grind)⟩
  replace off : On Sᶜ Φ := On.mono off (by grind)
  have n := c.C.neutral const; have alg := c.alg_of_const const
  have best := (le_hp (Bdl.pack n.1 b) (2 * Λ) (pack Φ R) Λ).trans_eq (hp_eq ..)
  have aX := c.alg_smoothing (Class.pack _ alg a) (2 * Λ) Λ; have bX := subbundle_smoothing (2 * Λ) (pack Φ R) Λ
  have oX := on_smoothing (Class.pack _ off o) (2 * Λ) Λ
  generalize smoothing _ (pack Φ R) _ = X at *
  have mem {P : Class L} (a : P Φ) (b : P X) : P (pack (packAlong ι Φ) ((unpack Φ X).left ι)) := P.pack (P.packAlong a) (P.left (P.unpack a b))
  refine ⟨_, mem alg aX, mem n.1 bX, mem off oX, ?_⟩
  have base : ((packBase Φ).pow ι).left ι = (packBase Φ).pow (ι × ι) := by ext; simpa using forall_comm
  have near : dist (pack (packAlong ι Φ) ((unpack Φ X).left ι)) R ≤ Nat.card ι * dist X (pack Φ R) := by
    conv_lhs => rw [← h.pack_left iR, ← (h.along ι).pack_inf_base (R.left ι), ← base, ← left_inf, ← h.packs.unpack_pack]
    grw [pack, pack, dist_map_le, dist_inf_inf, dist_comap_le, dist_left, h.packs.dist_unpack]; simp
  rw [(h.along ι).ht_pack_of_le (Class.packAlong _ n) (Bdl.left (Bdl.unpack n.1 bX)) (base ▸ left_mono (h.packs.unpack_le _)), ht_left (Bdl.unpack n.1 bX), h.packs.ht_unpack n bX]
  have z : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  have : ht X + Λ * dist X (pack Φ R) ≤ ht (pack Φ B) + Λ * dist (pack Φ B) (pack Φ R) := by
    rw [abs_of_nonneg (by positivity)] at best; simp only [dist_eq_two_mul_excess]; linarith
  rw [h.ht_pack n b iB, h.dist_pack iB iR, ← mul_div_assoc, ← add_div, le_div_iff₀ z] at this
  grw [near]; linarith

theorem Vanishing.exists_bundle (h : Vanishing E δ d R) (a : c.Alg R) {S : Set Site} (s : S.Countable) (o : On Sᶜ R) :
    ∃ B, c.Reg B ∧ Bdl B ∧ On Sᶜ B ∧ ht B ≤ d + 2 * δ ∧ dist B R ≤ 3 * δ := by
  obtain ⟨B, b, l, k⟩ := h.size
  obtain ⟨p, one⟩ := h.error
  obtain ⟨X, a, b, o, best⟩ := exists_best a s o b (inv_pos.2 p).le
  grw [l, k] at best; field_simp at best
  refine ⟨X, c.reg_of_alg a, b, o, ?_, ?_⟩ <;> nlinarith [dist_nonneg (x := X) (y := R), h.degree.2, Degrees.ht_nonneg b]

variable (c E) in
structure IsPole : Prop where
  nonneg : 0 ≤ E
  degree : ddeg E = 1
  regular ⦃t : ℝ⦄ : 0 ≤ t → c.Regular (t • order E)

namespace IsPole
variable (P : IsPole E c) {F G : Rules.Factor c.square}

def div (v : ℝ) : c.square.Div := ⟨_, P.regular (le_max_right (1 - v) 0)⟩

include P in
theorem integral (t : ℝ) : ∫ x, (t • order E) x = t := by simp [integral_const_mul, integral_order P.nonneg, P.degree]

theorem sub_degree (v) : 1 - c.square.degree (P.div v) = min v 1 := by rw [show c.square.degree (P.div v) = _ from P.integral _]; grind

variable (F) in
def Serves : Prop := ∀ ⦃δ d R⦄, Vanishing E δ d R → c.Alg R → On F.sitesᶜ R → ∃ N, c.C N ∧ (∀ᶠ α in c.square.thin, exc N ((F.K α).pow _ ⊔ R) ≤ 5 * δ * mass α) ∧
  ∀ v ≤ 1, v - d - 5 * δ ≤ rk (N ⊓ (F.van (P.div v)).pow _) ∧ exc (N ⊓ (F.van (P.div v)).pow _) ((F.van (P.div (v - d))).comap .snd) ≤ 5 * δ

theorem exists_factor : ∃ F : Rules.Factor c.square, F.width = 1 ∧ Monotone (F.van <| P.div ·) ∧ P.Serves F := by
  let Φ : L.Sub (Fin 1 ⊕ Unit) := (⊤ : L.Sub Unit).map (.pull fun _ => ())
  have mem {x} : x ∈ Φ ↔ ∃ a, (fun _ => a) = x := by simp [Φ, Laurent.exists_unit_fun]
  have pack (X) : pack Φ X = X.comap (.pull fun _ => ()) := by ext x; simp [GaussianFoundations.pack, mem, and_assoc, Laurent.unit_fun_eq]
  let f : Rules.Frame c := ⟨1, Φ, ∅, ⟨⟨⊤, by ext x; simpa [mem] using ⟨x 0, funext fun i => congrArg x (Subsingleton.elim ..)⟩⟩, by simpa [GaussianFoundations.pack] using pack ⊤,
    bot_unique fun x m => by obtain ⟨a, rfl⟩ := mem.1 (mem_inf.1 m).1; simpa [funext_iff] using (mem_inf.1 m).2,
    bot_unique fun x m => by obtain ⟨a, rfl⟩ := mem.1 (mem_inf.1 m).1; simpa [funext_iff] using (mem_inf.1 m).2⟩,
    Class.map _ (Class.top _), by simp, Class.map _ (Class.top _), by simp⟩
  refine ⟨f.factor, Nat.cast_one, fun v w l => ?_, fun δ d R h a o => ?_⟩
  · refine (pack _).trans_le ((Lin.Sub.comap_mono _ (inf_eq_left.1 ((c.σ.vanLaws.sup (P.div v).2 (P.div w).2 1).symm.trans (c.σ.vanLaws.congr ?_ 1)))).trans (pack _).ge)
    exact (P.regular zero_le_one).nonneg.mono fun x z => sup_eq_left.2 (mul_le_mul_of_nonneg_right (by gcongr) (by simpa using z))
  replace o : On c.σ.sitesᶜ R := On.mono o f.sub_σ
  obtain ⟨B, r, b, oB, height, near⟩ := h.exists_bundle a c.σ.countable o
  have dom := c.σ.dom_sheaf r oB
  have δ0 := h.error.1
  let e := Equiv.uniqueProd (Unit ⊕ Unit) (Fin 1)
  have left (X : L.Sub (Fin 1)) : (GaussianFoundations.pack Φ X).pow _ = (X.left _).reindex e := by ext; simp [pack, e]
  have right (X : L.Sub (Unit ⊕ Unit)) : X = (X.right _).reindex e := by ext; simp [e]
  have inf (X Y : L.Sub _) : (X ⊓ Y).reindex e = X.reindex e ⊓ Y.reindex e := by ext; simp only [mem_reindex, mem_inf]
  have cut (X Y W : L.Sub _) : exc (X.reindex e) (Y.reindex e ⊔ W.reindex e) ≤ exc X (Y ⊔ W) := by
    rw [excess_eq_rank_sub_rank_inf₂ X, ← rk_reindex e X, ← rk_reindex e (X ⊓ _), inf, ← excess_eq_rank_sub_rank_inf₂]
    refine excess_mono₃ le_rfl fun x m => ?_
    obtain ⟨y, a, w, b, k⟩ := Lin.Sub.mem_sup.1 (mem_reindex.1 m)
    exact Lin.Sub.mem_sup.2 ⟨y ∘ e.symm, by simpa, w ∘ e.symm, by simpa, funext fun i => by simpa using congrFun k (e.symm i)⟩
  have layer {J J' X} (r : c.Regular J) (r' : c.Regular J') (x : c.C X) (o : On c.σ.sitesᶜ X) :
      exc ((c.σ.Γ 1 (sheaf B)).reindex e ⊓ (f.van J).pow _) ((f.van (J + J')).pow _ ⊔ X) ≤ excMod J' B X := by
    have := c.σ.vanLaws.layer dom x o r (c.C.regularLaws.add r r') (r'.nonneg.mono fun _ => le_add_of_nonneg_right) 1
    rw [add_sub_cancel_left, ← excMod_eq r'.integrable r'.nonneg b (c.C.bundle_of_constant x)] at this
    refine le_trans ?_ this
    conv_lhs => rw [right X, Rules.Frame.van, Rules.Frame.van, left, left]
    rw [← inf]; exact cut _ _ _
  have const : c.C ((c.σ.Γ 1 (sheaf B)).reindex e) := Class.reindex _ (c.σ.const_Γ ..)
  refine ⟨_, const, ?_, fun v l => ⟨?_, ?_⟩⟩
  · obtain ⟨θ, p, drift⟩ := c.exists_drift_le a δ0
    filter_upwards [c.square.eventually_diagonal (half_pos p)] with α t
    replace t := t.thin
    obtain ⟨y, k, val, fine, dR, dN⟩ := ((c.excMod_graph_le a a t.1 fun σ z => drift _ (by rw [← dist_inv_inv, inv_inv, inv_one]; linarith [t.3 z.ne']) _
      (by linarith [t.2 σ])).and <| f.val_K.and <| Curve.fine.and <| (c.eventually_dom a).and (c.eventually_dom (c.alg_of_const const))).exists
    obtain ⟨dK, val⟩ := val α t.1
    have reg := fine.regular t.1
    have := (layer c.C.regularLaws.zero reg (y.const R) (y.on o)).trans (excMod_le reg.integrable reg.nonneg _ _ R (y R))
    rw [Rules.Frame.van, Sections.van_zero, f.packing.packs.pack_top, zero_add, show ∫ x, y.graph α x = mass α from fine.integral_graph t.1.2.1] at this
    change exc _ ((f.K α).pow _ ⊔ R) ≤ _
    rw [← y.emb.exc_apply_apply dN (Class.sup _ (Class.pow _ dK) dR), y.emb.map_sup (Class.pow _ dK) dR, y.emb.map_pow dK, val, y.map_const const]
    refine le_trans (by simp) (this.trans ?_)
    rw [excess_self₃]; nlinarith [show _ ≤ δ * mass α from k, mass_nonneg t.1, excess_le_dist₂ B R]
  · obtain z | z := le_total v 0
    · exact le_trans (by linarith [h.degree.1]) (rk_nonneg _)
    have k := c.σ.vanLaws.excess_le_lenMod dom (P.div v).2 1
    rw [lenMod_sheaf (Constants.Regular.nonneg (P.div v).2) b, show ∫ x, (P.div v).1 x = _ from P.integral _, max_eq_left (by linarith), excess_eq_rank_sub_rank_inf₂, c.σ.rk_Γ dom,
      H0_bot_sheaf b, Nat.cast_one] at k
    have : rk ((c.σ.Γ 1 (sheaf B)).reindex e ⊓ (f.factor.van (P.div v)).pow _) = rk (c.σ.Γ 1 (sheaf B) ⊓ (c.σ.van 1 (P.div v).1).left _) :=
      .trans (by rw [show (f.factor.van _).pow _ = _ from left _, inf]) (rk_reindex e _)
    rw [this]
    nlinarith [le_h0_bot b le_rfl 1, (abs_le.1 ((abs_rk_sub_le B R).trans near)).1, h.rank]
  · have reg := P.regular h.degree.1
    have k := layer (X := (⊥ : L.Sub Unit).comap .snd) (P.div v).2 reg (Class.comap _ (Class.bot _)) (Class.comap _ (Class.bot _))
    have z : 0 ≤ d • E := smul_nonneg h.degree.1 P.nonneg
    have len := Graph.Base.lenAt_le_of_dist .snd z near
    rw [lenAt_eq_lenMod _ z b, map_smul, P.degree, show lenMod (order (d • E)) _ = lenMod (d • order E) ((sheaf B).map .snd) from
      integral_congr_ae ((order_smul P.nonneg h.degree.1).mono fun _ e => by simp [e])] at len
    rw [excMod_eq reg.integrable reg.nonneg b (Class.comap _ Bdl.bot), ← Boxes.lenMod_map_sup reg.integrable reg.nonneg _ _ (Class.bot _),
      show (P.div v).1 + d • order E = (P.div (v - d)).1 from (add_smul ..).symm.trans (congrArg (· • _) (by have := h.degree.1; grind))] at k
    refine (excess_mono₃ le_rfl (sup_le (fun x m => ?_) (Lin.Sub.comap_mono _ bot_le))).trans (k.trans ?_)
    · simpa using! mem_pow.1 m (.inr ())
    · simp at len ⊢; nlinarith [h.zeros, h.degree.2]

theorem exists_on {A : Set Site} (i : A.Infinite) : ∃ F : Rules.Factor c.square, F.width = 1 ∧ F.sites ⊆ A ∧ Monotone (F.van <| P.div ·) ∧ P.Serves F := by
  obtain ⟨F, one, mono, h⟩ := P.exists_factor
  obtain ⟨g, -, l⟩ := exists_into Set.countable_empty F.countable A.empty_subset (by simpa)
  have s := F.copy_spec g
  refine ⟨F.copy g, one, l, fun _ _ l => (perm g).mono (mono l), fun δ d R k a o => ?_⟩
  obtain ⟨R, rfl⟩ : ∃ X, perm g X = R := ⟨perm g⁻¹ R, by simp⟩
  rw [s.sites, ← Set.image_compl_eq g.bijective, on_image_perm] at o
  obtain ⟨N, n, h⟩ := h (δ := δ) (d := d) (R := R) (by simpa using k.perm g⁻¹) (by simpa using a) o
  exact ⟨perm g N, by simpa, by simpa only [s.K, s.van, ← (perm g).map_pow, ← (perm g).map_comap, ← (perm g).map_sup, ← (perm g).map_inf, Emb.excess_hom_eq, Emb.rk_eq] using h⟩

theorem rk_van (one : F.width = 1) (v) : rk (F.van (P.div v)) = max (min v 1) 0 := by simpa [one, P.sub_degree] using F.rk_van (P.div v)

theorem rk_sections (one : F.width = 1) (l : v ≤ 1) (A) (o : F.Off A := by member) : rk (F.Γ A ⊓ F.van (P.div v)) = h0 ⊥ A v := by
  have := F.rk_sections o.1 o.2 le_rfl (P.div v)
  rwa [F.T_width, one, P.sub_degree, min_eq_left l, one_mul, inf_top_eq] at this

theorem h0_eq (d : Disjoint F.sites G.sites) (f : F.width = 1) (g : G.width = 1) (t : c.square.Diagonal δ α) (a : v ≤ 1) (b : w ≤ 1) :
    h0 ⊥ (G.K α ⊓ G.van (P.div v)) w = c.square.V α w v := by
  rw [← F.rk_Γ_T _ (b.trans f.ge), ← F.h0_K_T t.fin.1 (b.trans f.ge), ← P.rk_sections g a _, F.Γ_inf, G.Γ_inf, Factor.symm d t.fin.1, t.adj,
    F.Γ_eq (G.van _), G.Γ_eq (F.T w), inf_right_comm]

theorem inf_cells (a : IsProfile α) (s : ∀ σ, α σ ≠ 0 → |Z.pos σ| < 1 / 2) {z : ℕ → Z} (pos : ∀ j, Z.pos (z j) = j) (n : ℕ) :
    ∃ φ, IsProfile φ ∧ mass φ = n * mass α ∧ (∀ σ, φ σ ≠ 0 → Z.pos σ < n - 1 / 2) ∧ (Finset.range n).inf (fun j => c.square.tr (z j) (F.K α)) = F.K φ := by
  induction n with
  | zero => exact ⟨0, .zero, by simp [mass]⟩
  | succ n ih =>
    obtain ⟨φ, p, m, l, e⟩ := ih
    have k (σ) (h : Z.shift (z n) α σ ≠ 0) : |Z.pos σ - n| < 1 / 2 := by simpa [pos, sub_eq_add_neg] using s _ h
    have q := a.shift (z n)
    refine ⟨Z.shift (z n) α + φ, q.add p, by rw [mass_add q p, m]; simp; ring, fun σ h => by have := k σ; have := l σ; simp only [Pi.add_apply] at h; push_cast; grind, ?_⟩
    rw [Finset.range_add_one, Finset.inf_insert, e, F.tr_K a, ← F.K_sup q p]
    congr 1; ext σ
    have := k σ; have := l σ; have : 0 ≤ φ σ := p.1 σ; have : 0 ≤ Z.shift (z n) α σ := q.1 σ
    simp only [Pi.add_apply, Pi.sup_apply]; grind

include P in
theorem exists_jets (σ : SiteDoubling) {R : I → L.Sub (Unit ⊕ Unit)} {δ d : I → ℝ} (h : ∀ r, Vanishing E (δ r) (d r) (R r)) (a : ∀ r, c.Alg (R r)) (o : ∀ r, On σ.Aᶜ (R r))
    {z : ℕ → Z} (zero : z 0 = 1) (pos : ∀ j, Z.pos (z j) = j) :
    ∃ J : Jets L I, J.Valid σ (5 * δ ·) d ∧ J.Light ∧ J.In c.C.toClass c.Alg ∧ J.R = R ∧ ∀ i j, J.K i j = c.tr (z j) (J.K i 0) := by
  obtain ⟨F, one, sub, mono, serves⟩ := P.exists_on σ.infinite
  choose N const values big using fun r => serves (h r) (a r) (On.mono (o r) (by simpa))
  have s := F.copy_spec σ.g
  generalize F.copy σ.g = G at s
  have dis : Disjoint F.sites G.sites := σ.disjoint.mono (sub.trans σ.subset) (s.sites ▸ Set.image_mono (sub.trans σ.subset))
  have one' := s.width.trans one
  obtain ⟨θ, θ0, short⟩ := Metric.continuous_iff.1 Z.continuous_pos 1 _ one_half_pos
  obtain ⟨u, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' θ0
  choose α t using fun i => (c.square.eventually_diagonal (mem i).1).exists
  have thin : Tendsto α atTop c.square.thin := c.square.hasBasis_thin.tendsto_right_iff.2 fun _ p => (lim.eventually_le_const p).mono fun i => (t i).mono
  obtain ⟨n, light⟩ := eventually_atTop.1 (thin.eventually (c.square.eventually_mass_le one_pos))
  obtain ⟨α, thin, t, light⟩ : ∃ α : ℕ → _, Tendsto α atTop c.square.thin ∧ (∀ i, ∃ u < θ, c.square.Diagonal u (α i)) ∧ ∀ i, mass (α i) ≤ 1 :=
    ⟨_, thin.comp (tendsto_add_atTop_nat n), fun _ => ⟨_, (mem _).2, t _⟩, fun _ => light _ (by simp)⟩
  choose u lt t using t
  let J : Jets L I := ⟨fun v => F.van (P.div v), fun i j => c.square.tr (z j) (F.K (α i)), fun i => F.Γ (G.K (α i)), R, N⟩
  have K (i) : J.K i 0 = F.K (α i) := by simpa only [J, zero] using c.square.tr_one (F.alg_K _)
  have μ (i) : J.μ i = mass (α i) := by
    have := F.rk_K (t i).thin.1
    rw [one, max_eq_left (by linarith [light i])] at this; rw [Jets.μ, K]; linarith
  have count {v w η} (a : 0 < v) (a' : v ≤ 1) (b : 0 < w) (b' : w ≤ 1) (p : 0 < η) :
      ∀ᶠ i in atTop, (w - mass (α i)) * (v - mass (α i)) - η * mass (α i) ≤ h0 ⊥ (G.K (α i) ⊓ G.van (P.div v)) w := by
    filter_upwards [thin.eventually ((c.square.eventually_diagonal p).and ((c.square.eventually_mass_le a).and (c.square.eventually_mass_le b)))] with i ⟨t, a, b⟩
    have := t.fin.le_V b (t.comass.trans_le a)
    rw [t.comass] at this; rw [P.h0_eq dis one one' t a' b']; linarith [t.E_le]
  refine ⟨J, ⟨fun _ => F.on_van' sub, fun i => K i ▸ F.on_K' sub,
    fun i => F.on_Γ (sub.trans Set.subset_union_left) (G.on_K' (s.sites ▸ (Set.image_mono sub).trans Set.subset_union_right)), fun v w l => ?_, P.rk_van one,
    fun i => μ i ▸ (t i).mass_pos, ?_, fun i v n l => ?_, fun i => ?_, fun i δ p => ?_, fun {v w η} a a' b b' p => ?_,
    fun r => by simpa only [μ, K] using thin.eventually (values r), fun r v l => (big r v l).1, fun r v l => (big r v l).2⟩, fun v p l => ?_,
    ⟨fun _ => F.const_van _, fun _ _ => c.square.alg_tr _ (F.alg_K _), fun _ => F.const_Γ _, a, const⟩, rfl, fun i j => by rw [K]; rfl⟩
  · exact mono l
  · refine tendsto_order.2 ⟨fun _ l => .of_forall fun i => l.trans (μ i ▸ (t i).mass_pos), fun _ p => ?_⟩
    exact (thin.eventually (c.square.eventually_mass_le (half_pos p))).mono fun i l => by linarith [μ i]
  · obtain ⟨φ, p, m, -, e⟩ := inf_cells (F := F) (t i).thin.1 (fun σ n => by simpa using short σ (((t i).thin.3 n).trans_lt (lt i))) pos n
    have k := F.rk_van_K (P.div v) p le_rfl
    rw [P.rk_van one, μ, max_le_iff] at l
    rw [F.T_width, one, P.sub_degree, max_eq_right (by linarith)] at k
    simpa [J, e] using k
  · change perm σ.g (F.Γ _) = F.Γ _
    rw [← s.Γ, s.K, ← perm_mul, σ.mul_self, perm_one, Factor.symm dis (t i).fin.1, (t i).adj, s.K]
  · obtain ⟨θ, q, k⟩ := F.values (G.alg_K (α i)) (by member) δ p
    simpa only [μ, K, ← s.K] using (thin.eventually (c.square.eventually_diagonal q)).mono fun _ t => k _ t.thin
  · filter_upwards [count a a' b b' p] with i l
    rw [← P.rk_sections one b' _, F.Γ_inf, F.Γ_eq (G.van _), inf_assoc, inf_comm] at l
    rw [μ, excess_eq_rank_sub_rank_inf₂]; simp only [J, ← s.van]
    rw [(F.indep' (A := G.van _) (B := F.van _)).rk_inf, P.rk_van one, P.rk_van one', min_eq_left a', min_eq_left b', max_eq_left a.le, max_eq_left b.le]
    nlinarith [sq_nonneg (mass (α i))]
  · replace p : (0 : ℝ) < v := mod_cast p
    replace l : (v : ℝ) ≤ 1 := mod_cast l
    filter_upwards [count p l one_pos le_rfl p, thin.eventually (c.square.eventually_mass_le p)] with i k m
    have r := F.rk_van_K (P.div v) (t i).thin.1 le_rfl
    rw [F.T_width, one, P.sub_degree, min_eq_left l, max_eq_left (by linarith), inf_top_eq, inf_comm] at r
    rw [s.K, s.van, ← Hom.map_inf, h0_perm'] at k
    rw [μ, K]; change HasSize (F.K _ ⊓ F.van _) _ _
    generalize F.K _ ⊓ F.van _ = A at *
    rw [h0_eq_peak] at k
    have b := subbundle_peak A 1; have le := peak_le A 1
    exact ⟨_, b, by nlinarith [rk_mono le, sq_nonneg (mass (α i))], by rw [dist_of_le le]; nlinarith [Degrees.ht_nonneg b, sq_nonneg (mass (α i))]⟩

end IsPole
end FormsAsCovers.Near.Diagonal
