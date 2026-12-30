import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FractionAction

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots)
open Divisor (Ample)
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {C : Common L} {P : Outline} {W : Finset (Wall (m + 1))} {R S Ω : Set Site}

variable (C R S Ω) in
structure Fresh : Prop where
  countable : (R ∪ S ∪ Ω).Countable
  subset : C.room 4 ⊆ R
  disjoint : Disjoint R S
  infinite : S.Infinite
  spare : (Ω \ (R ∪ S)).Infinite

theorem exists_fresh (c : R.Countable) (l : C.room 4 ⊆ R) : ∃ S Ω, Fresh C R S Ω := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  have d : Disjoint R (range u) := disjoint_right.2 (forall_mem_range.2 new)
  obtain ⟨S, s, n, a, b⟩ := exists_half (infinite_range_of_injective inj)
  exact ⟨S, _, (c.union n).union (countable_range u), l, d.mono_right s, a, by rwa [← Set.sdiff_sdiff, d.sdiff_eq_right]⟩

def Outline.height (P : Outline) (v : Norm m) : Divisor (m + 1) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun l =>
  -Real.logb ℓ (Finset.univ.sup fun j => ‖(v.1⁻¹ • l).form j‖₊ ^ sideSize P.area.centre.size l.side * Leaf.pw (P.round (v.2 l.side j)) : ℝ≥0)

theorem Outline.height_map (P : Outline) (v : Norm m) (β) (D : Divisor (m + 1)) : P.height (β * v.1, v.2) (D.mapDomain (β • ·)) = P.height v D := by
  simp [height, Function.comp_def, mul_smul]

theorem Outline.eventually_flat (P : Outline) (v : Norm m) (q D) : ∀ᶠ X in lists L (P.vertex v) {P.frameCircle q}, ∀ j, P.weight v (X.point j).2 D = P.height v D := by
  refine mem_inf_of_left (mem_inf_of_left ?_)
  filter_upwards [P.eventually_pos v q ∅, D.support.eventually_all.2 fun l _ => Setting.eventually_generic (p := fun _ => _) fun c k =>
    Finset.mem_singleton.1 k ▸ P.generic_abs v q l] with X p h j
  obtain ⟨b, o, -⟩ := p j _ (X.point_mem j).2
  refine (P.weight_eq ..).trans (Finsupp.sum_congr fun l k => congrArg (D l * ·) ?_)
  have s : ((X.point j).2.side l.side).size = sideSize P.area.centre.size l.side := by
    unfold Leaf.Shtuka.side sideSize; split; exacts [Roots.size_unity, by simp only [Roots.size, P.norm_eq (Stokes.set_anti _ (by positivity) b)]]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (v.1⁻¹ • l).ne_zero
  dsimp only
  rw [Wall.ord, h l k j _ (X.point_mem j).2, s, NNReal.coe_mul, Real.logb_mul (NNReal.coe_pos.2 (Leaf.Grids.metric_pos _ o _)).ne'
    (NNReal.coe_pos.2 (Finset.lt_sup_iff.2 ⟨i, by simp, mul_pos (NNReal.rpow_pos (nnnorm_pos.2 n)) (by simp)⟩)).ne']; ring

namespace Level
variable (N : Level C P) (b : Back L) (v w : Norm m) {d : Design G}

structure Reads (R S Ω : Set Site) (p : Set G × ℝ) (π : G × Pt (m + 1) → G × Pt (m + 1)) (F : G × Pt (m + 1) → L.Fun →+ Bop K) : Prop where
  sites (x) {φ : L.Fun} : φ.On R → (F x φ).On ((R ∪ S ∪ Ω) \ C.room 4)
  mul (x) (c : Bop K) (φ) : c.On (C.room 4 ∪ S)ᶜ → c * F x φ = F x (L.left c φ)
  deep (x φ t) : N.Low {y | (π x).1⁻¹ * y.1 ∈ p.1 ∧ dist (π x).2.entry y.2.entry < p.2} t φ → Deep (t - 1) (F x φ)

def Lower (D : Divisor (m + 1)) (θ ε : ℝ) (φ : L.Fun) (f : G × Pt (m + 1) → Bop K) : Prop := N.copies * (N.read v D φ).len (θ - N.height v D) ≤
  (1 + P.slack) ^ (2 * m + 1) * D.volume * (N.mass w fun j => (f ((N.list w).point j)).len (θ - N.height v D)) + ε

theorem sum_block {E} (r : N.Ready v E) (f : _ → ℝ) :
    N.copies * ∑ j, ((N.jets v E).block j).rank * f j = (1 + P.slack) ^ (2 * m + 1) * E.volume * N.mass v f := by
  simp only [Finset.mul_sum, ← mul_assoc (N.copies : ℝ), Jets.rank _ _ r, P.volume_thick _ r.1]
  simp [mass, Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]

theorem exists_rig_of_ready {E} (r : N.Ready v E) : ∃ R : Rig P (N.list v) (C.room 4) N.cut E, R.sites = C.room 2 ∧ R.block = (N.jets v E).block ∧ R.read = N.read v E := by
  obtain ⟨⟨R, -, b⟩, J, e⟩ := And.intro (N.exists_rig v r (.refl _) rfl rfl fun _ => rfl) ((N.jets v E).out r)
  exact ⟨⟨_, C.room.mono (by simp), _, J, by simpa [b] using R.blocks, by simpa [b] using R.rank⟩, rfl, rfl, Finset.sum_congr rfl fun j _ => e j⟩

abbrev translatedJets {s : Spec m P} {g β} (e : L.Transport L' 1 g β) (E : Divisor (m + 1)) (pt : (N.list v).J → G × s.set N.depth)
    (h : ∀ j, ∀ x ∈ (N.list v).leaves j ×ˢ (N.list v).piece j, x.1 * g⁻¹ ∈ (pt j).1 • d.leaves ∧ Cells.apart (pt j).2.1 (x.2.translate β⁻¹.1) ≤ d.modulus ∧
      x.2.base ∈ P.disc N.depth) : Probes L' s d N.depth (C.room 4) where
  Idx := (N.list v).J
  pt := pt
  block := (N.jets v E).block
  read j := (N.jets v E).read j ∘ₗ ⟨e.map.symm.toAddHom, fun x φ => e.map.injective (by simpa using (e.smul x.unop (e.map.symm φ)).symm)⟩
  blocks := ⟨(Jets.blocks _).1, fun j => ((Jets.blocks _).on j).mono (C.room.mono (by simp))⟩
  mul_read j _ := Jets.mul_read _ j _
  on_read j φ o := Jets.on_read _ j (C.room.mono (by simp)) (e.on_iff.1 (by simpa using o))
  deep j φ t l := Jets.deep _ j <| e.le_iff.1 <| by
    obtain ⟨a, b⟩ := (N.list v).point_mem j
    refine Eq.mpr (congrArg (Setting.Fun.IsBoundedByPow · _ _ _) (e.map.apply_symm_apply φ)) (l.mono (fun x k => ?_) (fun z k => ?_) fun _ _ => le_rfl)
    · simpa using (h j (x * g, _) ⟨k.1, b⟩).1
    · simpa using (h j (_, z.translate β.1) ⟨a, k⟩).2

variable [P.Slight m]

variable (C P) in
theorem eventually_sum_read_eq {g β D} (e : L.Transport L' 1 g β) (h : d.leaves ∈ 𝓝 1) (p : 0 < d.modulus) (w : ∀ l ∈ D.support, β • l ∈ W) :
    Eventually C P fun N => (∀ j, ((N.list v).point j).2.translate β⁻¹.1 ∈ N.set W) → ∃ M : Probes L' (P.spec W) d N.depth (C.room 4),
      ∑ j, M.block j = N.all v D ∧ (∀ φ, ∑ j, M.read j (e.map φ) = N.read v D φ) ∧
        ∀ j, P.weight (β * v.1, v.2) (M.pt j).2 (D.mapDomain (β • ·)) = P.height v D := .of_forall fun q => by
  have := L.topGroup
  obtain ⟨r, p, k⟩ := exists_apart_le β⁻¹.1 p
  refine ((tendsto_eval_pi _ v).eventually ((P.eventually_flat v q D).and (mem_inf_of_left (inter_mem_inf (P.eventually_pos v q ∅) (mem_lift'
    (prod_mem_prod (Continuous.tendsto' (f := (g * · * g⁻¹)) (by fun_prop) 1 1 (by simp) h) (Iic_mem_nhds p))))))).mono fun X ⟨H, b, s⟩ =>
      .of_forall fun Q x y i => ?_
  let N : Level C P := ⟨q, X, Q, x, y⟩
  refine ⟨N.translatedJets v e D (fun j => (((X v).point j).1 * g⁻¹, ⟨_, i j⟩)) fun j x u => ⟨by simpa [mem_smul_set_iff_inv_smul_mem, mul_assoc] using (s j x u).1,
    k _ _ ((dist_eq_norm' ..).ge.trans (s j x u).2), (b j _ u.2).1⟩, rfl, fun _ => ?_, fun j => ?_⟩
  · rw [read, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun j _ => congrArg ((N.jets v D).read j) (e.map.symm_apply_apply _)
  exact (P.weight_translate v (Stokes.log_ne_of_mem (P.base_mem (i j).1) le_rfl) fun l k => P.abs_pos (i j).1 (w l k)).symm.trans (by simpa using H j)

theorem eventually_stage_bound (b : Back L') (s : L'.sites = L.sites) : ∀ᶠ d in (P.spec (m := m) ∅).designs G, ∀ᶠ q in atTop, ∀ (N : Level C P) {R S Ω}, Fresh C R S Ω →
    Nonempty (DiscFractionData b (P.spec ∅) d q N.quality (C.room 4) S N.cut) := ((P.spec ∅).eventually_stage_bound b C.two).mono fun _ h => h.mono fun _ h N _ _ _ f => by
  obtain ⟨p, o, r⟩ := N.exists_cut.choose_spec
  refine h _ (L.sites ∪ C.room 2 \ C.room 1) _ _ _ (C.countable 4) (f.countable.mono (subset_union_right.trans subset_union_left)) f.infinite
    (f.disjoint.mono_left f.subset) (s ▸ subset_union_left) (union_subset (C.sites_subset 4) (sdiff_subset.trans (C.room.mono (by simp))))
    ((C.infinite 1).mono fun x k => ⟨.inr k, fun i => k.2 (C.sites_subset 1 (s ▸ i))⟩) p
    (o.mono fun x k => ⟨C.room.mono (by simp) k.1, not_or_intro k.2 (·.2 k.1)⟩) (r ▸ div_pos (inv_pos.2 C.unit_pos) N.copies_pos)

theorem eventually_reads {g β} (e : L.Transport L' 1 g β) (b : Back L') {p : Set G × ℝ} (h : p.1 ∈ 𝓝 1 ∧ 0 < p.2) : ∀ᶠ d in (P.spec (m := m) ∅).designs G,
    ∀ (N : Level C P) {R S Ω} (t : DiscFractionData b (P.spec ∅) d N.depth N.quality (C.room 4) S N.cut) {u : Bop K}, Fresh C R S Ω →
      u.On (C.room 4)ᶜ ∧ u.On (R ∪ S ∪ Ω) ∧ Deep 0 u → N.Reads R S Ω p (shift (g, β) ∘ b.rep) fun x => (t.fractionData.frac u x).comp e.map.toAddMonoidHom := by
  have := L.topGroup
  obtain ⟨r, q, k⟩ := exists_apart_le β.1 (half_pos h.2)
  filter_upwards [(P.spec ∅).eventually_small (Continuous.tendsto' (f := (g⁻¹ * · * g)) (by fun_prop) 1 1 (by simp) h.1) q] with d s N R S Ω t u f i
  refine ⟨fun x φ o => ?_, fun x c φ o => (t.fractionData.mul_frac o ..).trans (by
    simp [e.left φ (o.mono (compl_subset_compl.2 ((C.sites_subset 4).trans subset_union_left)))]), fun x φ θ l => ?_⟩
  · replace o : (e.map φ).On R := by simpa using e.on_iff.2 o
    refine On.inter (t.fractionData.on_frac (o.mono fun s k => .inl (.inr ⟨.inl (.inl k), disjoint_left.1 f.disjoint k⟩)) i.2.1 (subset_union_right.trans subset_union_left) x) ?_
    by_cases y : x.2 ∈ (P.spec ∅).set N.depth
    · exact (congrArg (Bop.On _) (t.fractionData.frac_eq y ..)).mpr (t.fractionData.fractionConstruction.off_frac _ (t.fractionData.off_read (o.mono (f.disjoint.subset_compl_right.trans subset_union_left)) _) i.1)
    · exact (congrArg (Bop.On _) (t.fractionData.frac_of_not y ..)).mpr .zero
  refine (t.fractionData.deep_frac (t := θ) i.2.2 fun y => (e.le_iff.2 (l {c | ((b.rep x).1 * g)⁻¹ * c ∈ p.1} {z | dist ((b.rep x).2.translate β.1).entry z.entry < p.2}
    fun _ => id)).mono ?_ (fun z a => ⟨(dist_eq_norm' ..).trans_lt ((k _ _ (a.1.trans s.2.2.2.1.le)).trans_lt (half_lt_self h.2)), ?_⟩) fun _ _ => le_rfl).mono
      (sub_le_sub_left ((P.spec ∅).loss_le.trans (P.spec (m := m) ∅).err_le) _)
  · rintro _ ⟨⟨c, a, rfl⟩, -⟩; simpa [mul_assoc] using s.1 a
  have a := a.2
  rw [t.outer_eq, t.inner_eq, Back.rep, Leaf.Shtuka.base_sl_smul, P.depth_circle_eq_add] at a
  rw [base_translate]
  exact P.mem_set.2 (sub_add_sub_cancel z.base x.2.base _ ▸ Leaf.norm_add_le' a (P.mem_set.1 y.2))

def Upper (d : Design G) (W : Finset (Wall (m + 1))) (T : Set Site) (n : ℕ) (D E : Divisor (m + 1)) (θ ε : ℝ) (φ : L.Fun) (f : G × Pt (m + 1) → Bop K) : Prop :=
  ∃ r : Fin n → G × Pt (m + 1) → Bop K, (∀ l x, (r l x).On T) ∧ (∀ l, N.IsFrac b v d W E (r l)) ∧
    (1 + P.slack) ^ (2 * m + 1) * E.volume * (N.mass v fun j => (f ((N.list v).point j)).len (θ - N.height v D)) ≤
      N.copies * len (Finset.univ.sup fun l => (mix (N.jets v (D + E)).block (r l ∘ (N.list v).point) * N.read v (D + E) φ).lattice)
        (ball (θ - N.height v D - N.height v E)) + ε

variable (C P) {α : Type} [Fintype α] {D E : α → Divisor (m + 1)} {θ : α → ℝ} {Θ ρ : ℝ} (pos : 1 ≤ Θ) (pρ : 0 < ρ) {n : ℕ} (pn : 0 < n) {p : Set G × ℝ}
  (hp : p.1 ∈ 𝓝 1 ∧ 0 < p.2) (fresh : Fresh C R S Ω)

def Fits {C : Common L} {P} (N : Level C P) (ρ : ℝ) (v : Norm m) (E : Divisor (m + 1)) : Prop := N.Ready v E ∧ (N.all v E).rank ≤ ρ / N.copies

include pos pρ pn hp fresh

theorem eventually_make (h : ∀ a, (D a).support ⊆ W ∧ (E a).support ⊆ W ∧ Ample (D a) ∧ Ample (E a) ∧ 0 < θ a ∧ θ a + 4 ≤ Θ) :
    ∀ᶠ d in (P.spec W).designs G, Eventually C P fun N => N.Inside b v W → (∀ a, N.Fits ρ v (D a) ∧ N.Fits ρ v (E a) ∧ N.Fits ρ v (D a + E a)) →
      ∀ y : α → Bop K, (∀ a, (y a).On R ∧ Deep 0 (y a)) → ∃ F, N.Reads R S Ω p b.rep F ∧ ∀ a,
        let φ := op (y a) • N.integral v (D a)
        N.Lower v v (D a) (θ a) ((3 * Fintype.card α / n + 18 * (4 * (m + 1) * P.slack)) * Θ * ρ) φ (F · φ) ∧ N.IsFrac b v d (D a).support (D a) (F · φ) ∧
        N.Upper b v d W ((R ∪ S ∪ Ω) \ R) n (D a) (E a) (θ a) (18 * (4 * (m + 1) * P.slack) * Θ * ρ) φ (F · φ) := by
  have one (φ : L.Fun) : (L.copy 1 (by simp)).map φ = φ := φ.exists_on.choose_spec.2.copy_eq _ (by simp)
  filter_upwards [(P.spec W).eventually_bounds b v C.two h pos pn, eventually_stage_bound (C := C) (P := P) b rfl,
    eventually_reads (C := C) (P := P) (L.copy 1 (by simp)) b hp, (P.spec W).eventually_small univ_mem one_pos] with d H tool reads s
  filter_upwards [H, tool, eventually_all.2 fun a => eventually_sum_read_eq C P v (W := W) (D := D a) (L.copy 1 (by simp)) s.2.2.1 s.2.2.2.2.1
    fun l k => by simpa using (h a).1 k] with q H tool M
  filter_upwards [(tendsto_eval_pi _ v).eventually (H.and (eventually_all.2 fun a => P.eventually_flat v q (D a))), eventually_all.2 M] with X ⟨H, flat⟩ M
  filter_upwards [eventually_imp_distrib_left.2 H, eventually_all.2 M] with Q H M x x' inside fits y hy
  let N : Level C P := ⟨q, X, Q, x, x'⟩
  replace inside (j z) (k : z ∈ (X v).piece j) : z ∈ N.set W := inside ⟨1, b.one_mem, z, mem_iUnion.2 ⟨j, k⟩, one_smul ..⟩
  obtain ⟨t⟩ := tool N fresh
  choose M M₁ M₂ M₃ using fun a => M a x x' fun j => by simpa using inside j _ ((X v).point_mem j).2
  choose A A₁ A₂ _ using fun a => N.exists_rig_of_ready v (fits a).1.1
  choose B B₁ B₂ _ using fun a => N.exists_rig_of_ready v (fits a).2.1.1
  choose J J₁ J₂ J₃ using fun a => N.exists_rig_of_ready v (fits a).2.2.1
  have k := N.copies_pos
  obtain ⟨u, U, H⟩ := H (fun j z k => (inside j z k).1) (t.restrict (Finset.empty_subset W) le_rfl) A B J M (φ := (N.integral v <| D ·)) (y := y)
    (N.first v) (C.sites_subset 2) (C.room.mono (by simp)) ((C.infinite 2).mono (sdiff_subset_sdiff_left (C.room.mono (by simp))))
    N.on_cut (fun a => ⟨(A₁ a).le, (B₁ a).le, (J₁ a).le⟩) (fresh.countable.mono subset_union_left) (union_subset_union_left _ fresh.subset) fresh.spare
    (div_pos pρ k) (fun a => ⟨A₂ a ▸ (fits a).1.2, B₂ a ▸ (fits a).2.1.2, J₂ a ▸ (fits a).2.2.2, M₁ a ▸ (fits a).1.2⟩)
    fun a => ⟨N.sharp v (h a).1, N.on_integral v, (hy a).1.mono (subset_sdiff.2 ⟨subset_union_left, fresh.disjoint⟩), (hy a).2, fun j =>
      le_add_of_le_of_nonneg (le_of_eq_of_le (by simpa [← Function.id_def] using M₃ a j) (flat a _).ge) P.slack_pos.le⟩
  have e (j) := t.frac_restrict (Finset.empty_subset W) le_rfl (inside j _ ((X v).point_mem j).2).1
  have off (a) := t.fractionData.fractionConstruction.off_copy ((hy a).1.mono fresh.disjoint.subset_compl_right)
  refine ⟨t.fractionData.frac u, ?_, fun a => ?_⟩
  · convert reads N t fresh U using 1
    exacts [funext fun _ => by simp [shift], funext fun _ => AddMonoidHom.ext (by simp [one])]
  obtain ⟨lo, ψ, r, s, o, i, hi⟩ := H a
  simp only [one] at M₂
  replace lo := mul_le_mul_of_nonneg_left lo k.le
  replace hi := mul_le_mul_of_nonneg_left hi k.le
  simp only [mul_add (N.copies : ℝ), mul_left_comm (N.copies : ℝ) _ (ρ / _), mul_div_cancel₀ _ k.ne'] at lo hi
  rw [A₂, N.sum_block v (fits a).1.1, M₂] at lo
  rw [B₂, N.sum_block v (fits a).2.1.1, J₂, J₃] at hi
  simp only [e] at lo hi
  have w : S ∪ Ω \ (R ∪ S) ⊆ (R ∪ S ∪ Ω) \ R := by have := disjoint_left.1 fresh.disjoint; clear * - this; grind
  exact ⟨by simpa only [Lower, map_smul, op_smul_eq_mul] using! lo,
    ⟨_, t, _, _, N.sharp v le_rfl, N.on_integral v, (off a).mul U.1, ((hy a).2.perm _).mul U.2.2, funext fun _ => (t.fractionData.frac_smul ..).symm⟩,
    fun l x => t.fractionData.frac (r l) x ψ, fun l x => (t.fractionData.on_frac (o.mono (subset_union_left.trans subset_union_left)) (i l).1 subset_union_left x).mono w,
    fun l => ⟨_, t, _, _, s, o, (i l).1.mono fun _ k j => (w k).2 (fresh.subset j), (i l).2, rfl⟩, by simpa only [map_smul, op_smul_eq_mul] using! hi⟩

theorem eventually_moved (g : G × SL(m + 1, ℚ_[ℓ])) (h : ∀ a, (∀ l ∈ (D a).support, g.2 • l ∈ W) ∧ Covers g.2 (D a).support W ∧ Ample (D a) ∧ 0 < θ a ∧ θ a + 4 ≤ Θ) :
    Eventually C P fun N => let w : Norm m := (g.2 * v.1, v.2); let E := fun a => (D a).mapDomain (g.2 • ·)
      N.Inside b w W → (∀ j, ((N.list v).point j).2.translate g.2⁻¹.1 ∈ N.set W) → (∀ a, N.Fits ρ v (D a) ∧ N.Fits ρ w (E a) ∧ N.Fits ρ w (E a + E a)) →
      ∀ y : α → Bop K, (∀ a, (y a).On R ∧ Deep 0 (y a)) → ∃ F, N.Reads R S Ω p (b.rep ∘ shift g) F ∧ ∀ a,
        let φ := op (y a) • N.integral v (D a)
        N.Lower v w (D a) (θ a) ((3 * Fintype.card α / n + 18 * (4 * (m + 1) * P.slack)) * Θ * ρ) φ (F · φ) ∧
          ∀ j, Deep (-(5 * P.slack) - N.height v (D a)) (F ((N.list w).point j) φ) := by
  classical
  have e := L.transport 1 g.1 g.2
  have sites := e.sites_eq.trans (image_id _)
  let w : Norm m := (g.2 * v.1, v.2)
  have sub (a) := Finsupp.mapDomain_support.trans (Finset.image_subset_iff.2 (h a).1)
  have amp (a) : Ample ((D a).mapDomain (g.2 • ·)) := by simpa [Ample] using (h a).2.2.1
  have := (P.spec W).neBot b
  obtain ⟨d, H, tool, reads, s, low⟩ := (((P.spec W).eventually_bounds (b.shift e) w C.two (fun a => ⟨sub a, sub a, amp a, amp a, (h a).2.2.2⟩) pos pn).and
    ((eventually_stage_bound (C := C) (P := P) (b.shift e) sites).and ((eventually_reads (C := C) (P := P) e (b.shift e) hp).and
      (((P.spec W).eventually_small univ_mem one_pos).and (eventually_all.2 fun a => (P.spec W).eventually_deep (b.shift e) w (sub a)))))).exists
  filter_upwards [H, tool, eventually_all.2 fun a => eventually_sum_read_eq C P v e s.2.2.1 s.2.2.2.2.1 (h a).1] with q H tool M
  filter_upwards [(tendsto_eval_pi _ w).eventually (eventually_move (b.shift e) e.toG_eq e.toSL_eq (L.unit_translate ..)
      (H.and (eventually_all.2 fun a => P.eventually_flat w q ((D a).mapDomain (g.2 • ·))))),
    (tendsto_eval_pi _ v).eventually (eventually_all.2 fun a => P.eventually_flat v q (D a)), eventually_all.2 M] with X ⟨Y, f, ⟨H, flat⟩, unit, eq⟩ flat' M
  simp only [w, P.height_map] at flat
  obtain ⟨Q₀, H, low⟩ := ((eventually_imp_distrib_left.2 H).and (eventually_all.2 low)).exists
  filter_upwards [eventually_ge_atTop Q₀, eventually_all.2 fun a => P.eventually_sharp (L := L) (h a).2.1 le_rfl Q₀, eventually_all.2 M]
    with Q big sharp M x x'
  dsimp only
  intro inside back fits y hy
  let N : Level C P := ⟨q, X, Q, x, x'⟩
  replace sharp (a) := sharp a (shifted e _) N.off_cut (N.sharp v le_rfl)
  replace inside (j) : Y.piece j ⊆ P.zone W _ := (eq j).2.1 ▸ smul_set_subset_iff.2 fun z i => (inside (smul_mem_smul ((b.shift e).mem_moves _) (mem_iUnion.2 ⟨_, i⟩))).1
  obtain ⟨t⟩ := tool N fresh
  choose M M₁ M₂ M₃ using fun a => M a x x' back
  choose A A₁ A₂ using fun a => N.exists_rig w (fits a).2.1.1 f sites unit (eq · |>.2.2)
  choose J J₁ J₂ using fun a => N.exists_rig w (fits a).2.2.1 f sites unit (eq · |>.2.2)
  have k := N.copies_pos
  obtain ⟨u, U, H⟩ := H inside (t.restrict (Finset.empty_subset W) big) A A J M (φ := fun a => e.map (N.integral v (D a))) (y := y)
    (f.symm (N.first w)) (sites.trans_subset (C.sites_subset 2)) (C.room.mono (by simp))
    ((C.infinite 2).mono (sdiff_subset_sdiff_left (C.room.mono (by simp)))) N.on_cut (fun a => ⟨(A₁ a).le, (A₁ a).le, (J₁ a).le⟩)
    (fresh.countable.mono subset_union_left) (union_subset_union_left _ fresh.subset) fresh.spare (div_pos pρ k)
    (fun a => by
      rw [A₂, J₂, M₁, Function.comp_def, Function.comp_def, f.sum_comp, f.sum_comp]; exact ⟨(fits a).2.1.2, (fits a).2.1.2, (fits a).2.2.2, (fits a).1.2⟩)
    fun a => ⟨sharp a, by simpa using e.on_iff.2 (N.on_integral v), (hy a).1.mono (subset_sdiff.2 ⟨subset_union_left, fresh.disjoint⟩), (hy a).2, fun j =>
      le_add_of_le_of_nonneg ((M₃ a j).trans_le (flat a _).ge) P.slack_pos.le⟩
  have E (j) := t.frac_restrict (Finset.empty_subset W) big (inside j (Y.point_mem j).2)
  replace reads := reads N t fresh U
  refine ⟨fun x => (t.fractionData.frac u ((b.shift e).rep x)).comp e.map.toAddMonoidHom, ⟨fun _ => reads.1 _, fun _ => reads.2 _, fun x φ θ l => reads.3 _ φ θ ?_⟩, fun a => ?_⟩
  · rwa [Function.comp_apply, Back.rep_eq _ ((b.shift e).mem_baseRegion _), shift_rep]
  have height : N.height v (D a) = _ := flat' a _
  refine ⟨?_, f.surjective.forall.2 fun j => ?_⟩
  · have lo := mul_le_mul_of_nonneg_left (H a).1 k.le
    rw [mul_add, mul_left_comm _ _ (ρ / _), mul_div_cancel₀ _ k.ne', A₂, M₂, flat] at lo
    rw [Lower, height, ← Divisor.volume_congr (deg_map g.2 _), ← N.sum_block w (fits a).2.1.1, ← f.sum_comp]
    simp only [E] at lo
    simpa [e.smul, (eq _).1, -op_mul] using lo
  · have := low a (t.restrict (Finset.empty_subset W) big) (le_smul (sharp a).le (hy a).2 fun _ _ => (zero_add _).ge) U.2.2 (Y.point j)
    rw [E, flat, (eq j).1] at this
    simpa [e.smul] using this.mono (s := -(5 * P.slack) - N.height v (D a)) (by linarith)

end Level
end SteinbergForms.Filling.Limit
