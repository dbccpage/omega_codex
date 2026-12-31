import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Germs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.GaussLength
import Gln.GaussianModel.SteinbergForms.Canonical.NearlyIntegralOperators

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open RankTwoForms.Heights (Nearly)
open Generate (excess_image_le₂)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} (𝒦 : Kernels X σ) {S U V : Set Site}
  {t u v : Width} {e : ℝ} {B : Y.Pt → K.Sub Unit} {ψ : Cell X.G} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

set_option linter.unusedSectionVars false

def Room (S U : Set Site) : Prop := ∀ T : Set Site, T.Countable → ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ g '' T ⊆ U

theorem Room.subset (h : Room S U) : S ⊆ U := fun x m => let ⟨_, fix, l⟩ := h {x} (by simp); l ⟨x, rfl, fix x m⟩

theorem Room.exists_on (h : Room S U) (f : K.Map ι κ) : ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ On U ((perm g).onMap f).graph :=
  let ⟨T, c, o⟩ := GaussianFoundations.exists_on f.graph
  (h T c).imp fun g k => ⟨k.1, by rw [← Hom.map_graph]; exact On.mono (On.image o g) k.2⟩

theorem onMap_fixed {f : K.Map ι κ} {g : Equiv.Perm Site} (o : On S f.graph) (fix : ∀ x ∈ S, g x = x) : (perm g).onMap f = f :=
  Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact On.fixed o fix)

theorem rk_comp_le {f : K.Map κ μ} (g : K.Map ι κ) {Z} (l : Z ≤ f.ker) : rk (f.comp g).range ≤ exc g.range Z := by
  rw [← excess_bot₂, Lin.Map.range, image_comp]; exact excess_image_le₂ _ _ (image_le_iff.2 l)

theorem image_inf_pow {f : K.Map ι κ} {A Q} (o : On S f.graph) (a : On S A) (q : On Sᶜ Q) : f.image (A ⊓ Lin.Sub.pow ι Q) = f.image A ⊓ Q.pow κ := by
  have le : f.image (A ⊓ Q.pow ι) ≤ f.image A ⊓ Q.pow κ :=
    le_inf (image_mono _ inf_le_left) ((image_mono _ inf_le_right).trans ((HodgeMetricFramesVote.image_pow (On.indep_compl o q)).trans_le inf_le_right))
  refine le.antisymm (excess_eq_zero₂.1 ?_)
  have x := Lifting.rk_image_add f (A ⊓ Q.pow ι)
  rw [inf_right_comm, rk_inf_pow (X := A ⊓ f.ker) (by sites), rk_inf_pow (X := A) (by sites)] at x
  rw [excess_of_ge₂ le, rk_inf_pow (by sites)]
  linear_combination rk Q * Lifting.rk_image_add f A - x

theorem Room.exists_left (h : Room S U) {f : K.Map ι κ} {Z} (o : On S f.graph) (z : On S Z) :
    ∃ π : K.Map κ ι, On U π.graph ∧ Z ≤ π.ker ∧ rk (π.comp f - 1).range ≤ rk (f.preimage Z) := by
  obtain ⟨p, i, r, -⟩ := exists_projector (f.range ⊔ Z)
  obtain ⟨q, j, s, -⟩ := exists_projector Z
  obtain ⟨c, k⟩ := exists_near p f Z
  replace k := excess_eq_zero₂.1 (le_antisymm (k.trans (by simp [r])) (exc_nonneg ..))
  obtain ⟨g, fix, on⟩ := h.exists_on (c.comp (1 - q))
  have a : Z ≤ (c.comp (1 - q)).ker := s ▸ image_le_iff.2 fun x _ => by simp [show q (q x) = _ from congr($j x)]
  have b : ((c.comp (1 - q)).comp f - 1).range ≤ f.preimage Z := image_le_iff.2 fun x _ => by
    have m := s.le (mem_image.2 ⟨f x, mem_top, rfl⟩)
    obtain ⟨y, -, e⟩ := mem_image.1 (r.ge (sub_mem (le_sup_left (a := f.range) (mem_image.2 ⟨x, mem_top, rfl⟩)) (le_sup_right (b := Z) m)))
    have := k (mem_image.2 ⟨p y, mem_top, rfl⟩)
    rw [Lin.Map.sub_apply, show p (p y) = _ from congr($i y), e] at this
    simp only [mem_preimage]; convert neg_mem (add_mem this m) using 1; simp; abel
  refine ⟨_, on, by simpa [On.fixed z fix] using (perm g).mono a, le_of_eq_of_le ?_ (rk_mono b)⟩
  rw [← (perm g).rk_eq (X := ((c.comp (1 - q)).comp f - 1).range)]
  simp [-Emb.rk_eq, Lin.Map.range, Hom.onMap_comp, onMap_fixed o fix]

theorem Room.exists_column (h : Room S U) {g} (b : Fam Y V fun y => perm g (B y)) (c : V.Countable) (o : ∀ y, On S (B y)) (N : ℕ) (p : 0 < e)
    (l : ∀ y, N * exc ⊤ (B y) ≤ 1 + e) : ∃ f : K.Map Unit (Fin N), On U f.graph ∧ f.act (ball 0) ≤ ball 0 ∧
      (Y.gauss.mean fun y => gens (ball 0) (f.act (ball 0) ⊔ sub ((B y).pow _))) ≤ 2 * e := by
  have := (b.pow (ι := Fin N)).old
  obtain ⟨M, int, small, gen⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := Y.gauss.mean) (Z := fun y => (perm g (B y)).pow (Fin N)) (R := ⊤) (U := ball 0) (ε := 2 * e)
    (fun y => (perm g (B y)).pow (Fin N)) c b.pow.on (by simp) zero_le_one
    ((Weight.le_const (c := e) _ fun y => by rw [← pow_top, excess_pow, ← (perm g).map_top, Emb.excess_hom_eq]; simpa [p.le, add_comm] using l y).trans_lt (by linarith))
  replace int : move g⁻¹ M ≤ ball 0 := by simpa using (move g⁻¹).mono int
  obtain ⟨f, -, -, -, -, -, all⟩ := exists_basis Unit int.within (by simpa using small) Set.countable_empty (by simp)
  obtain ⟨k, fix, on⟩ := h.exists_on f
  have e : ((perm k).onMap f).act (ball 0) = move k (move g⁻¹ M) := by simp [← all, move_act]
  refine ⟨_, on, by simpa only [e, move_ball] using (move k).mono int, le_of_eq_of_le (Weight.congr _ fun y => ?_) gen⟩
  rw [e, ← gens_move g⁻¹ _ (M ⊔ _), ← gens_move k _ (move g⁻¹ _)]
  simp only [Hom.map_sup, move_sub, move_ball]; simp [-gens_ball, On.fixed (o y) fix]

theorem rk_preimage_le {N} (f : K.Map Unit (Fin N)) (Z : K.Sub Unit) :
    rk (f.preimage (Z.pow _)) ≤ 1 - N * exc ⊤ Z + gens (ball 0) (f.act (ball 0) ⊔ sub (Z.pow _)) :=
  (Generators.rk_preimage_le f _ 0).trans (by rw [← pow_top, excess_pow]; simp [-gens_ball])

theorem rk_Q_pos (p : X.Pack v (σ.div v)) : 0 < rk p.Q := pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) (σ.unit_pos Y).le

theorem thin_sections (W : Far X σ atTop) (b : Fam Y U B) (x : IsExpr X B) (c : U.Countable) (far : Disjoint Y.sites U) (pos : v.Pos) (z : 0 < e) :
    ∀ᶠ ψ in X.G.thin, (Y.gauss.mean fun y => exc (sections Y (σ.div v) B) (𝒦.Z v ψ y ⊔ (B y).pow _)) ≤ e * ψ.area := by
  obtain ⟨p, off, h⟩ := 𝒦.exists_pack pos c
  have on := b.reads.on_sections (D := σ.div v) c b.on
  have := p.sites_eq.ge; have := p.disjoint; have := p.on_φ; have := p.on_Q
  filter_upwards [thin_suits X pos, W.values 𝒦.packs p (M := p.φ.preimage (sections Y _ B)) c (p.sites_eq ▸ far.union_left off.symm) b x
    (Class.HasMap.preimage (On.inl p.on_φ) (by sites)) (fun E => by grw [image_comp, image_le_iff.2 le_rfl]; exact image_le_iff.2 (inf_le_right.trans (iInf_le _ E)))
    _ (mul_pos (rk_Q_pos p) z)] with ψ s k
  refine le_of_mul_le_mul_left ?_ (rk_Q_pos p)
  rw [← mul_assoc, ← Weight.const_mul]
  refine (Weight.mono _ fun y => ?_).trans k
  have := b.on y; have := 𝒦.on v ψ y
  rw [← Generate.excess_inf_pow₂ on (by sites) (by sites)]
  refine (excess_mono₃ ?_ le_rfl).trans (excess_image_le₂ p.φ _ ?_)
  · rw [Lin.Map.image_preimage, show p.φ.range = Y.frame _ ⊓ p.Q.pow _ by simpa using congr(span $p.onto)]
    exact le_inf (inf_le_inf_right _ inf_le_left) inf_le_left
  rw [Lin.Map.image_sup, 𝒦.Z_eq h s, sup_comm]
  refine sup_le_sup (image_le_iff.2 le_rfl) ?_
  simpa using (HodgeMetricFramesVote.image_pow (f := p.φ) (Q := B y) (On.indep p.on_φ (b.on y) (p.sites_eq ▸ far.union_left off.symm))).trans_le inf_le_right

theorem eventually_nearly (W : Far X σ atTop) (pos : u.Pos) (le : u ≤ v) (z : 0 < e) : ∀ᶠ θ in atTop, ∀ f, Y.gauss.Integral (σ.div (v - u)) f → Off Y.sites f →
    (1 - e) * θ ≤ Y.gauss.length 0 θ f → ∀ᶠ ψ in X.G.thin,
      Map.Mostly Y.gauss.mean θ (2 * e * (σ.unit Y * ψ.area)) (fun _ => lat (Y.frame _)) fun y => (Y.act (σ.div u) (σ.div v) f).act (ball 0) ⊔ sub (𝒦.Z v ψ y) := by
  filter_upwards [W.gauss_length_on_thin_fibre 𝒦 pos le z, eventually_gt_atTop 0] with θ fair p f int o long
  have takes : Generate.Takes Y f (σ.div u) (σ.div v) := ⟨by rwa [σ.div_sub (add_sub_cancel u v)], o⟩
  filter_upwards [fair f int o, thin_suits X pos] with ψ k s
  refine ⟨fun y => σ.unit Y * ψ.area - dep θ ((Y.act (σ.div u) (σ.div v) f).act (ball 0)) (sub (𝒦.Z v ψ y)) / θ, by fun_prop, ?_,
    fun y => Generate.nearly_of_dep p (sup_le (lat_le_ball _) takes.ball) ?_⟩
  · rw [Weight.map_sub, mean_const, Weight.div_const, sub_le_comm, le_div_iff₀ p]
    have := mul_nonneg (σ.unit_pos Y).le ψ.area_nonneg
    linear_combination k + mul_le_mul_of_nonneg_left long this
  rw [sup_of_le_left takes.le, span_lat, 𝒦.exc_eq (s.mono le), sub_sub_cancel, mul_div_cancel₀ _ p.ne']

theorem thin_onto (W : Far X σ atTop) (pos : u.Pos) (le : u ≤ v) (z : 0 < e) :
    ∀ᶠ ψ in X.G.thin, (Y.gauss.mean fun y => exc (Y.frame _) ((Y.act (σ.div u) (σ.div v) 1).range ⊔ 𝒦.Z v ψ y)) ≤ e * ψ.area := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt z (2 * σ.unit Y)
  obtain ⟨θ, q, k⟩ := ((eventually_gt_atTop 0).and (eventually_nearly 𝒦 W pos le p)).exists
  have one : Y.gauss.length 0 θ 1 = θ := by simpa [Frames.List.depth] using Y.gauss.depth_one q.le
  filter_upwards [k 1 (Generate.widen .one (by rw [← σ.div_sub (add_sub_cancel u v), sub_nonneg]; exact σ.div_mono le) (by simp [Scales.div])) .one (by nlinarith)] with ψ k
  have := k.excess_span_le_of_mostly
  simp only [Hom.map_sup, span_lat, span_sub, span_act, span_ball] at this
  exact this.trans (by nlinarith [ψ.area_nonneg])

instance : (atTop.curry X.G.thin : Filter (ℝ × Cell X.G)).NeBot := by rw [← frequently_true_iff_neBot, frequently_curry_iff]; simp; infer_instance

variable (X) in
noncomputable def inner : Ultrafilter (ℝ × Cell X.G) := .of (atTop.curry X.G.thin)

theorem inner_of {p : ℝ × Cell X.G → Prop} (h : ∀ᶠ T in atTop, ∀ᶠ ψ in X.G.thin, p (T, ψ)) : ∀ᶠ i in inner X, p i :=
  @Ultrafilter.of_le _ (atTop.curry X.G.thin) _ _ h

attribute [irreducible] inner

theorem inner_thin {p : Cell X.G → Prop} (h : ∀ᶠ ψ in X.G.thin, p ψ) : ∀ᶠ i : ℝ × Cell X.G in inner X, p i.2 := inner_of (.of_forall fun _ => h)

theorem thin_area (c : ℝ) (z : 0 < e) : ∀ᶠ ψ : Cell X.G in X.G.thin, c * ψ.area ≤ e := (Cell.tendsto_area_thin.const_mul c).eventually_le_const (by simpa)

structure Action (p : X.Pack t (σ.div t)) (S : Set Site) where
  far : Far X σ atTop
  compat (ψ y) : p.φ.image (p.R.K (X.pt y) ψ) ≤ 𝒦.Z t ψ y
  subset : p.R.sites ⊆ S
  q : Bop K
  lattice : q.lattice = lat p.Q
  on_q : q.On S ∧ q.On Y.sitesᶜ
  N : ℝ × Cell X.G → ℕ
  ι (i) : K.Map Unit (Fin (N i))
  π (i) : Y.Pt → K.Map (Fin (N i) × Fin (Y.dim (level σ n i.1))) Unit
  on (i) : On S (ι i).graph ∧ ∀ y, On S (π i y).graph
  integral (i) : (ι i).act (ball 0) ≤ ball 0
  kills (i y) : (𝒦.Z (fun _ => i.1) i.2 y).right _ ≤ (π i y).ker
  size (i) : N i * (p.R.unit * i.2.area) ≤ 1
  spans : ∀ e > 0, ∀ᶠ i in inner X, (Y.gauss.mean fun y => gens (ball 0) ((ι i).act (ball 0) ⊔ sub ((p.Z i.2 y).pow _))) ≤ e
  inverse : (Cores.mk (inner X) fun i y => (π i y).comp ((wide _ ((Y.act _ _ 1).comp p.φ)).comp (ι i))) = 1

set_option maxHeartbeats 600000 in
theorem exists_action (W : Far X σ atTop) (pos : t.Pos) : ∃ (p : X.Pack t (σ.div t)) (S : Set Site), S.Countable ∧ Nonempty (Action 𝒦 p S) := by
  obtain ⟨p, -, compat⟩ := 𝒦.exists_pack pos Set.countable_empty
  obtain ⟨q, off, lattice⟩ := Generate.exists_const (lat_le_ball p.Q) Y.countable (lies_lat.2 (On.compl p.on_Q p.disjoint))
  obtain ⟨Q, cQ, oQ⟩ := exists_on (Bop.val q).graph
  obtain ⟨U, -, cU, (room : Room _ _)⟩ := exists_perm_into (p.R.countable.union cQ) Set.countable_empty (by simp)
  obtain ⟨S, -, cS, (room' : Room _ _)⟩ := exists_perm_into cU Set.countable_empty (by simp)
  obtain ⟨g, -, far⟩ := exists_perm_disjoint Set.countable_empty p.R.countable Y.countable (by simp)
  let r := Scales.reader p t
  have sub₁ : p.R.sites ⊆ U := Set.subset_union_left.trans room.subset
  have sub₂ : Y.sites ⊆ U := r.subset.trans sub₁
  let N (ψ : Cell X.G) := ⌊(p.R.unit * ψ.area)⁻¹⌋₊
  have size (ψ) : N ψ * (p.R.unit * ψ.area) ≤ 1 := by
    have := mul_nonneg p.R.unit_pos.le ψ.area_nonneg
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.2 this)) this).trans inv_mul_le_one
  have column (ψ) : ∃ f : K.Map Unit (Fin (N ψ)), On U f.graph ∧ f.act (ball 0) ≤ ball 0 ∧ (X.V.Fits p.R ψ → ψ ≠ 0 →
      (Y.gauss.mean fun y => gens (ball 0) (f.act (ball 0) ⊔ sub ((p.Z ψ y).pow _))) ≤ 2 * ψ.area) := by
    by_cases h : X.V.Fits p.R ψ ∧ ψ ≠ 0; swap; · exact ⟨0, Class.HasMap.zero, by simp, by tauto⟩
    exact (room.exists_column (r.fam_Z h.1 far) (p.R.countable.image g) (fun _ => On.inl (r.on_Z ..)) (N ψ) (Cell.area_pos.2 h.2) fun y => by
      rw [r.excess_top_Z_eq_unit_mul_area h.1]; exact le_add_of_le_of_nonneg (size ψ) ψ.area_nonneg).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2⟩
  choose ι oι int spans using column
  have left (T ψ y) : ∃ π : K.Map (Fin (N ψ) × Fin (Y.dim (level σ n T))) Unit, On S π.graph ∧ (𝒦.Z (fun _ => T) ψ y).right _ ≤ π.ker ∧ ((t ≤ fun _ => T) →
      letI f := (wide _ ((Y.act _ (level σ n T) 1).comp p.φ)).comp (ι ψ); rk (π.comp f - 1).range ≤ rk (f.preimage ((𝒦.Z (fun _ => T) ψ y).right _))) := by
    by_cases l : t ≤ fun _ => T; swap; · exact ⟨0, Class.HasMap.zero, by simp [SetLike.le_def], by tauto⟩
    have o : On Y.sites (Y.act (σ.div t) (level σ n T) 1).graph := by simpa using (Frames.Acts.one (Y := Y.toFrames) (σ.div_mono l)).on (S := ∅) (by simp)
    exact (room'.exists_left (Class.HasMap.comp (on_wide (Class.HasMap.comp (On.mono o sub₂) (On.mono p.on_φ sub₁))) (oι ψ))
      (Class.right _ (On.mono (𝒦.on (fun _ => T) ψ y) sub₂))).imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩
  choose π oπ kills inv using left
  refine ⟨p, S, cS, ⟨W, compat, sub₁.trans room'.subset, q, lattice, ⟨On.mono (On.inr oQ) (room.subset.trans room'.subset), off⟩, (N ·.2), (ι ·.2), fun i => π i.1 i.2,
    fun i => ⟨On.mono (oι _) room'.subset, oπ _ _⟩, (int ·.2), fun _ => kills _ _, (size ·.2), fun e z => ?_, mk_eq (g := 1) fun e z => inner_of ?_⟩⟩
  · exact (inner_thin ((X.thin_fits p.mem).and (Cell.thin_ne_zero.and (thin_area 2 z)))).mono fun i h => (spans _ h.1 h.2.1).trans h.2.2
  filter_upwards [eventually_all.2 fun k => eventually_ge_atTop (t k)] with T (le : t ≤ fun _ => T)
  filter_upwards [X.thin_fits p.mem, Cell.thin_ne_zero, thin_suits X pos, thin_area (p.R.unit + 2) (half_pos z),
    thin_onto 𝒦 W pos le (mul_pos (half_pos z) (σ.unit_pos Y))] with ψ fits ne suits small onto
  have one := Frames.Acts.one (Y := Y.toFrames) (σ.div_mono le)
  refine (Y.gauss.mean.mono (g := fun y => 1 - N ψ * (rk p.Q * (σ.unit Y * ψ.area - exc (Y.frame _) ((Y.act (σ.div t) (level σ n T) 1).range ⊔ 𝒦.Z _ ψ y))) +
    gens (ball 0) ((ι ψ).act (ball 0) ⊔ sub ((p.Z ψ y).pow _))) fun y => (inv T ψ y le).trans ?_).trans ?_
  · have o : On Y.sites (Y.act (σ.div t) (level σ n T) 1).graph := by simpa using one.on (S := ∅) (by simp)
    have e : (wide (Fin (N ψ)) ((Y.act _ (level σ n T) 1).comp p.φ)).preimage ((𝒦.Z _ ψ y).right _) = (((Y.act _ (level σ n T) 1).comp p.φ).preimage (𝒦.Z _ ψ y)).pow _ := by
      ext; simp [wide_apply]
    rw [Lin.Map.preimage_comp, e]
    refine (rk_preimage_le ..).trans (add_le_add (le_of_eq ?_) (gens_anti _ (sup_le_sup_left (sub.mono (pow_mono ?_)) _)))
    · rw [FilledFibreForms.excess_preimage₄, image_comp, show p.φ.image ⊤ = Y.frame _ ⊓ p.Q.pow _ by simpa using congr(span $p.onto),
        image_inf_pow o (Y.on_frame _) (On.compl p.on_Q p.disjoint), one.image_frame,
        Generate.excess_inf_pow₂ (Class.HasMap.image o (Class.top _)) (𝒦.on ..) (On.compl p.on_Q p.disjoint), ← 𝒦.exc_eq (suits.mono le) y,
        excess_of_ge₂ (𝒦.le ..), excess_of_ge₂ (sup_le (one.image_le _) (𝒦.le ..)), ← excess_sup_self₆, excess_of_ge₂ le_sup_right, sub_sub_sub_cancel_left]
    rw [𝒦.Z_eq compat suits, Lin.Map.preimage_comp]
    exact Lin.Map.preimage_mono _ (image_le_iff.1 (𝒦.stable suits (suits.mono le).1 one y))
  have big := (inv_lt_iff_one_lt_mul₀ (mul_pos p.R.unit_pos (Cell.area_pos.2 ne))).1 (Nat.lt_floor_add_one _)
  have := rk_nonneg p.Q; have s := size ψ
  simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, mean_const]
  change 1 < ((N ψ : ℝ) + 1) * _ at big
  generalize hN : (N ψ : ℝ) = m at big s
  have : 0 ≤ m := hN ▸ Nat.cast_nonneg _
  rw [Scales.unit_eq] at big s small
  linear_combination big + small + spans ψ fits ne + m * rk p.Q * onto + e / 2 * s

end SteinbergForms.Canonical.Folding.Cores
