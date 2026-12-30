import Gln.GaussianModel.SteinbergForms.Descent.Classes.CommonFramePairing
import Gln.GaussianModel.SteinbergForms.Descent.Classes.FlatConjugates

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Descent.Points
open Nullstellensatz (FlatExt Imitation MatrixExtension)

set_option linter.unusedSectionVars false

variable {Ω K N L M : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  [Tensor K] [Complete K] [IsRich K] [Tensor N] [Complete N] [IsRich N] [Tensor L] [Complete L] [IsRich L] [Tensor M] [Complete M] [IsRich M]
  {j : PartialFieldEmb F.const K} {i : SitedFieldEmbedding K N} {d : SitedFieldEmbedding K L} {f : SitedFieldEmbedding L M} {e : G → ℝ} {v w x : ℝ} {R U V : Set Site} {T T' T'' : Frame Ω G P} {g : G}

variable (j i d f R) in
structure View where
  {E : Lin}
  [tensor : Tensor E]
  [complete : Complete E]
  [rich : IsRich E]
  {base : PartialFieldEmb F.const E}
  σ : Local (i.compPartialFieldEmb j) base Rᶜ
  ρ : SitedFieldEmbedding M E
  agrees : Agrees ((f.comp d).compPartialFieldEmb j) ρ base

namespace View
attribute [instance] tensor complete rich

def point (p : Amalgam i (f.comp d)) : View j i d f R := ⟨(agrees_of_eq j p.comm).local _, p.right, agrees_of_eq j rfl⟩

def module (m : Imitation i d R) : View j i d f R :=
  .mk (base := (f.comp d).compPartialFieldEmb j) ⟨f.compPEmb m.toPartialRankEmbedding, fun c o => congrArg (f ·) (m.const (j.on c o)), fun a b => f.on (by rw [compl_compl]; exact m.on a b)⟩
    (.id M) fun _ _ _ _ => rfl

variable (o : View j i d f R) {Y : Term N F} {Z : Term M F}

abbrev left (Y : Term N F) : Term o.E F := Y.map o.σ.toPartialRankEmbedding
abbrev right (Z : Term M F) : Term o.E F := Z.map (o.agrees.local .univ).toPartialRankEmbedding

theorem valid_left (h : Y.Valid (i.compPartialFieldEmb j) U) (a : Disjoint R U) : (o.left Y).Valid o.base (R ∪ U) := by simpa only [compl_compl] using h.map o.σ a.subset_compl_left

theorem valid_right (h : Z.Valid ((f.comp d).compPartialFieldEmb j) V) : (o.right Z).Valid o.base V := by simpa using h.map (o.agrees.local .univ) V.subset_univ

end View

variable (A : Mod i d) (m : Imitation i d R)

def Additive (φ : View j i d f R → ℝ) : Prop := A.Mean (fun p => φ (.point p)) (φ (.module m))

variable {A m} in
theorem Additive.mul {φ : View j i d f R → ℝ} (h : Additive A m φ) (c : ℝ) : Additive A m (φ · / c) := by
  simpa only [Additive, inv_mul_eq_div] using Mod.Mean.mul c⁻¹ h

variable (bury : ∀ X : N.Sub Unit, On Rᶜ X → A.emb X = Nullstellensatz.MatrixExtension.toMatrixOnSites R (m X)) {Y : Term N F} {Z : Term M F}
include bury

theorem exists_mean {X : N.Sub Unit} {W : M.Sub Unit} (a : On Rᶜ X) (b : On Rᶜ W) : ∃ x ≥ rk (f (m X) ⊓ W), A.Mean (g := f) (fun p => rk (p.left X ⊓ p.right W)) x := by
  convert A.exists_mean f X W using 4
  rw [bury X a, ← Nullstellensatz.MatrixExtension.bury_eq_scalar_of_on_compl b, ← (Nullstellensatz.MatrixExtension.toMatrixOnSites R).rk_eq]; simp [Nullstellensatz.MatrixExtension.toMatrixOnSites, Nullstellensatz.MatrixExtension.map_apply, -Emb.rk_eq]

variable (h : Y.Valid (i.compPartialFieldEmb j) U) (k : Z.Valid ((f.comp d).compPartialFieldEmb j) V) (apart : Disjoint U V) (off : Disjoint R (U ∪ V))
include h k apart off

theorem exists_mean_pairing (r : Root F T Y.cell U) (s : Root F T Z.cell V) (t : Disjoint R T.sites) (g) : ∃ a x, (∀ o : View j i d f R,
    (o.left Y).pairing o.base T g (o.right Z) = a + rk (o.σ.toPartialRankEmbedding (Y.null (i.compPartialFieldEmb j) T) ⊓ o.ρ (Z.null ((f.comp d).compPartialFieldEmb j) (T.translate g⁻¹)))) ∧
      x ≥ rk (f (m (Y.null (i.compPartialFieldEmb j) T)) ⊓ Z.null ((f.comp d).compPartialFieldEmb j) (T.translate g⁻¹)) ∧
      A.Mean (g := f) (fun p => rk (p.left (Y.null (i.compPartialFieldEmb j) T) ⊓ p.right (Z.null ((f.comp d).compPartialFieldEmb j) (T.translate g⁻¹)))) x := by
  obtain ⟨u, v⟩ := Set.disjoint_union_right.1 off
  obtain ⟨a, e⟩ := h.exists_offset k apart r s g
  obtain ⟨x, l⟩ := exists_mean (f := f) A m bury (On.mono (h.on_null r) (u.union_right t).subset_compl_left)
    (On.mono (k.on_null (s.translate g⁻¹)) (v.union_right t).subset_compl_left)
  exact ⟨a, x, fun o => e o.σ o.agrees (off.union_right t).subset_compl_left, l⟩

theorem additive_of_flat (r : Root F T Y.cell U) (s : Root F T Z.cell V) (t : Disjoint R T.sites)
    (flat : ∀ o : View j i d f R, o ∈ insert (.module m) (Set.range .point) → ∀ X : F.Over o.base,
      (X.term (o.left Y)).Flat₂ [] (X.term (o.right Z)) [] (X.tuple T) id (fun _ => 1) id fun _ => g) :
    Additive A m fun o : View j i d f R => (o.left Y).pairing o.base T g (o.right Z) := by
  obtain ⟨u, v⟩ := Set.disjoint_union_right.1 off
  obtain ⟨a, x, e, l, mean⟩ := exists_mean_pairing A m bury h k apart off r s t g
  have c := k.const_D (s.translate g⁻¹)
  have oD := On.mono (k.on_D (M := T.translate g⁻¹)) (v.union_right t).subset_compl_left
  have oY := On.mono (h.on_null r) (u.union_right t).subset_compl_left
  obtain ⟨y, l', mean'⟩ := exists_mean (f := f) A m bury oY (Class.inf _ (On.mono k.on v.subset_compl_left) (((f.comp d).compPartialFieldEmb j).on c oD))
  have sum (o : View j i d f R) (z) := (o.valid_left h u).rk_add (o.valid_right k) (v.union_left apart) ⟨r.mem, r.fits, t.union_left r.off⟩ s
    (flat o z (Classical.arbitrary _))
  have n (o : View j i d f R) : rk (o.σ.toPartialRankEmbedding (Y.null (i.compPartialFieldEmb j) T) ⊓ o.base ((T.translate g⁻¹).D Z.frame Z.cell)) = _ :=
    (o.σ.comm c oD ▸ o.σ.map_inf oY ((i.compPartialFieldEmb j).on c oD) ▸ o.σ.rk_eq (Class.inf _ oY ((i.compPartialFieldEmb j).on c oD)) :)
  simp only [fun o : View j i d f R => h.null_map o.σ r (u.union_right t).subset_compl_left, k.null_map _ (s.translate g⁻¹) (Set.subset_univ _), PartialRankEmbedding.rk_eq _ oY] at sum
  simp only [View.right, Term.map, at'_frame, at'_cell, at'_rel, Agrees.local, n] at sum
  replace sum (o : View j i d f R) (z) := ((congrArg _ congr(rk (_ ⊓ $((o.ρ.map_inf Z.rel _).trans (congrArg _ (o.agrees c)))))).trans (sum o z)).trans
    congr(_ * $(o.ρ.rk_eq Z.rel) + _ * $(o.ρ.rk_eq Z.source))
  have := ((mean.add mean').unique (A.mean_const (rk (Y.null (i.compPartialFieldEmb j) T) * rk Z.rel +
    rk (Y.null (i.compPartialFieldEmb j) T ⊓ i.compPartialFieldEmb j ((T.translate g⁻¹).D Z.frame Z.cell)) * rk Z.source)) fun p => sum (.point p) (.inr ⟨p, rfl⟩)).trans
      (sum (.module m) (.inl rfl)).symm
  obtain rfl := l.antisymm (le_of_add_le_add_right (this.trans_le (add_le_add le_rfl l')))
  simp only [e]; exact (A.mean_const a).add mean

theorem additive_of_hang {Y' Z' : ∀ o : View j i d f R, Term o.E F} {U' V' B g'} (h' : ∀ o, (Y' o).Valid o.base U') (k' : ∀ o, (Z' o).Valid o.base V')
    (a : Disjoint U' V') (u : (U' ∪ V').Countable) (p : Fresh F T w (U' ∪ V')) (q : Fresh F T' x (U' ∪ V' ∪ T.sites)) (n : Fresh F T'' (x + w) (U' ∪ V'))
    (fz : ∀ o, S.Fits T (Z' o).cell) (fy : ∀ o, S.Fits T' (Y' o).cell) (r : Root F B Y.cell U) (s : Root F B Z.cell V) (t : Disjoint R B.sites)
    (eq : ∀ o : View j i d f R, (o.left Y).pairing o.base B g (o.right Z) = (Y' o).pairing o.base T'' g' (Z' o))
    (add : ∀ α, FitsUnitWidthFrames S α → Additive A m fun o => (Y' o).pairing o.base T' g' ((Z' o).hang o.base α p.mem)) :
    Additive A m fun o : View j i d f R => (o.left Y).pairing o.base B g (o.right Z) := by
  obtain ⟨c, y, e, -, mean⟩ := exists_mean_pairing A m bury h k apart off r s t g
  replace mean : A.Mean (fun p => let o : View j i d f R := .point p; (o.left Y).pairing o.base B g (o.right Z)) (c + y) := by
    simp only [e]; exact (A.mean_const c).add mean
  obtain ⟨β, thin, slim⟩ := exists_tendsto_thin_fitsUnitWidthFrames S
  have lim (o) := (h' o).tendsto_pairing (g := g') (k' o) a u p q n (fz o) (fy o) thin (slim · |>.1)
  simp only [← eq, div_eq_inv_mul _ T''.unit] at lim
  have := (mean.mul T''.unit⁻¹).tendsto (c := G.vol (T'.width + T.width + 1)) (fun n => ((add _ (slim n).1).mul T'.unit).mul (T.unit * (β n).area)) (fun n o => ?_)
    fun p => lim (.point p)
  · rwa [mul_left_cancel₀ (inv_ne_zero T''.unit_pos.ne') (tendsto_nhds_unique this (lim (.module m)))] at mean
  have := T'.unit_pos; have pos := mul_pos T.unit_pos (Cell.area_pos.2 (slim n).2)
  refine (abs_of_nonneg (div_nonneg (div_nonneg (exc_nonneg ..) this.le) pos.le)).trans_le ?_
  rw [div_le_iff₀ pos, div_le_iff₀' this, ← mul_assoc]
  refine (((k' _).hang ⟨p.mem, fz _, p.off.mono_left Set.subset_union_right⟩ (p.fits (slim n).1)).pairing_le
    (q.root (slim n).1 (Set.union_subset_union_left _ Set.subset_union_right))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (?_ : G.vol (T'.width + T.width + S.bound • (β n).peak) ≤ _) this.le) pos.le)
  have z (a) : 0 ≤ T'.width a + T.width a + S.bound * (β n).peak a := add_nonneg (add_pos (T'.width_pos a) (T.width_pos a)).le (mul_nonneg S.bound_pos.le (Cell.peak_nonneg _ a))
  exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg (z a) _) fun a _ => pow_le_pow_left₀ (z a) (by simp; linarith [(slim n).1.2 a]) _

omit h k

theorem additive_number {y : Cyc N F} {z : Cyc M F} (p : y.Valid U) (q : z.Valid V) (u : (R ∪ U ∪ V).Countable)
    (b : ∀ o : View j i d f R, o ∈ insert (.module m) (Set.range .point) → (y.at' (o.σ.toPartialRankEmbedding y.rel)).IsBundle o.base v)
    (c : z.IsBundle ((f.comp d).compPartialFieldEmb j) v) : ∃ w, ∀ {T x}, w ≤ x →
      Fresh F T x (R ∪ U ∪ V) → ∀ g, Additive A m fun o : View j i d f R => number o.base (y.at' (o.σ.toPartialRankEmbedding y.rel)) (z.map o.ρ) T g := by
  obtain ⟨w, l, flat⟩ := exists_flat G v
  obtain ⟨one, l⟩ := max_le_iff.1 l
  refine ⟨w + w + w, fun {B x} large n g => .mul ?_ (y.frame.unit * z.frame.unit * B.unit)⟩
  obtain ⟨ru, rv⟩ := Set.disjoint_union_right.1 off
  have ty (o : View j i d f R) := (p.mono ru.subset_compl_left).term_map o.σ
  have tz (o : View j i d f R) : o.right _ = (z.map o.ρ).term o.base := (q.mono V.subset_univ).term_map _
  obtain ⟨x, rfl, big⟩ : ∃ t, t + w + w = x ∧ w ≤ t := ⟨x - w - w, by ring, by linarith⟩
  obtain ⟨T₁, m₁⟩ := exists_fresh F u one
  obtain ⟨T₂, m₂⟩ := exists_fresh F (u.union T₁.countable) one
  obtain ⟨T', n'⟩ := exists_fresh F (u.union T₁.countable) (w := x + w) (by linarith)
  obtain ⟨T, n''⟩ := exists_fresh F ((u.union T₁.countable).union T₂.countable) (one.trans big)
  have ry {T x W V} (n : Fresh F T x W) (k : w ≤ x) (s : V ⊆ W) : Root F T y.cell V := (n.carries (b (.module m) (.inl rfl)) (l.trans k) s :)
  have rz {T x W V} (n : Fresh F T x W) (k : w ≤ x) (s : V ⊆ W) : Root F T z.cell V := n.carries c (l.trans k) s
  have sU : U ⊆ R ∪ U ∪ V := Set.subset_union_right.trans Set.subset_union_left
  have sR : R ⊆ R ∪ U ∪ V := Set.subset_union_left.trans Set.subset_union_left
  have up {A B C : Set Site} (h : A ⊆ B) : A ⊆ B ∪ C := h.trans Set.subset_union_left
  have tr {T x W} (n : Fresh F T x W) (g) : Fresh F (T.translate g) x W := ⟨F.translate_mem n.mem g, n.width, n.off, n.one⟩
  simp only [← ty, ← tz]
  refine additive_of_hang A m bury p.term q.term apart off (·.valid_right q.term) (·.valid_left p.term ru) (rv.union_left apart).symm (Set.union_comm .. ▸ u)
    (m₁.mono (Set.union_comm ..).le) ((tr n' g⁻¹).mono (by rw [Set.union_comm V])) ((tr n g⁻¹).mono (Set.union_comm ..).le) (fun _ => (ry m₁ le_rfl le_rfl).fits)
    (fun _ => (rz (tr n' _) (by linarith) le_rfl).fits) (ry n (by linarith) sU) (rz n (by linarith) Set.subset_union_right) (n.off.mono_left sR)
    (fun _ => Term.pairing_comm) fun α s => ?_
  have hy (o : View j i d f R) := p.term.hang_map (α := α) o.σ (ry m₁ le_rfl sU) (ru.union_right (m₁.off.mono_left sR)).subset_compl_left
  simp only [← Term.pairing_comm, hy]
  have p' := (p.term (j := i.compPartialFieldEmb j)).hang (ry m₁ le_rfl sU) (m₁.fits s)
  have ru' := ru.union_right (m₁.off.mono_left sR); have apart' := apart.union_left (m₁.off.mono_left Set.subset_union_right).symm
  have e : R ∪ (U ∪ T₁.sites) ∪ V = R ∪ U ∪ V ∪ T₁.sites := by ac_rfl
  have r := rz m₂ le_rfl (up Set.subset_union_right)
  refine additive_of_hang A m bury p' q.term apart' (ru'.union_right rv) (·.valid_left p' ru') (·.valid_right q.term) (rv.union_left apart') (e ▸ u.union T₁.countable)
    (m₂.mono e.le) (n''.mono (by rw [e])) (n'.mono e.le) (fun _ => r.fits) (fun _ => n''.fits s) (n'.root s (Set.union_subset_union_left _ sU))
    (rz n' (by linarith) (up Set.subset_union_right)) (n'.off.mono_left (up sR)) (fun _ => rfl) fun β t => ?_
  have hz (o : View j i d f R) := q.term.hang_map (α := β) (o.agrees.local .univ) r (Set.subset_univ _)
  simp only [hz]
  refine additive_of_flat A m bury p' (q.term.hang r (m₂.fits t)) (apart'.union_right (m₂.off.mono_left (Set.union_subset_union_left _ sU)))
    (ru'.union_right (rv.union_right (m₂.off.mono_left (up sR)))) (n''.root s (up (Set.union_subset_union_left _ sU)))
    (n''.root t (Set.union_subset_union_left _ (up Set.subset_union_right))) (n''.off.mono_left (up (up sR))) fun o good X => ?_
  rw [View.left, View.right, ← hy, ← hz, ty, ← View.right, tz]
  exact flat X m₁ m₂ n'' big (b o good) (c.map o.agrees) ((p.mono Set.subset_union_right).at' 
    (by simpa only [compl_compl] using o.σ.on_map (On.mono p.on ru.subset_compl_left) p.on))
    (q.map _) (rv.union_left apart) s t ..

theorem pair_imitation {y : Cyc N F} {z : Cyc M F} (n : Integrable e) (p : y.Valid U) (q : z.Valid V) (u : (R ∪ U ∪ V).Countable) (b : y.IsBundle (i.compPartialFieldEmb j) v)
    (b' : (y.at' (m y.rel)).IsBundle (d.compPartialFieldEmb j) v) (c : z.IsBundle ((f.comp d).compPartialFieldEmb j) v)
    (h : ∀ o : Amalgam i (f.comp d), FlatExt o.right → pair ((o.right.comp (f.comp d)).compPartialFieldEmb j) e (y.map o.left) (z.map o.right) = x) :
    pair ((f.comp d).compPartialFieldEmb j) e ((y.at' (m y.rel)).map f) z = x := by
  replace b' := b'.map (agrees_of_eq j (σ := f) rfl)
  obtain ⟨w, add⟩ := additive_number A m bury apart off p q u (by rintro _ (rfl | ⟨o, rfl⟩); exacts [b', b.map (agrees_of_eq j o.comm)]) c
  obtain ⟨ru, rv⟩ := Set.disjoint_union_right.1 off
  obtain ⟨t⟩ := exists_test F (max (width G v) (max w 1)) u
  let t' := t.mono le_rfl (le_max_left ..)
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨s, a, near⟩ := t'.exists_sum n y q (fun i => c.root (t'.wide i) Set.subset_union_right) (half_pos pos)
  have mean : Additive A m fun o : View j i d f R => ∑ g ∈ s, a g * t'.euler o.base (y.at' (o.σ.toPartialRankEmbedding y.rel)) (z.map o.ρ) g :=
    Mod.Mean.sum s fun g => .mul _ (.sum _ fun k => .mul _ (by
      obtain ⟨x, e⟩ := t.square k
      have l := max_le_iff.1 (le_of_max_le_right (((t.wide k).le 0).trans_eq (congrFun e 0)))
      exact add l.1 ⟨(t.wide k).mem, e, (t.wide k).off, l.2⟩ g))
  have l := mean.abs_le_of_flat (c := x) (ε := ε / 2) fun o flat => by
    rw [← h o flat, (b.map (agrees_of_eq j o.comm)).pair_eq_test (c.map (agrees_of_eq j rfl)) (p.map _) (q.map _) apart
      (t.mono (Set.union_subset_union_left _ Set.subset_union_right) (le_max_left ..))]
    exact (near _ _ (o.right.on q.on)).2
  rw [b'.pair_eq_test c (((p.mono Set.subset_union_right).at' (m.on (On.mono p.on ru.subset_compl_left) p.on)).map f) q (rv.union_left apart) t']
  exact (dist_triangle_right ..).trans ((add_le_add (near _ _ q.on).2 l).trans_eq (add_halves ε))

end SteinbergForms.Cyc
