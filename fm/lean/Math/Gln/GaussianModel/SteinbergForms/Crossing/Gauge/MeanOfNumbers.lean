import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.KernelFormula
import Gln.GaussianModel.SteinbergForms.Crossing.Depth.DirectSums

noncomputable section
namespace SteinbergForms.Lifting.Piece
open GaussianFoundations RankTwoForms ValuedField

theorem ext_cut {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {A : Nets κ n} {S : ι → A.Parts} {M N : Piece K S} (φ : M.Hom N) {V}
    (s : M.R.Stable V) (ker : ∀ a, M.V a ⊓ (φ.app a).ker = V a) (onto : ∀ a, (φ.app a).act (lat (M.V a)) = lat (N.V a)) (θ) :
    ((M.adic.lattice s).cut θ).mod.Ext (M.lattice.cut θ).mod (N.lattice.cut θ).mod := by
  have le (a) : lat (V a) ≤ lat (M.V a) := lat_mono (ker a ▸ inf_le_left)
  refine ((Rep.Pair.sends_one (P := (M.adic.lattice s).cut θ) (Q := M.lattice.cut θ) le fun a => twist_le_twist le_rfl (le a)).isShort
    (φ.sends M.lattice N.lattice (fun a => (onto a).le) θ) (fun a => ?_) (fun a => ?_) fun a => (onto a).ge.trans le_sup_left).ext
  · simp only [twist_lat, Lin.Map.preimage_one]; exact inf_le_inf (lat_le_sub _) inf_le_right
  · change _ = lat (M.V a) ⊓ (φ.app a).submodulePreimage (twist |θ| (lat (N.V a)))
    rw [← onto, ← act_twist, preact_act, sup_comm (twist _ _), ← inf_sup_assoc_of_le _ (twist_le _ (abs_nonneg θ)), lat_inf_sub, ker, Lin.Map.image_one]

end SteinbergForms.Lifting.Piece

namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting FilledFibreForms Finset Nets
open SteinbergRankThree (Bop)
open Divisor (hodge)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply apply_diag diag_mem)

variable [SteinbergRankThree.Datum] {n W : ℕ} {K : Lin} [Tensor K] [ValuedField K] {S U : Set Site} {α : Type} [Fintype α]

theorem exists_integral_partition (Q : Partition K α) (s : S.Countable) (o : ∀ i, On Sᶜ (Q i)) : ∃ (c : Bop K) (e : α → Bop K), c.On Sᶜ ∧ Function.Bijective (Bop.val c) ∧
    OrthogonalIdempotents e ∧ ∀ i, (e i).On Sᶜ ∧ ‖e i‖ ≤ 1 ∧ (Bop.val c).image (Bop.val (e i)).range = Q i := by
  classical
  suffices ∃ (c : Bop K) (e : α → Bop K), Function.Bijective (Bop.val c) ∧ OrthogonalIdempotents e ∧ ∀ i, ‖e i‖ ≤ 1 ∧ (Bop.val c).image (Bop.val (e i)).range = Q i by
    obtain ⟨c, e, b, ort, h⟩ := this
    obtain ⟨g, fix, off⟩ := exists_perm_off_family s o fun i : Option α => (Bop.val (i.elim c e)).graph
    exact ⟨g • c, (g • e ·), by simpa [Bop.On] using off none, (perm g).onMap_bijective b, ort.map (MulSemiringAction.toRingHom _ _ g),
      fun i => ⟨by simpa [Bop.On] using off i, by simpa using (h i).1, by simpa [fix] using congrArg (perm g ·) (h i).2⟩⟩
  have k (i) : IsCompl (Q i) (({i}ᶜ : Finset α).sup Q) :=
    ⟨by simpa using Q.disjoint_sup (disjoint_compl_right (a := {i})), by rw [codisjoint_iff, ← sup_insert, insert_compl_self, Q.sup_eq]⟩
  let p (i) := projAlong (k i)
  have ort : OrthogonalIdempotents p := ⟨fun i => DFunLike.ext _ _ fun x => (projAlong_eq_self (k i)).2 (projAlong_mem (k i) x),
    fun i j ne => DFunLike.ext _ _ fun x => (projAlong_eq_zero (k i)).2 (le_sup (f := Q) (by simpa using ne.symm) (projAlong_mem (k j) x))⟩
  have im (i) : (p i).range = Q i := by ext x; exact Lin.Map.mem_image.trans ⟨fun ⟨_, _, e⟩ => e ▸ projAlong_mem .., fun m => ⟨x, Lin.Sub.mem_top, (projAlong_eq_self _).2 m⟩⟩
  have le : univ.sup (fun i => lat (Q i)) ≤ ball 0 := Finset.sup_le fun _ _ => lat_le_ball _
  obtain ⟨a, b, e⟩ := exists_act_lat (A := ⊤) (M := univ.sup fun i => lat (Q i)) (by simp) (by simp)
  rw [lat_top] at e
  let u : (K.Map Unit Unit)ˣ := ⟨a, a.inv b, by ext1; simp, by ext1; simp⟩
  have each (i) : SteinbergRankThree.Divisible 0 (u⁻¹.1 * (p i * u.1)) := by
    suffices (p i).act (a.act (ball 0)) ≤ u.1.act (ball 0) by grw [SteinbergRankThree.Divisible, act_mul, act_mul, this, ← act_mul, u.inv_mul, act_one]
    rw [e, act_le_iff]
    refine Finset.sup_le fun j _ => act_le_iff.1 ?_
    rw [act_congr (b := if i = j then 1 else 0) (by
      rw [span_lat, ← im, Lin.Map.image_le_iff]; intro x _; have := congr($(ort.mul_eq i j) x); split_ifs at this ⊢ with t <;> simpa [sub_eq_zero, t] using this)]
    split_ifs; exacts [(act_one _).trans_le (le_sup (f := fun i => lat (Q i)) (mem_univ j)), by simp]
  have mul (i j) : u⁻¹.1 * (p i * u) * (u⁻¹.1 * (p j * u)) = u⁻¹.1 * (p i * p j * u) := by simp [mul_assoc]
  exact ⟨.mk a ⟨0, e.trans_le le⟩, fun i => .mk _ ⟨0, each i⟩, b,
    ⟨fun i => Bop.ext ((mul i i).trans (by rw [(ort.idem i).eq]; rfl)), fun i j ne => Bop.ext ((mul i j).trans (by simp [ort.ortho ne]))⟩,
    fun i => ⟨by simpa using Bop.norm_le_iff.2 (show SteinbergRankThree.Divisible 0 (Bop.val (.mk _ ⟨0, each i⟩)) from each i), (Lin.Map.image_comp ..).symm.trans
      ((congrArg Lin.Map.range (u.mul_inv_cancel_left _)).trans ((Lin.Map.image_comp ..).trans ((congrArg _ (a.surjective_iff.1 b.2)).trans (im i))))⟩⟩

variable [NeZero n] {Y : Fibre n K} {Z : Y.Pt → Bool} {D E : Divisor n} {c : Bop K}

omit [NeZero n] in
theorem Frames.Acts.act_const_mul {b} (p : Y.Acts D E b) (o : c.On Y.sitesᶜ) : Y.act D E ((fun _ => c) * b) = (diag _ (Bop.val c)).comp (Y.act D E b) := by
  rw [(Frames.Acts.const o).act_mul p, Y.act_const E o, Lin.Map.comp_assoc, p.one_comp]

omit [SteinbergRankThree.Datum] [ValuedField K] in
theorem diag_comm [Complete K] {ι κ : Type} [Finite ι] [Finite κ] {f : K.Map ι κ} {c : K.Map Unit Unit} (i : Indep f.graph c.graph) : f.comp (diag ι c) = (diag κ c).comp f := by
  ext1; exact apply_diag i _

theorem act_diag_lat {ι : Type} [Finite ι] {V : K.Sub ι} (n : ‖c‖ ≤ 1) (e : c * c = c) (l : (diag ι (Bop.val c)).image V ≤ V) :
    (diag ι (Bop.val c)).act (lat V) = lat ((diag ι (Bop.val c)).image V) := by
  refine le_antisymm (le_inf ((act_mono _ (lat_le_sub V)).trans (act_sub ..).le) (by simpa using diag_le_ball (s := 0) (Bop.norm_le_iff.1 (by simpa)) (lat_le_ball V)))
    (le_of_eq_of_le ((act_congr (b := 1) ?_).trans (act_one _)).symm (act_mono _ (lat_mono l)))
  rw [span_lat, Lin.Map.image_le_iff]
  exact fun x _ => by simpa [sub_eq_zero] using congr(diag ι (Bop.val $e) x)

namespace Gauge
variable (G : Gauge Y Z S) (o : c.On S) (off : c.On Y.sitesᶜ)

include o off in
theorem comm_diag (D) {a d s} (m : s ∈ G.A.hom a d) : (diag _ (Bop.val c)).comp ((G.rep D).act a d s) = ((G.rep D).act a d s).comp (diag _ (Bop.val c)) := by
  obtain ⟨f, -, p, k⟩ := G.exists_form m
  obtain ⟨-, h, e⟩ := k D
  rw [e]
  exact diag_comm (On.indep (h.on p) (On.inter o off) (by grind)) |>.symm

abbrev of {b} (p : Y.Acts D E b) (h : ∀ y, (b y).On S) := G.image ⟨D, E, b, p.mem, p.off, h⟩

theorem ranks_const {b} (p : Y.Acts D E b) (h : ∀ y, (b y).On S) (u : c.On U) (l : U ⊆ S) (d : Disjoint Y.sites U) (ob : Off U b) (n : ‖c‖ ≤ 1) (e : c * c = c) {θ} (pos : 0 ≤ θ) :
    ((G.of ((Frames.Acts.const off).mul p) fun y => o.mul (h y)).lattice.cut θ).mod.ranks = c.rank • ((G.of p h).lattice.cut θ).mod.ranks := by
  rw [Rep.Lattice.ranks_cut _ pos, Rep.Lattice.ranks_cut _ pos]
  ext m
  have u : c.On Uᶜᶜ := by rwa [compl_compl]
  have on {D E a} (p : Y.Acts D E a) (o : Off U a) : (On Uᶜ).HasMap (Y.act D E a) := On.mono (p.on o) (Set.union_subset d.subset_compl_right le_rfl)
  set f := blockMap fun i j => (G.rep E).act (m.src i) (m.tgt j) (m.entry i j)
  set V := Lin.Sub.sigma fun i => (G.of p h).V (m.src i)
  have oV : On Uᶜ V := (On Uᶜ).sigma fun _ => (on (.of_mem p.mem p.off) ob).image (On.mono (Y.on_frame _) d.subset_compl_right)
  have of : (On Uᶜ).HasMap f := .sum fun i _ => .sum fun j _ => .comp (.comp (.ofMat _) (let ⟨_, _, o, k⟩ := G.exists_form (m.mem i j); by
    exact (congrArg _ (k E).2.2).mpr (on (k E).2.1 (o.mono l)))) (.ofMat _)
  have w : f.act (lat V) ≤ ball 0 := by
    have := Rep.Lattice.image_le (G.of p h).lattice.stable m
    rw [← sigma_ball]
    exact (act_mono _ (by simpa [lat, V, hom_sigma, ← sigma_ball, SetLike.le_def] using fun _ a b i => ⟨a i, b i⟩)).trans
      (this.trans fun _ k => Lin.Sub.mem_sigma.2 fun i => lat_le_ball _ (Lin.Sub.mem_sigma.1 k i))
  refine .trans (congrArg (len · _) ?_) (len_diag_proj u n e (Lies.act (lies_lat.2 oV) of) w.within)
  rw [← act_comp, ← diag_comm (On.indep_compl of u), act_comp, act_diag_lat n e (Lin.Map.image_le_iff.2 fun _ k => Lin.Map.mem_preimage.2 (diag_mem (On.indep_compl oV u) k))]
  refine congrArg f.act (congrArg lat ?_)
  ext x
  simp only [Lin.Sub.mem_sigma, fun a => Frames.Acts.act_const_mul (Fibre.Arrow.acts ⟨D, E, b, p.mem, p.off, h⟩ a) off, Lin.Map.image_comp, Lin.Map.mem_image (f := diag _ _), V]
  refine ⟨fun k => ?_, fun ⟨y, k, e⟩ i => ⟨_, k i, by ext; simp [← e, diag_apply]⟩⟩
  choose y k e using k
  exact ⟨fun k => y k.1 k.2, k, funext fun k => by simpa [diag_apply] using congrFun (e k.1) k.2⟩

theorem ext_add {a b} (p : Y.Acts D E a) (q : Y.Acts D E b) (h : ∀ y, (a y).On S) (k : ∀ y, (b y).On S) (o : c.On S) (off : c.On Y.sitesᶜ) (n : ‖c‖ ≤ 1) (e : c * c = c)
    {f} (r : Y.Acts D E f) (l : ∀ y, (f y).On S) (sum : f = b + a) (left : (fun _ => c) * f = b) (right : (f * fun _ => c) = b) (θ) :
    ((G.of p h).lattice.cut θ).mod.Ext ((G.of r l).lattice.cut θ).mod ((G.of q k).lattice.cut θ).mod := by
  have shift {f} (r : Y.Acts D E f) (d) : Y.Acts (D + hodge _ d) (E + hodge _ d) f := .of_mem r.mem r.off
  have im (d) : (diag _ (Bop.val c)).image ((G.of r l).V d) = (G.of q k).V d := by dsimp only; rw [← Lin.Map.image_comp, ← (shift r d).act_const_mul off, left]
  have le {x : Bop K} (o : x.On Y.sitesᶜ) {g} (e : (f * fun _ => x) = g) (d X) : (Y.act (D + hodge _ d) (E + hodge _ d) g).image X ≤ (G.of r l).V d := by
    rw [← e, (shift r d).act_mul (.const o), Lin.Map.image_comp]; exact Lin.Map.image_mono _ ((Frames.Acts.const o).image_le _)
  refine Piece.ext_cut (M := G.of r l) (N := G.of q k) ⟨fun _ => diag _ (Bop.val c), fun _ _ _ x m _ => congr($(G.comm_diag o off E m) x), fun d => (im d).le⟩ (G.of p h).stable
    (fun d => le_antisymm (fun x m => ?_) (le_inf (le (x := 1 - c) (.sub .one off) (show f * (1 - fun _ => c) = a by rw [mul_sub, right, sum]; simp) ..) (Lin.Map.image_le_iff.1 ?_)))
    (fun d => im d ▸ act_diag_lat n e ((im d).trans_le (le off right ..))) θ
  · obtain ⟨m, z⟩ := Lin.Sub.mem_inf.1 m
    obtain ⟨y, t, rfl⟩ := Lin.Map.mem_image.1 m
    have := congr($((shift r d).act_const_mul off) y).trans (Lin.Sub.mem_bot.1 ((Lin.Map.mem_preimage (f := diag _ (Bop.val c))).1 z))
    rw [left] at this
    exact Lin.Map.mem_image.2 ⟨y, t, by simp [Fibre.Arrow.map, sum, (shift q d).act_add (shift p d), this]⟩
  · have : (fun _ => c) * a = 0 := by rw [eq_sub_of_add_eq' sum.symm, ← left, mul_sub, ← mul_assoc, show ((fun _ : Y.Pt => c) * fun _ => c) = fun _ => c from funext fun _ => e, sub_self]
    dsimp only; rw [← Lin.Map.image_comp, ← (shift p d).act_const_mul off, this, Frames.act_zero, Lin.Map.image_zero]

end Gauge

namespace Fibre
variable {q : ℕ} [NeZero q]

variable (Y Z q) in
def HasCut : Prop := ∀ S : Set Site, S.Countable → Y.sites ⊆ S → ∃ (G : Gauge Y Z S) (F : Far G.parts q), F.IsLong

omit [NeZero n] in
theorem preimage_mix {Q R : Partition K α} {e a : α → Bop K} {A : α → K.Sub Unit} (o : ∀ i, On Sᶜ (R i)) (oa : ∀ i, (a i).On S) (ort : OrthogonalIdempotents e)
    (range : ∀ i, (Bop.val (e i)).range = R i) (im : ∀ i, (Bop.val c).image (R i) = Q i) (fix : ∀ i, (Bop.val c).preimage (A i) = A i) :
    (Bop.val (c * ∑ i, e i * a i)).preimage (Q.mix A) = R.mix fun i => (Bop.val (a i)).preimage (A i) := by
  classical
  ext x
  obtain ⟨y, m, rfl⟩ := R.exists_sum x
  have k (i j) : Bop.val (a i) (y j) ∈ R j := by simpa using! diag_mem (On.indep_compl (oa i) (o j)).symm (u := y j) (by simpa using m j)
  have each (i j) : Bop.val (e i * a i) (y j) = if i = j then Bop.val (a i) (y j) else 0 := by
    obtain ⟨z, -, h⟩ := Lin.Map.mem_image.1 ((range j).ge (k i j))
    have := congr(Bop.val $(ort.mul_eq i j) z)
    simp only [map_mul, Lin.Map.mul_apply, ← h] at this ⊢
    split_ifs at this ⊢ with t <;> simpa [t] using this
  rw [R.sum_mem_mix m, Lin.Map.mem_preimage, map_mul, Lin.Map.mul_apply, map_sum (Bop.val _) y, map_sum Bop.val]
  simp only [Lin.Map.sum_apply, each, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [map_sum, Q.sum_mem_mix fun i => by simpa using (im i).le (Lin.Map.mem_image.2 ⟨_, k i i, rfl⟩)]
  simp only [← Lin.Map.mem_preimage, fix]

theorem _root_.SteinbergForms.Filling.Gauge.of_sum (G : Gauge Y Z U) {ν} {F : Functional G.sides ν W} (long : F.IsLong) (le : Y.sites ⊆ S) {e : α → Bop K} (ort : OrthogonalIdempotents e)
    (oe : ∀ i, (e i).On Sᶜ) (te : ∀ i, (e i).On U) (ne : ∀ i, ‖e i‖ ≤ 1) {a : α → Y.Pt → Bop K} (p : ∀ i, Y.Acts D E (a i)) (oa : ∀ i y, (a i y).On S) (ta : ∀ i y, (a i y).On U) :
    ∃ (pf : Y.Acts D E (∑ i, (fun _ => e i) * a i)) (tf : _), (∀ U, (G.of pf tf).defect U ≤ ∑ i, (e i).rank * (G.of (p i) (ta i)).defect U) ∧
      |(G.of pf tf).number F - ∑ i, (e i).rank * (G.of (p i) (ta i)).number F| ≤ 3 * W * ∑ i, (e i).rank * (G.of (p i) (ta i)).defect W := by
  classical
  have off (i) : (e i).On Y.sitesᶜ := On.mono (oe i) (Set.compl_subset_compl.2 le)
  have pe (i) := (Frames.Acts.const (off i)).mul (p i)
  have t (i y) : (((fun _ => e i) * a i : Y.Pt → Bop K) y).On U := (te i).mul (ta i y)
  have pf (s : Finset α) : Y.Acts D E (∑ i ∈ s, (fun _ => e i) * a i) := .sum fun i _ => pe i
  have tf (s : Finset α) (y) : ((∑ i ∈ s, (fun _ => e i) * a i : Y.Pt → Bop K) y).On U := by rw [Finset.sum_apply]; exact Bop.On.sum fun i _ => t i y
  have left (s i) : (fun _ => e i) * ∑ j ∈ insert i s, (fun _ => e j) * a j = (fun _ => e i) * a i := by ext1; simp [mul_sum, ← mul_assoc, ort.mul_eq]
  have comm (s : Finset α) (i) : Commute (∑ j ∈ s, (fun _ => e j) * a j) fun _ => e i := Commute.sum_left s _ _ fun j _ => Commute.mul_left
    (funext fun _ => by obtain rfl | z := eq_or_ne i j; exacts [rfl, (ort.ortho z.symm).trans (ort.ortho z).symm]) (Off.commute (fun _ => oe i) (oa j)).symm
  have ext (θ s i) (m : i ∉ s) := G.ext_add (pf s) (pe i) (tf s) (t i) (te i) (off i) (ne i) (ort.idem i) (pf (insert i s)) (tf _) (sum_insert m) (left s i)
    ((comm _ i).eq.trans (left s i)) θ
  have same (θ) (pos : 0 ≤ θ) (i) := G.ranks_const (te i) (off i) (p i) (ta i) (U := Sᶜ ∩ U) (On.inter (oe i) (te i)) Set.inter_subset_right
    (disjoint_compl_right.mono le Set.inter_subset_left) (fun y => On.mono (oa i y) fun _ m k => k.1 m) (ne i) (ort.idem i) pos
  refine ⟨pf _, tf _, ?_⟩
  rw [← (G.of (pf univ) (tf univ)).number_eq]
  exact sum_of_ext (M := fun i => G.of (p i) (ta i)) (r := fun i => (e i).rank) long (G.adic E) (fun s => (G.of (pf s) (tf s)).lattice)
    (by simp [Fibre.Arrow.map]) (fun _ => rk_nonneg _) fun θ pos s i m => ⟨_, ext θ s i m, same θ pos i⟩

variable (Y S) in
def CutsOn (A : Y.Pt → K.Sub Unit) (ε : ℝ) (b : Y.Pt → Bop K) : Prop := ∃ u, Y.CutsOut A ε u b ∧ ∀ y, (b y).On S ∧ (u y).On S ∧ On S (A y)

theorem HasCut.exists_meters (cut : Y.HasCut Z q) (s : S.Countable) (le : Y.sites ⊆ S) {Q : Partition K α} (o : ∀ i, On Sᶜ (Q i)) {a : α → Y.Pt → Bop K} {A : α → _} {ε}
    (p : ∀ i, Y.Acts D E (a i)) (out : ∀ i, Y.CutsOn S (A i) ε (a i)) : ∃ (b : _) (m : Y.ImageMeasurementData Z q D E b) (k : ∀ i, Y.ImageMeasurementData Z q D E (a i)),
    (∃ u, Y.CutsOut (fun y => Q.mix (A · y)) ε u b) ∧ (∀ W, m.defect W ≤ ∑ i, rk (Q i) * (k i).defect W) ∧
      |m.number - ∑ i, rk (Q i) * (k i).number| ≤ 3 * Scheme.Cut.bound n q * ∑ i, rk (Q i) * (k i).defect (Scheme.Cut.bound n q) := by
  choose u out oa ou oA using out
  classical
  obtain ⟨c, e, oc, ⟨inj, -⟩, ort, h⟩ := exists_integral_partition Q s o
  choose oe ne im using h
  obtain ⟨T, t, oT⟩ := exists_on_family fun i : Option α => (Bop.val (i.elim c e)).graph
  obtain ⟨G, F, long⟩ := cut _ (s.union t) (le.trans Set.subset_union_left)
  have off {c : Bop K} (o : c.On Sᶜ) : c.On Y.sitesᶜ := On.mono o (Set.compl_subset_compl.2 le)
  have ta (i y) : (a i y).On (S ∪ T) := On.mono (oa i y) Set.subset_union_left
  have te (i) : (e i).On (S ∪ T) := On.mono (oT i) Set.subset_union_right
  obtain ⟨pf, tf, x⟩ := G.of_sum long le ort oe te ne p oa ta
  have r (i) : (e i).rank = rk (Q i) := im i ▸ (Lin.Map.rk_image_eq _ _ inj).symm
  let R : Partition K α := ⟨fun i => (Bop.val (e i)).range, eq_of_le_of_rk_le le_top ((rk_mono (Q.sup_eq.ge.trans (Finset.sup_le fun i m =>
    (im i).ge.trans (Lin.Map.image_mono _ (le_sup (f := fun i => (Bop.val (e i)).range) m))))).trans (Lin.Map.rk_image_eq _ _ inj).le), (sum_congr rfl fun i _ => r i).trans Q.sum_rk⟩
  have oR : R.In (On Sᶜ) := fun i => Class.HasMap.image (oe i) (On _).top
  have pre {A : α → K.Sub Unit} (o : ∀ i, On S (A i)) (y) := preimage_mix (R := R) oR (ou · y) ort (fun _ => rfl) im fun i => (eq_of_le_of_rk_le
    (fun x m => by simpa using! diag_mem (On.indep_compl (o i) oc) m) ((Lin.Map.rk_image_eq _ _ inj).ge.trans (rk_mono (Lin.Map.image_le_iff.2 le_rfl)))).symm
  have apart {a : Bop K} {A} (o : a.On S) (p : On S A) := oR.off_compl (Class.HasMap.preimage o p)
  have mean {f : α → Y.Pt → ℝ} (l : ∀ i, Y.gauss.mean (f i) ≤ ε) : (Y.gauss.mean fun y => ∑ i, rk (R i) * f i y) ≤ ε := by
    simpa [← sum_mul] using sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (l i) (rk_nonneg (R i))
  have ker {u : Y.Pt → Bop K} : 1 - ε ≤ Y.gauss.rank u ↔ (Y.gauss.mean fun y => rk (Bop.val (u y)).ker) ≤ ε := by
    simp [Frames.List.rank, Bop.rank, fun y => eq_sub_of_add_eq (Lifting.rk_image_add (Bop.val (u y)) ⊤), -tsub_le_iff_right, sub_le_sub_iff_left]
  refine ⟨_, ⟨_, s.union t, pf, tf, G, F, long⟩, fun i => ⟨_, s.union t, p i, ta i, G, F, long⟩, ⟨(fun _ => c) * ∑ i, (fun _ => e i) * u i,
    ⟨Y.mul_mem' (Y.const_mem c) (sum_mem fun i _ => Y.mul_mem (Y.const_mem (e i)) (out i).narrow.mem), ker.2 (.trans (le_of_eq (congrArg _ (funext fun y => ?_)))
      (mean fun i => ker.1 (out i).narrow.rank))⟩, .mul (fun _ => off oc) (.sum fun i _ => .mul (fun _ => off (oe i)) (out i).off),
      .trans (le_of_eq (congrArg _ (funext fun y => ?_))) (mean fun i => (out i).near)⟩, ?_⟩
  · rw [← R.rk_mix fun i => apart (ou i y) (On S).bot, ← pre fun _ => (On S).bot]; simp
  · rw [← R.dist_mix (fun i => apart (ou i y) (oA i y)) fun i => apart (oa i y) (On S).bot, ← pre (oA · y),
      ← preimage_mix (Q := R) (c := 1) oR (oa · y) ort (fun _ => rfl) (by simp) (by simp)]; simp
  · simpa only [ImageMeasurementData.defect, ImageMeasurementData.number, ← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos Y.unit_pos, div_le_div_iff_of_pos_right Y.unit_pos, r] using x

end Fibre
end SteinbergForms.Filling
