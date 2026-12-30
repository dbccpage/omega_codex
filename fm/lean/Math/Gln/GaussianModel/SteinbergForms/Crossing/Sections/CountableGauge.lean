import Gln.GaussianModel.SteinbergForms.Crossing.Sections.RelationAbsorption
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.NearlyFilledSubspaces
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Base
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Asymptotics Filling Lifting Piece Finset
open SteinbergRankThree (Bop)
open Filling.Divisor (hodge std)
open Cover.Lengths (probe Reads sections value)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply hasMap_diag)
variable {K : Lin} [Tensor K] {α : Type} [Finite α] {U S T : Set Site} {X : K.Sub Unit}

theorem image_diag {f : K.Map Unit Unit} {V : K.Sub α} (o : On U V) (p : On Uᶜ f.graph) (q : On Uᶜ X) : (diag α f).image (V ⊓ X.pow α) = V ⊓ (f.image X).pow α := by
  have i := On.indep_compl o (Class.inf _ p (Class.comap _ (f := .fst) q))
  have key (g : Mat (Unit ⊕ Unit) Unit) {x} (m : x ∈ V ⊓ ((f.graph ⊓ X.comap .fst).map g).pow α) := Lin.Sub.mem_map.1 ((tens_map i g).le (x := (x ·.1)) (by simpa using m))
  have rel {z} (m : z ∈ f.graph) : f (fun _ => z (.inl ())) = fun _ => z (.inr ()) := f.rel_graph.1 (by rw [Lin.Sub.Rel]; convert m; ext (_ | _) <;> rfl)
  refine le_antisymm (Lin.Map.image_le_iff.2 fun x m => ?_) fun y m => ?_
  · obtain ⟨z, k, e⟩ := key .fst (x := x) ⟨m.1, Lin.Sub.mem_pow.2 fun a => Lin.Sub.mem_map_fst.2 ⟨f fun _ => x a, by simpa using Lin.Sub.mem_pow.1 m.2 a⟩⟩
    obtain rfl : (fun a => z (a, .inl ())) = x := funext fun a => by simpa using congrFun e (a, ())
    have r (a) : f (fun _ => z (a, .inl ())) = fun _ => z (a, .inr ()) := rel ((Lin.Sub.mem_tens.1 k).2 a).1
    exact Lin.Map.mem_preimage.2 ⟨by rw [show diag α f (fun a => z (a, .inl ())) = fun a => z (a, .inr ()) by ext; simp [diag_apply, r]]; exact (Lin.Sub.mem_tens.1 k).1 _,
      Lin.Sub.mem_pow.2 fun a => Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.1 m.2 a, by simp [diag_apply]⟩⟩
  obtain ⟨z, k, e⟩ := key .snd (x := y) (by convert m using 3; ext; simp [Lin.Sub.mem_map_snd, -Lin.Sub.mem_map, and_comm])
  have r (a) : (f fun _ => z (a, .inl ())) = (fun _ => z (a, .inr ())) ∧ (fun _ => z (a, .inl ())) ∈ X :=
    ⟨rel ((Lin.Sub.mem_tens.1 k).2 a).1, by simpa using ((Lin.Sub.mem_tens.1 k).2 a).2⟩
  exact Lin.Map.mem_image.2 ⟨fun a => z (a, .inl ()), ⟨(Lin.Sub.mem_tens.1 k).1 _, Lin.Sub.mem_pow.2 (r · |>.2)⟩, funext fun a => by simpa [diag_apply, r] using congrFun e (a, ())⟩

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} (G : Gauge Y Z S) {D : Filling.Divisor n}
set_option linter.unusedSectionVars false

abbrev smaller (le : Y.sites ⊆ T) (sub : T ⊆ S) : Gauge Y Z T := { G with
  le, germ s := Y.germs_anti sub (G.germ s), mem m := Y.sec_anti sub (G.mem m)
  unit k i := (G.unit k i).imp fun _ h => ⟨h.1, Y.sec_anti sub h.2.1, Y.sec_anti sub h.2.2⟩ }

theorem liesOn (le : Sᶜ ⊆ U) : G.LiesOn U := fun _ _ _ h =>
  have ⟨f, _, off, k⟩ := G.exists_form h
  ⟨f, fun y => (off y).mono le, fun D => (k D).2⟩

theorem defect_frames (pos : 0 ≤ Divisor.deg D) (W) : (G.frames D).defect W = 0 :=
  isLittleO_const_const_iff.1 (regular_frames (l := (atTop : Filter ℕ)) G pos W)

theorem piece_congr {V V'} (s : (G.rep D).Stable V) (t : (G.rep D).Stable V') (e : ∀ a, V a = V' a) : Piece.mk (G.adic D) s = ⟨G.adic D, t⟩ := by
  obtain rfl := funext e; rfl

variable [HasRationals K] (count : Sᶜ.Countable) {F : Far G.parts q} (long : F.IsLong)
include count long

theorem number_top (pos : 0 ≤ Divisor.deg D) (o : On (S \ Y.sites) X) :
    (∀ W, Piece.defect ⟨G.adic D, stable_top G D o⟩ W = 0) ∧ Piece.number ⟨G.adic D, stable_top G D o⟩ F = rk X * (G.frames D).number F := by
  obtain ⟨π, -, h⟩ := Chow.exists_projs (𝒱 := hyperfilter ℕ) (count.union Y.countable) (fun _ => X) fun _ => On.mono o (by grind)
  obtain ⟨p, on, rfl⟩ := h 0
  have off : (π 0).On Y.sitesᶜ := on.mono (by simp)
  obtain ⟨pf, tf, a, b⟩ := G.of_sum (α := Unit) (D := D) (e := fun _ => π 0) (a := 1) long le_rfl (OrthogonalIdempotents.unique.2 p.idem) (fun _ => off)
    (fun _ => on.mono (by simp)) (fun _ => p.deep.trans (by simp)) (fun _ => .one le_rfl) (fun _ _ => .one) fun _ _ => .one
  rw [show G.of pf tf = _ from piece_congr G _ (stable_top G D o) fun a => by
    simp only [Fibre.Arrow.map, Fintype.sum_unique, Pi.one_apply, mul_one, Y.act_const _ off, Lin.Map.image_comp, (Frames.Acts.one le_rfl).image_frame]
    simpa using! image_diag (X := ⊤) (Y.on_frame (D + hodge n a)) off (Class.top _)] at a b
  simp only [Fintype.sum_unique] at a b
  have e (p o) : G.of (D := D) (E := D) (b := (1 : Unit → Y.Pt → Bop K) default) p o = G.frames D := piece_congr G _ _ fun a => (Frames.Acts.one le_rfl).image_frame
  rw [e] at a b
  have z := defect_frames G pos
  exact ⟨fun W => ((a W).trans (by simp [z W])).antisymm (defect_nonneg ..), sub_eq_zero.1 (abs_nonpos_iff.1 (b.trans (by simp [z])))⟩

variable {ι Λ : Type} [Fintype ι] {l : Filter Λ} [Unbounded l] {A : Λ → ι → Y.Pt → K.Sub Unit} {m : Fin 2 → ℝ} (h : Split l (fun _ => Y) A m) (big : n ^ 3 • m ≤ Divisor.deg D)
  (r : ∀ j o, Reads Y (A j o) (value Y (A j o))) (bdd : ∀ o, Bounded (A · o))
include h big r bdd

theorem tendsto_relations' {x} (cut : Y.HasCut Z q) (u : U.Countable) (sub : U ⊆ S) (on : ∀ j o y, On U (A j o y))
    (has : HasNumber l (fun _ => Y) (fun _ => Z) q (total A) D x) : letI N (j) := relations D G (A j) (r j) fun o y => On.mono (on j o y) sub
    Regular (S := fun _ => G.sides) l (fun _ => Y.unit) N ∧ Tendsto (fun j => (N j).number F) l (𝓝 ((G.frames D).number F - Y.unit * x)) := by
  obtain ⟨T, t, -⟩ := Twigs.exists_spares (W := fun _ : Unit => Y.sites ∪ U) (fun _ => Y.countable.union u) Subsingleton.pairwise count
    fun _ => Set.disjoint_compl_left_iff_subset.2 (Set.union_subset G.le sub)
  obtain ⟨le, spare, c, d⟩ := t ()
  rw [Set.union_subset_iff] at le
  exact tendsto_relations (smaller G le.1 (Set.disjoint_compl_left_iff_subset.1 d)) cut h big r bdd c le.2 spare on has long

omit count long [HasRationals K] in
theorem below_relations {B : Λ → _} (s : ∀ j, Reads Y (total (Y := fun _ => Y) A j) (B j)) : Below l (fun _ => Y.unit)
    (fun j => Y.frame D ⊓ (Y.gauss.jet D (D + std n (m + 1))).preimage ((B j).pow _)) fun j => univ.sup fun o => sections Y D (A j o) := by
  obtain ⟨b, acts, ε, u, t, c⟩ := h.exists_presents D
  have den : Denominators (Y := fun _ => Y) l ε u := ⟨t, (c · |>.1.le), (c · |>.2.narrow), (c · |>.2.off)⟩
  have p (j) : Y.Acts (D - ε j • std n 1) D (u j) := .of_mem (c j).2.narrow.mem (c j).2.off
  have k (j) := mul_one (b j) ▸ (acts j).mul (.one (show D - ε j • std n 1 ≤ D by simpa using Divisor.smul_std_le (n := n) (c j).1.le))
  have onto := frame_below (Y := fun _ => Y) t (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.const_sub 1)
    tendsto_const_nhds (c · |>.2.narrow.rank) fun _ => Y.gauss.rank_le_one _) p 0
  replace onto : Below l (fun _ => Y.unit) (fun _ => Y.frame D) fun j => (Y.act _ D (u j)).image (Y.frame (D - ε j • std n 1)) :=
    IsLittleO.congr_left onto fun j => by dsimp only; rw [show hodge n 0 = 0 by simp [hodge, ← Pi.zero_def], add_zero, add_zero]
  have x := Below.below_of_excess_le (u := fun _ => Y.unit) (X := fun j => Y.frame (D - ε j • std n 1) ⊓ _) ((isLittleO_const_iff Y.unit_pos.ne').2
    (mul_zero (Y.dim _ : ℝ) ▸ Tendsto.const_mul _ (Under.of_dist (Y := fun _ => Y) t fun j => (c j).2.near).1)) fun j => excess_ker_act_le_dim_mul_mean (s j) (p j) (k j)
  refine (Below.rfl.inf onto |>.mono (le_inf le_rfl fun _ => inf_le_left) le_rfl).trans
    (((x.trans (.below_of_excess_le (near_kernels h big r bdd den (c · |>.2) p k) fun _ => (excess_le_dist₂ ..).trans (dist_comm ..).le)).image fun j => Y.act _ D (u j)).mono
      (fun j => ?_) fun _ => Lin.Map.image_le_iff.2 inf_le_right)
  exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (Lin.Map.image_inf_preimage ..).ge

end SteinbergForms.Sections
