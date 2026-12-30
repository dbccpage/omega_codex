import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.InjectiveUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedPoleRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.LocalInverses

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over RamanujanBound Matrix Yoneda NearSectionPair
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex

variable {F Ω P ρ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Fintype ρ] [DecidableEq ρ] {B : Ground} {A : B.Tame tripleUltrafilter}
  {a b o u : Deg H} {U : Set Site} {deg : ρ → Deg H} {x e w : Op A.L}

theorem eq_zero_of_onto {k l : ℕ} {p z : Matrix (Fin l) (Fin l) F} {x : Matrix (Fin l) (Fin k) F} (e : p * x = x) (le : Mx.rk p ≤ Mx.rk x) (fix : z * p = z) (null : z * x = 0) : z = 0 := by
  have sum := mass_map (Mx.lin z) (Mx.img p)
  have k : mass (Mx.img x) ≤ mass (Mx.img p ⊓ (Mx.lin z).ker) := mass_mono <| by
    rintro _ ⟨v, rfl⟩; exact ⟨⟨_, (mulVec_mulVec v ..).trans (congrArg (· *ᵥ v) e)⟩, (mulVec_mulVec v z x).trans (by rw [null, zero_mulVec])⟩
  rw [← Mx.img_mul, fix] at sum; simp only [mass_img] at sum k
  exact Mx.rk_eq_zero.1 ((Mx.rk_nonneg _).antisymm' (by linarith))

theorem lies_central (y : Subring.center Y.Ring) {s : I → Y.Ring} : Lies U s → Lies U ((fun _ => y.1) * s)
  | ⟨V, a, b, k⟩ => ⟨V, a, b, fun g f => (smul_mul' ..).trans (congrArg₂ _ (funext fun _ => smul_center g y) (k g f))⟩

def Inner.span (R : Inner Y H A) (U : Set Site) (x : Fin (R.n a) → Op A.L) (b : Deg H) := Submodule.span (Op A.L)ᵐᵒᵖ ((R.act a b · *ᵥ x) '' {s | Joins a b s ∧ Lies Uᶜ s})

theorem spanRank_one (R : Inner Y H A) (x : Fin (R.n a) → Op A.L) : R.spanRank U x (fun _ : Unit => b) (fun _ : Unit => b) 1 = mass (R.span U x b) := by
  let f := LinearMap.funLeft (Op A.L)ᵐᵒᵖ (Op A.L) fun r : Σ _ : Unit, Fin (R.n b) => r.2
  refine .trans (congrArg ENNReal.toReal (congrArg₂ (fun U V : Submodule (Op A.L)ᵐᵒᵖ ((Σ _ : Unit, Fin (R.n b)) → Op A.L) => Rk U V) ?_ (Submodule.map_bot f).symm))
    (congrArg _ (Rk.map_eq (LinearMap.funLeft_injective_of_surjective _ _ (fun r : Σ _ : Unit, Fin (R.n b) => r.2) fun i => ⟨⟨(), i⟩, rfl⟩) ..))
  rw [Inner.span, Submodule.map_span, Set.image_image]
  refine le_antisymm (iSup_le fun p => ?_) (Submodule.span_le.2 ?_)
  swap; · rintro _ ⟨s, m, rfl⟩; exact Submodule.mem_iSup_of_mem (⟨((), s), m⟩ : {p : Unit × _ // Joins a b p.2 ∧ Lies Uᶜ p.2}) ⟨1, by ext; simp [f, mulVec, dotProduct]⟩
  rintro _ ⟨t, rfl⟩
  exact Set.mem_of_eq_of_mem (by ext; simp [f, mulVec, dotProduct]) (Submodule.smul_mem _ (MulOpposite.op (t ())) (Submodule.subset_span (Set.mem_image_of_mem (fun s => f (R.act a b s *ᵥ x)) p.2)))

namespace Inner.Folding
variable {R : Inner Y H A} (G : R.Folding deg)

theorem col_mul_row (i l) : G.col i * G.row l = R.act (deg l) (deg i) ((1 : Matrix ρ ρ _) i l) := Matrix.ext fun a b => congrFun₂ G.VU ⟨i, a⟩ ⟨l, b⟩

theorem tile_eq (i l) (y : Matrix Unit Unit (Op A.L)) : G.tile i l (y () ()) = G.col i * y * G.row l := Matrix.ext fun _ _ => by simp [tile, col, row, mul_apply]

variable {G} in
theorem IsPolar.exists_off {s} (h : G.IsPolar u x s) (pos : 0 ≤ u.1) (c : U.Countable) (off : Lies (R.site '' U)ᶜ x) : ∃ t, G.IsPolar u x t ∧ ∀ i l, Lies Uᶜ (t i l) := by
  obtain ⟨⟨V, sub, few, on⟩, T, count, lies⟩ := And.intro off.exists_countable (exists_lies fun i l => s i l)
  obtain ⟨g, fix, far⟩ := GaussianFoundations.exists_copy (few.preimage R.site.injective) (count.mono Set.sdiff_subset) c (Set.disjoint_sdiff_right (t := T))
  have rows (t) (m : t ∈ B.rows) := g.viaEmbedding_apply_of_notMem R.site t (R.range_site ▸ not_not.2 m)
  have same : g.viaEmbedding R.site • x = x := on.fixed fun t m => (em (t ∈ B.rows)).elim (rows t) fun n => by
    obtain ⟨t, rfl⟩ := R.range_site.ge n; rw [g.viaEmbedding_apply, fix t m]
  refine ⟨of (g • s · ·), fun i l => ⟨(h i l).1.smul g, ?_⟩, fun i l => (((lies.apply i).apply l).image g).mono (Set.image_subset_iff.2 fun t m k => (em (R.site t ∈ V)).elim
    (fun v => sub v ⟨t, Set.mem_of_eq_of_mem (fix t v).symm k, rfl⟩) fun n => by
      have i : g t ∈ g '' (T \ R.site ⁻¹' V) := ⟨t, ⟨m, n⟩, rfl⟩
      exact far.notMem_of_mem_right i k)⟩
  have one := R.smul (s := 1) (a := deg i) (b := deg i + u) ⟨G.isConvex i, (h i l).1.2, fun _ => Y.all.one (by simpa)⟩ rows (g.viaEmbedding_apply _)
  obtain ⟨p, q⟩ := Prod.ext_iff.1 (G.lies.fixed rows)
  rw [smul_one] at one; rw [of_apply, R.smul (h i l).1 rows (g.viaEmbedding_apply _), ← (h i l).2]
  refine Matrix.ext fun a b => .symm ?_
  change g.viaEmbedding R.site • ∑ c, R.act (deg i) (deg i + u) 1 a c * G.tile i l x c b = ∑ c, R.act (deg i) (deg i + u) 1 a c * G.tile i l x c b
  refine Finset.smul_sum.trans (Finset.sum_congr rfl fun c _ => ?_)
  simp only [tile, AddMonoidHom.mk'_apply, of_apply, smul_mul', same]
  exact congrArg₂ _ (congrFun₂ one a c).symm (congrArg₂ (· * x * ·) (congrFun₂ q _ _) (congrFun₂ p _ _))

theorem exists_polar {i l s} (cv : Cvx u.1) (one : Joins (Y := Y) (deg i) (deg i + u) 1) {W : Matrix (Fin (R.n (deg i))) (Fin (R.n (deg i + u))) (Op A.L)}
    (left : W * R.act (deg i) (deg i + u) 1 = R.act _ _ 1) (right : R.act (deg i) (deg i + u) 1 * W = R.act _ _ 1) (j : Joins (deg l) (deg i + u) s) (off : Lies Uᶜ s) :
    letI x := (G.row i * (R.act (deg i) (deg i) 1 * W * R.act (deg l) (deg i + u) s) * G.col l) () (); Lies (R.site '' U)ᶜ x ∧ ∃ t, G.IsPolar u x t := by
  have zero {a b : Deg H} (p : Cvx a.1) (q : Cvx b.1) : R.act a b 0 = 0 := R.null (s := 0) ⟨p, q, fun _ => zero_mem _⟩ Y.seq.map_zero
  obtain ⟨ξ, eq⟩ : ∃ ξ, R.act (deg i) (deg i) 1 * W * R.act (deg l) (deg i + u) s = ξ := ⟨_, rfl⟩
  have val : R.act (deg i) (deg i + u) 1 * ξ = R.act _ _ s := by rw [← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.mul (.one one.1) one, one_mul, right, R.mul j (.one j.2), one_mul]
  have fix : R.act (deg i) (deg i) 1 * ξ = ξ := by rw [← eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.mul (.one one.1) (.one one.1), one_mul]
  obtain ⟨V, sub, few, on⟩ := off.exists_countable
  rw [eq]
  refine ⟨⟨B.rows ∪ R.site '' V, Set.union_subset (fun t m ⟨v, _, e⟩ => R.range_site.le ⟨v, e⟩ m) ((Set.image_mono sub).trans (Set.image_compl_subset R.site.injective)),
    (B.countable.mono Set.subset_union_left).union (few.image _), fun g f => ?_⟩, single i l s, fun p q => ?_⟩
  · let γ := MulSemiringAction.toRingHom 𝔖 (Op A.L) g
    have act {a b t} (j : Joins a b t) (o : Lies V t) : (R.act a b t).map γ = R.act a b t := (R.lies j o).fixed f
    obtain ⟨p, q⟩ := Prod.ext_iff.1 ((G.lies.mono Set.subset_union_left).fixed f)
    have same : ξ.map γ = ξ := by
      have k := congrArg (W * Matrix.map · γ) val
      rw [Matrix.map_mul, act j on, act one (.of_fixed smul_one), ← val, ← Matrix.mul_assoc, ← Matrix.mul_assoc, left, fix] at k
      rwa [← act (.one one.1) (.of_fixed smul_one), ← Matrix.map_mul, fix] at k
    refine congrFun₂ (show (G.row i * ξ * G.col l).map γ = _ from ?_) () ()
    rw [Matrix.map_mul, Matrix.map_mul, same]; exact congrArg₂ (fun x y => submatrix x id (Sigma.mk i) * ξ * submatrix y (Sigma.mk l) id) p q
  have high : Cvx (deg p + u).1 := (G.isConvex p).add cv
  rw [tile_eq, show G.col p * (G.row i * ξ * G.col l) * G.row q = G.col p * G.row i * ξ * (G.col l * G.row q) by simp only [Matrix.mul_assoc], col_mul_row, col_mul_row]
  by_cases k : i = p ∧ l = q
  · obtain ⟨rfl, rfl⟩ := k
    rw [single_apply_same, one_apply_eq, one_apply_eq, fix, ← Matrix.mul_assoc, val, R.mul (.one j.1) j, _root_.mul_one]; exact ⟨j, rfl⟩
  rw [single_apply_of_ne (h := k), zero (G.isConvex q) high]
  refine ⟨⟨G.isConvex q, high, fun _ => zero_mem _⟩, ?_⟩
  obtain k | k := not_and_or.1 k <;> simp [one_apply, k, Ne.symm k, zero (G.isConvex _) (G.isConvex _)]

end Inner.Folding

namespace Yoneda.Sites
variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A} {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {k : Deg H → ℕ}
  (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (k a))

local notation "𝐞" => emb (Up (Over.C Y)) (Up F)

theorem Iic_mem_nhds_prod {t : ℝ} (p : 0 < t) : Set.Iic (t, t) ∈ 𝓝 (0 : ℝ × ℝ) := prod_mem_nhds (Iic_mem_nhds p) (Iic_mem_nhds p)

theorem rk_act_eq {s} (j : Joins a b s) : Mx.rk ((inner R).act a b s) = Mx.rk (sec (R a j.1).1 (R b j.2).1 (QuaternionForms.move T.free s)) := by
  rw [← rk_hom A.ι, ι_act R j, Mx.rk_map N.norm_Φ, Row.mat]
  refine ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)).antisymm (le_trans (congrArg Mx.rk ?_).le
    ((Mx.rk_mul_le_left _ ((R a j.1).U.map 𝐞)).trans (Mx.rk_mul_le_right ((R b j.2).V.map 𝐞) _)))
  simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, Row.inv, Row.inv, sec_eq _ _ (j.isFree T o), one_mat, mat_one]

theorem right_inverse (j : Joins (Y := Y) a (a + T.deg 1) 1) {V : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n (a + T.deg 1))) (Op A.L)} (e : V * (inner R).act a (a + T.deg 1) 1 = (inner R).act a a 1) :
    (inner R).act a (a + T.deg 1) 1 * (V * (inner R).act (a + T.deg 1) (a + T.deg 1) 1) = (inner R).act _ _ 1 := by
  have t := (((R a j.1).generates.tendsto_dim (R a j.1).1.1).comp (tendsto_add_atTop_nat 1)).mul (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).pow 2)
  have same := tendsto_nhds_unique_of_eventuallyEq ((R _ j.2).generates.tendsto_dim (R _ j.2).1.1) t <| (eventually_gt_atTop 0).mono fun n p => by
    dsimp only [Function.comp]; rw [add_assoc (a + _), add_add_add_comm, ← map_add, show 1 + ((n : ℝ), (n : ℝ)) = (((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ)) by ext <;> simp [add_comm]]
    generalize dim M _ = x; push_cast; field_simp
  have le := (congrArg Mx.rk e).ge.trans (Mx.rk_mul_le_right ..)
  have rank {b : Deg H} (c : Cvx b.1) : Mx.rk ((inner R).act b b 1) = Mx.rk (R b c).P := by rw [rk_act_eq R (.one c), move_one, sec_one, rk_hom]
  have fix := ((inner R).mul j (.one j.2)).trans (congrArg _ (one_mul _))
  refine sub_eq_zero.1 (eq_zero_of_onto fix (by rw [rank j.2, same, ← rank j.1]; simpa using le) ?_ ?_)
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, (inner R).mul (.one j.2) (.one j.2), one_mul]
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, fix, e, (inner R).mul (.one j.1) j, one_mul, sub_self]

variable (T u) in
def _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Bears : Prop := ∃ W v, Cvx W ∧ W + u.1 ≤ (T.deg v).1

def basePoles (c : B.Cell tripleUltrafilter) : (inner R).Poles N.splits where
  Mem u y := (poles c R).Mem u y ∧ T.Bears u
  one := ⟨Inner.Poles.one _, 0, 0, .zero, by simp⟩
  mul := fun ⟨x, W, v, c, l⟩ ⟨y, W', v', c', k⟩ => ⟨Inner.Poles.mul _ x y, W + W', v + v', c.add c', by simpa [add_add_add_comm W] using add_le_add l k⟩
  isConvex x := Inner.Poles.isConvex _ x.1
  sec x := Inner.Poles.sec _ x.1
  inv x := Inner.Poles.inv _ x.1

structure IsSpanning (N : Sites T A) (W : Plane S φ T.reserved) (M : Y.Mod H) (o : Deg H) : Prop where
  pencils : W.HasPencils
  clears : T.Clears
  legs : T.HasLegs
  outer {U : Set Site} {z : Up F} : U.Countable → Lies (T.free '' Uᶜ) z → Lies (N.site '' Uᶜ) (N.Φ z)
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M
  liftingCondition : IsFed M
  finite (a : Deg H) : Module.Finite Y.Cᵐᵒᵖ (M.obj a)
  base : Cvx (o - T.deg 1).1

namespace IsSpanning
variable (h : IsSpanning N W M o)
include h

theorem exists_left {m : ℕ} {y : Subring.center Y.Ring} (j : Joins a b fun _ => y.1) (unit : IsUnit y.1) (e : a + T.deg (m, m) = b) :
    ∃ w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n b)) (Op A.L), w * (inner R).act a b (fun _ => y) = (inner R).act a a 1 := by
  have := h.finite
  have fix (g : 𝔖) : g • (fun _ : I => y.1) = fun _ => y.1 := funext fun _ => smul_center g y
  obtain ⟨w, eq⟩ := h.legs.exists_left W h.clears h.thick h.liftingCondition (add_sub_assoc a o _ ▸ j.1.add h.base) (R a j.1).generates (R a j.1).1 (R b j.2).1 (R := T.room Set.countable_empty)
    ⟨by simpa using j.3, .of_fixed fix, steady_mem (by simpa using j.3 0)⟩ unit (m := m) (by rw [← e, add_right_comm])
  refine exists_retraction (((inner R).mul (.one j.1) j).trans (congrArg _ (_root_.mul_one _))) ?_
  rw [rk_act_eq R j, rk_act_eq R (.one j.1), move_one, sec_one, (exists_move_eq T.free _).choose_spec, fix, ← eq]; exact Mx.rk_mul_le_right ..

theorem injects : Injects R := fun _ c => h.exists_left R (m := 1) (y := 1) (joins_one Y c (c.add (T.isConvex zero_le_one)) (le_add_of_nonneg_right (T.nonneg zero_le_one))) isUnit_one (by simp [Prod.one_eq_mk])

set_option maxHeartbeats 800000 in
theorem spanRank_le (row : Cvx a.1) (above : T.Above a b) (count : U.Countable) {x : Fin ((inner R).n a) → Op A.L} (on : Lies (B.rows ∪ N.site '' U) x) {v} (p : 0 ≤ v) :
    (inner R).spanRank U x (fun _ : Unit => b + T.deg v) (fun _ : Unit => b + T.deg v) 1 ≤ (inner R).spanRank U x (fun _ : Unit => b) (fun _ : Unit => b) 1 := by
  have one (b : Deg H) : (T.room count).Fresh b b (QuaternionForms.move T.free 1) := by rw [move_one]; exact Room.fresh_one le_rfl (by simp)
  have val {b} (k : T.Above a b) := mass_hull (R := R) N.Φ (Φ := .id _) (fun _ => rfl) row (x := x) (z := ((R a row).V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ x)) rfl count (f := 1)
    (fun _ : Unit => k) (fun _ : Unit => k.isConvex) fun _ _ => one _
  have cv {b} (k : T.Above a b) : Cvx b.1 := sub_add_cancel b a ▸ k.isConvex.add row
  have t : Tendsto (fun δ : ℝ => ((d + 1 : ℝ) ^ 2 + 2) • (δ, δ)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨m, room⟩ := ((t.comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually above).exists
  obtain ⟨f, s⟩ := h.pencils (t := 1 / (m + 1)) (by positivity)
  have keeps (z) (off : Lies (T.room count).Uᶜ z) (i) : Commute ((((R a row).V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ x)) i) (N.Φ z) := .sum_left .univ _ _ fun j _ =>
    (((OpHom.lies_iff 𝐞).2 ((R a row).lies i j).2.1 |>.apart off (disjoint_compl_right.mono_left (T.room count).le)).commute.map N.Φ).mul_left
      ((A.ι.lies_iff.2 (on.apply j)).apart (h.outer count (off.mono (compl_compl _).le)) (.union_left
        (disjoint_compl_right.mono_right ((Set.image_subset_range ..).trans N.range_site.le)) (Set.disjoint_image_of_injective N.site.injective disjoint_compl_right))).commute
  rw [← val above, ← val (above.add p)]
  generalize ((R a row).V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ x) = z at keeps
  have key := Room.hull_le' (ψ := N.Φ) (A := (R a row).1) (Z := Mx.img (replicateCol Unit (z ·.2))) (fun _ : Unit => (R b (cv above)).1) W h.clears (fun _ (_ : Unit) => one _) (by positivity)
    ⟨f.splits count, s.splits count⟩ (fun _ => by rw [add_sub_add_right_eq_sub]; push_cast; exact room) (fun _ => by rw [add_sub_add_right_eq_sub]; exact above.isConvex)
    (by rintro y off _ ⟨t, rfl⟩; exact ⟨N.Φ y • t, funext fun r => by simpa [mulVec, dotProduct] using (keeps y off r.2).left_comm _⟩)
    (fun w p _ => by rw [add_right_comm]; exact ⟨(R _ (cv (above.add p))).generates, _, ⟨(R _ (cv (above.add p))).1⟩⟩) p (funext fun _ => add_right_comm ..) (funext fun _ => add_right_comm ..)
    (fun _ => (R _ (cv (above.add p))).1) fun _ _ => one _
  exact key

set_option maxHeartbeats 800000 in
theorem kills (row : Cvx a.1) (above : T.Above a b) (count : U.Countable) {x : Fin ((inner R).n a) → Op A.L} (on : Lies (B.rows ∪ N.site '' U) x) {Λ : Matrix Unit (Fin ((inner R).n b)) (Op A.L)}
    (null : ∀ s, Joins a b s → Lies Uᶜ s → Λ *ᵥ (inner R).act a b s *ᵥ x = 0) {m : ℕ} {y : Subring.center Y.Ring} (j : Joins b (b + T.deg (m, m)) fun _ => y.1) (unit : IsUnit y.1) {s v}
    (joins : Joins a (b + T.deg (m, m)) s) (off : Lies Uᶜ s) (e : (inner R).act b _ (fun _ => y) *ᵥ v = (inner R).act a (b + T.deg (m, m)) s *ᵥ x) : Λ *ᵥ (inner R).act b b 1 *ᵥ v = 0 := by
  obtain ⟨w, left⟩ := h.exists_left R j unit rfl
  have le := h.spanRank_le R row above count on (v := (m, m)) (and_self_iff.2 m.cast_nonneg)
  rw [spanRank_one, spanRank_one] at le
  have sub : (inner R).span U x b ≤ ((inner R).span U x _).map (Mx.lin w) := Submodule.span_le.2 fun _ ⟨s, ⟨k, off⟩, e⟩ => ⟨_, Submodule.subset_span
    ⟨_, ⟨j.mul k, lies_central y off⟩, rfl⟩,
    (mulVec_mulVec x w ((inner R).act a _ ((fun _ => y.1) * s))).trans (by rw [← (inner R).mul k j, ← Matrix.mul_assoc, left, (inner R).mul k (.one k.2), one_mul]; exact e)⟩
  have zero : (inner R).span U x b ≤ (Mx.lin Λ).ker := Submodule.span_le.2 fun _ ⟨s, k, e⟩ => e ▸ null s k.1 k.2
  rw [← left, ← mulVec_mulVec, e]
  refine eq_of_mass (F := Op A.L) fun ε p => (mass_mono (Y := (((inner R).span U x _).map (Mx.lin w)).map (Mx.lin Λ))
    ((Submodule.span_singleton_le_iff_mem ..).2 ⟨_, ⟨_, Submodule.subset_span ⟨s, ⟨joins, off⟩, rfl⟩, rfl⟩, (sub_zero _).symm⟩)).trans ?_
  refine (Products.relLength_map_left _ _ ⊥).trans_le ((Products.relLength_mono₂ le_rfl zero).trans ((mass_sub sub).ge.trans ?_))
  linarith [le_of_add_le_of_nonneg_left (mass_map (Mx.lin w) ((inner R).span U x _)).le ENNReal.toReal_nonneg]

set_option maxHeartbeats 800000 in
theorem mul_eq_zero (G : (inner R).Folding deg) (count : U.Countable) (on : Lies (B.rows ∪ N.site '' U) w) (all : ∀ x s, G.IsPolar (T.deg 1) x s → Lies (N.site '' U)ᶜ x → e * x * w = 0)
    (pos : 0 ≤ u.1) (bears : T.Bears u) (down : ∀ i l, Cvx (deg i - deg l).1 ∨ ∀ s, Joins (deg l) (deg i + u) s → Y.seq s = 0) {s} (polar : G.IsPolar u x s) (off : Lies (N.site '' U)ᶜ x) :
    e * x * w = 0 := by
  obtain ⟨⟨s, polar, off⟩, D, v, c, le⟩ := And.intro (polar.exists_off pos count off) bears
  obtain ⟨⟨y, mem, unit⟩, m, big⟩ := And.intro (Y.exists_central c) (tendsto_square.eventually_ge_atTop v).exists
  replace le := le.trans (T.mono big)
  suffices ∀ i l, e * (G.row i *ᵥ G.tile i l x *ᵥ G.col l *ᵥ fun _ => w) () = 0 by
    rw [show x = 1 * x * 1 by simp, ← G.sum_tiles]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => Finset.sum_comm.trans (.trans ?_ (this i l)))
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc, Inner.Folding.tile, Inner.Folding.row, Inner.Folding.col]
  intro i l
  have one := G.joins_pole (T.isConvex zero_le_one) (T.nonneg zero_le_one) i
  have top : Cvx (deg i + T.deg 1 + T.deg (m, m)).1 := one.2.add (T.isConvex (and_self_iff.2 m.cast_nonneg))
  have j : Joins (deg i + T.deg 1) _ fun _ => y.1 := ⟨one.2, top, fun _ => Y.sec_le (by simpa using (le_add_of_nonneg_right pos).trans le) mem⟩
  have j' : Joins (deg i + u) _ fun _ => y.1 := ⟨(polar i l).1.2, top, fun _ => Y.sec_le (fun p => by
    have x := le p; have y := T.nonneg zero_le_one p; simp at x y ⊢; linarith) mem⟩
  have val : (inner R).act _ _ (fun _ => y) * ((inner R).act (deg i) (deg i + T.deg 1) 1 * G.tile i l x) = (inner R).act _ (deg i + T.deg 1 + T.deg (m, m)) ((fun _ => y.1) * s i l) := by
    rw [← (inner R).mul (polar i l).1 j', ← (polar i l).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (inner R).mul one j, (inner R).mul (joins_one Y one.1 j'.1 (le_add_of_nonneg_right pos)) j']
  obtain ⟨V, left⟩ := h.injects R _ one.1
  suffices k : (e • G.row i * ((inner R).act (deg i) (deg i) 1 * V)) *ᵥ (inner R).act (deg i + T.deg 1) (deg i + T.deg 1) 1 *ᵥ
      ((inner R).act (deg i) (deg i + T.deg 1) 1 * G.tile i l x) *ᵥ (G.col l *ᵥ fun _ => w) = 0 by
    have fix := G.one_tile x i l
    rw [mulVec_mulVec _ ((inner R).act (deg i + T.deg 1) (deg i + T.deg 1) 1), ← Matrix.mul_assoc ((inner R).act (deg i + T.deg 1) (deg i + T.deg 1) 1),
      (inner R).mul one (.one one.2), one_mul, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, left, fix, fix, ← mulVec_mulVec, smul_mulVec] at k
    exact congrFun k ()
  obtain up | null := down i l
  · refine h.kills R (x := G.col l *ᵥ fun _ => w) (G.isConvex l) (Filter.mem_of_superset (Iic_mem_nhds_prod one_pos) fun v k => by
      rw [Set.mem_ofPred, add_sub_right_comm, add_sub_assoc, ← map_sub]; exact up.add (T.isConvex (sub_nonneg.2 k))) count
      (lies_pi.2 fun r => (lying _ _).sum_mem (t := .univ) fun _ _ => (lying _ _).mul_mem ((((lies_prod.1 G.lies).2.apply _).apply _).mono Set.subset_union_left) on) (fun t k far => funext fun _ => ?_) j unit
      (j'.mul (polar i l).1) (lies_central y (off i l)) (by rw [mulVec_mulVec, val])
    obtain ⟨far, _, polar⟩ := G.exists_polar (T.isConvex zero_le_one) one (W := V * (inner R).act _ _ 1) (by rw [Matrix.mul_assoc, (inner R).mul one (.one one.2), one_mul, left])
      (right_inverse R one left) k far
    refine .trans ?_ (all _ _ polar far)
    rw [Matrix.mul_assoc _ (V * _), Matrix.mul_assoc V, (inner R).mul k (.one k.2), one_mul, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]; rw [mulVec, dotProduct, Fintype.sum_unique]; rfl
  obtain ⟨w, k⟩ := h.exists_left R j unit rfl
  rw [mulVec_mulVec _ ((inner R).act (deg i + T.deg 1) (deg i + T.deg 1) 1), ← k, Matrix.mul_assoc w, val, (inner R).null (j'.mul (polar i l).1) (by rw [RingHom.map_mul, null _ (polar i l).1, mul_zero])]; simp

end FormsAsCovers.Summit.Prime.Yoneda.Sites.IsSpanning
