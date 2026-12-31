import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.SheafCellProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.UniformModulus

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Weak (ample isConvex_of_ample)

local notation "I" => ℕ × ℕ × ℕ

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
open FormsAsCovers.Tuples
variable {L : Lin} [Tensor L] [Complete L] [Products L]

def homology (d : Op L) (A B : L.Sub Unit) : ℝ := exc (B ⊓ pre d A) (A ⊔ Tuples.img d B)

theorem homology_eq {d : Op L} {A B : L.Sub Unit} (sq : d * d = 0) (le : A ≤ B) (a : Tuples.img d A ≤ A) (b : Tuples.img d B ≤ B) : homology d A B = Labels.irregularity d A B := by
  have z : Tuples.img d (Tuples.img d B) ≤ A := by rw [← Tuples.img_mul, sq]; simp
  rw [homology, excess_of_ge₂ (sup_le (le_inf le (Tuples.img_le_iff.1 a)) (le_inf b (Tuples.img_le_iff.1 z))), Labels.irregularity]
  have x : exc (Tuples.img d B) A = exc B (pre d A) := Stable.exc_img_eq_exc_pre ..
  linarith [excess_eq_rank_sub_rank_inf₂ B (pre d A), show exc (Tuples.img d B) A = rk (A ⊔ Tuples.img d B) - rk A by rw [sup_comm]; rfl]

theorem exists_homology (d e f : Op L) : ∃ r : Op L, ‖r‖ ≤ homology d e.range f.range ∧
    ∀ (φ : Op L →+* Op L) x, φ e ∣ φ (d * f) * x → ∃ u v, φ f * x = φ e * u + φ (d * f) * v + φ r * x := by
  have reg (x : Op L) : ∃ y, x * y * x = x := let ⟨y, k, _⟩ := Mx.regular (.of fun _ _ : Unit => x); ⟨y () (), by simpa [mul_apply] using congrFun₂ k () ()⟩
  have sub (x y : Op L) : (x * y).range ≤ x.range := img_range.ge.trans img_le_range
  have ker {x y : Op L} (z : x * y = 0) : y.range ≤ x.ker := excess_eq_zero₂.1 (by rw [← Tuples.rk_img, img_range, z]; simp)
  obtain ⟨a, p⟩ := reg e
  obtain ⟨b, q⟩ := reg ((1 - e * a) * (d * f))
  have z : (1 - e * a) * e = 0 := by rw [one_sub_mul, p, sub_self]
  generalize hw : (1 - e * a) * (d * f) = w at q
  refine ⟨(1 - w * b) * (1 - e * a) * (f * (1 - b * w)), ?_, fun φ x ⟨t, k⟩ => ⟨φ (a * f - a * (d * f) * b * (1 - e * a) * f) * x, φ (b * (1 - e * a) * f) * x, ?_⟩⟩
  · rw [← Op.rk_range, ← img_range, Tuples.rk_img]
    refine excess_mono₃ ?_ (sup_le ?_ ?_)
    · refine le_inf (sub ..) (Tuples.img_le_iff.1 ?_)
      rw [img_range, show d * (f * (1 - b * w)) = e * (a * (d * f) * (1 - b * w)) by linear_combination (norm := noncomm_ring) hw * (1 - b * w) - q]; exact sub ..
    · exact ker (by rw [mul_assoc, z, mul_zero])
    · rw [img_range]; exact ker (by rw [mul_assoc, hw, one_sub_mul, q, sub_self])
  have : φ w * x = 0 := by rw [← hw, map_mul, mul_assoc, k, ← mul_assoc, ← map_mul, z, map_zero, zero_mul]
  replace hw := congrArg φ hw
  simp only [map_mul, map_sub, RingHom.map_one] at hw ⊢
  linear_combination (norm := noncomm_ring) (1 - φ w * φ b) * (1 - φ e * φ a) * φ f * φ b * this - hw * (φ b * (1 - φ e * φ a) * φ f * x)

end

variable {B : Ground} {P J ρ : Type} [Limit.Divisors P] [Countable J] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  {deg : ρ → Deg H} {a b u Q : Deg H} {y : Subring.center Y.Ring} {f : Y.C →ₒ B.E} {𝒰 : Ultrafilter J} {m : ℕ}

theorem Ground.Cell.Cover.isEven {c : B.Cell 𝒰} (V : c.Cover) [Consts Y.C (Op (c.Λ m).L)] (h : V.cell.IsEven f m) : c.IsEven f m := fun x a e => by
  have k := (V.sum m a).2
  have l := lies_ev (Variety.emb Y.C (Op (c.Λ m).L) x)
  simp only [show V.ρ m a = _ from h x a e, Weak.Piece.sum_apply, fun i => (l.apart ((V.lies m).1 i).2 disjoint_halves).commute.right_comm, ← sum_mul, Weak.Piece.total, one_mul] at k
  exact sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom (moveHom Weak.Mean.halfOddEmbedding) _).symm.trans (norm_eq_zero.2 ((map_sub ..).trans
    (sub_eq_zero.2 (k.symm.trans (Weak.Mean.move_self l (by simp)).symm))))))

namespace Inner
variable {R : Inner Y H A} (h : B.SplitsAt tripleUltrafilter) {c : B.Cell tripleUltrafilter} [Consts Y.C (Op (c.Λ m).L)] (thick : R.IsThick) (based : R.IsBased f)

local notation "𝐊" => Op (Values.L (Ground.Cell.Λ c m))

section
variable (V : c.Cover) (plain : V.cell.IsEven f m) {Z : X.Over} [Consts Z.C (Op (c.Λ m).L)] (U : Weak.Under (Op (c.Λ m).L) Z Y) (C : Weak.Conversion Z (Op (c.Λ m).L))

def trueRows (big : X.IsBig H) : Weak.Rows C.Y'.C (ample H) R.n C.Y'.all.sec := have := fits h thick based plain (V.diffuse m) U C; ((cut h thick based V plain).restrict U).rows C big

theorem truth (big : X.IsBig H) : (action h thick based (V.isEven plain)).Truth (C.values.comp (moveHom inward)) (trueRows h thick based V plain U C big) :=
  have := fits h thick based plain (V.diffuse m) U C; have k := (cut h thick based V plain).restrict U
  ⟨⟨fun l => by simpa only [_root_.map_one] using! k.one C big l, fun o l r => (k.keeps C big o (l.under U) r).1⟩, fun l => C.lies_values (k.odd l), k.const C big⟩

def wideRows (big : X.IsBig H) : Weak.Rows C.Y'.C (ample H) R.n Z.wide.sec := have := fits h thick based plain (V.diffuse m) U C; ((cut h thick based V plain).restrict U).wide C big

theorem follows (big : X.IsBig H) : (action h thick based (V.isEven plain)).Follows (C.values.comp (moveHom inward)) (wideRows h thick based V plain U C big) :=
  have := fits h thick based plain (V.diffuse m) U C; have k := (cut h thick based V plain).restrict U
  ⟨fun l => by simpa only [← Pi.one_def, _root_.map_one] using! k.steady C big (Z.all.one (sub_nonneg.2 l)), fun o l r => (k.keeps C big o (l.under U) r).2⟩

theorem wideRows_seq (big : X.IsBig H) {t : I → Z.Ring} (k : ∀ q, t q ∈ Z.all.sec ↑(b - a)) :
    (wideRows h thick based V plain U C big).act a b (Z.seq t) = limitMatrix fun q => ((R.rows h c m).act a b (Weak.spread U.c (t q))).map (C.copy.comp (moveHom inward)) :=
  have := fits h thick based plain (V.diffuse m) U C; ((cut h thick based V plain).restrict U).seq C big k

theorem trueRows_terms (big : X.IsBig H) {s} (k : s ∈ Z.all.sec ↑(b - a)) :
    (trueRows h thick based V plain U C big).act a b (Weak.spread C.extend s) = (wideRows h thick based V plain U C big).act a b (Z.flat.fn (Weak.spread (Weak.Conversion.toFlat Z) s)) :=
  have := fits h thick based plain (V.diffuse m) U C; ((cut h thick based V plain).restrict U).terms C big k

theorem trueRows_fixed (big : X.IsBig H) {t : Z.F} (k : (fun _ => UltraPower.diag late t) ∈ Z.all.sec ↑(b - a)) :
    (trueRows h thick based V plain U C big).act a b (Weak.spread C.extend fun _ => UltraPower.diag late t) =
      ((R.rows h c m).act a b (Weak.spread U.c fun _ => UltraPower.diag late t)).map (C.values.comp (moveHom inward)) :=
  have := fits h thick based plain (V.diffuse m) U C; ((cut h thick based V plain).restrict U).fixed C big k

theorem kernels (big : X.IsBig H) (box : B.Cell tripleUltrafilter) (same : ∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) {θ D ω Δ : ℝ} (g : ample H a) (cv : Limit.IsConvex u.1) (dom : ∃ δ > (0 : ℝ), δ • H.1 ≤ u)
    (p : 0 < θ) (one : θ ≤ 1) (pos : 0 < D) (size : (R.n a + 1) ^ 2 * Mx.rk (R.act a a 1) ≤ D) (ω0 : 0 ≤ ω) (Δ0 : 0 ≤ Δ)
    (thin : ∀ s, Joins a (a + (θ + θ ^ 3) • u) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on box m a (a + (θ + θ ^ 3) • u) s) + ω)
    (grow : Mx.rk (R.act (a + θ • u + θ ^ 3 • u) (a + θ • u + θ ^ 3 • u) 1) ≤ Mx.rk (R.act (a + θ • u) (a + θ • u) 1) + Δ) :
    (trueRows h thick based V plain U C big).Kernels (a + θ • u) (θ ^ 3 • u)
      (V.k * (3 * (Mx.rk (R.act (a + θ • u) (a + θ • u) 1) - Mx.rk (R.act a a 1) + (ω + θ) + 3 ^ d * θ * D) + Δ)) := by
  have := fits h thick based plain (V.diffuse m) U C
  have up := (ample H).add (v := θ • u) g (Limit.Divisors.smul_mem p.le cv)
  simp only [← R.dim_rows h V.cell m g, ← R.dim_rows h V.cell m up, ← R.dim_rows h V.cell m ((ample H).add (v := θ ^ 3 • u) up (Limit.Divisors.smul_mem (by positivity) cv))] at size grow ⊢
  simp only [← (R.rows h V.cell m).dim_under U] at size grow ⊢
  refine ((cut h thick based V plain).restrict U).kernels C big (C.kernels _ big g cv dom p one pos size (((generates h thick based plain (V.diffuse m) (v := (θ + θ ^ 3) • u) g
    (Limit.Divisors.smul_mem (by positivity) cv) (lt_add_of_pos_right ω p) (fun s j k => (thin s j k).trans (add_le_add ?_ le_rfl)) (by positivity)).restrict U).map _)) Δ0 grow
  exact h.rk_le box m (x := (R.act a _ s).map A.ι) (R.isLocal j) V.cell fun x => (same x).trans ((V.diffuse m).rank x).symm

include h thick based plain in
theorem le_rk_of_box (box : B.Cell tripleUltrafilter) (same : ∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) {ω Δ : ℝ} (g : ample H a) (cv : Limit.IsConvex u.1) (Δ0 : 0 ≤ Δ)
    (thin : ∀ s, Joins a (a + u) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on box m a (a + u) s) + ω) (grow : Mx.rk (R.act (a + u) (a + u) 1) ≤ Mx.rk (R.act a a 1) + Δ) :
    (R.rows h c m).Kernels a u (V.k * (3 * ω + Δ)) := fun s n unit => by
  have up := (ample H).add g cv; have k := cut h thick based V plain
  have : (R.rows h V.cell m).Kernels a u ω := fun s n unit => by
    have j : Joins a (a + u) fun _ => s := ⟨isConvex_of_ample g, isConvex_of_ample up, fun _ => mem_step n a⟩
    rw [R.dim_rows h _ m g, R.rows_act h _ m g up, Weak.Action.rk_map]
    exact (thin _ j (unit.map (Y.seq.comp (Pi.constRingHom ..)))).trans (add_le_add
      (h.rk_le box m (x := (R.act a _ _).map A.ι) (R.isLocal j) V.cell fun x => (same x).trans ((V.diffuse m).rank x).symm) le_rfl)
  replace := this.cut k.all (Weak.Cut.growth (k.apart · |>.2) Δ0 (by simpa only [R.dim_rows h _ m g, R.dim_rows h _ m up])) s n unit
  rwa [Weak.Rows.dim, Weak.Rows.cut_act, Weak.Rows.cut_act, k.eq (mem_step n a), k.eq (Y.all.one_mem_sub a), Weak.Action.rk_map, Weak.Action.rk_map] at this

end

namespace Folding
variable {h} (F : R.Folding deg) (p : R.Poles h) (plain : c.IsEven f m) {e e' : Op (c.Λ m).L}

def sub (e : 𝐊) (a : Deg H) : Submodule 𝐊ᵐᵒᵖ (Fin (R.n a) → 𝐊) := Mx.img ((R.rows h c m).act a a 1) ⊓ F.hull p c m e a

theorem sub_eq (k : F.IsKept p c m e) {i} (g : ample H (deg i)) : F.sub p e (deg i) = Mx.img (F.slice c m e i) := by rw [sub, R.rows_act h c m g g]; exact k.hull_eq i

include h in
theorem odd_slice (i k x) : Lies (.range odd) (F.slice c m e i k x) := by
  have l := (R.mem_ring.1 (F.col_mem (h := h) i k x)).1
  rw [slice, mul_diagonal, show R.see c m (F.col i) k x = _ from R.hide_eq (Weak.lies_of_spare (B.countable.mono Set.subset_union_left) fun g f => (l.loc_smul g).symm.trans
    (congrArg (c.loc m) ((A.ι.map_smul' ..).symm.trans (congrArg A.ι (congrFun₂ (show g • F.V = F.V from congrArg (·.2) (F.lies.fixed f)) _ _))))), ← _root_.map_mul]
  exact lies_range_odd_oddEmbedding _

theorem isSub (good : ∀ i, ample H (deg i)) : (action h thick based plain).IsSub (F.sub p e) := by
  refine ⟨⟨by rintro a _ - ⟨⟨v, rfl⟩, -⟩; simp [Weak.Rows.mul_one _ (Y.all.one_mem_sub a)], fun {a b s v} x y k l => ?_⟩, fun a => (saturated_iff_fg.2 (Mx.fg_img _)).inf
    (by repeat' first | exact (saturated_iff_fg.2 (Mx.fg_img _)).comap _ | refine Gauge.Closed.iInf fun _ => ?_), fun a t v l => ?_⟩
  · by_cases g : ample H a ∧ ample H b; swap; simp [Weak.Rows.off _ s g]
    exact ⟨⟨(R.rows h c m).act a b s *ᵥ v, by simp [Weak.Rows.one_mul _ k]⟩, (congrArg (· *ᵥ v ∈ F.hull p c m e b) (R.rows_act h c m g.1 g.2)).mpr (hull_mem x y k l.2)⟩
  by_cases g : ample H a; swap; obtain ⟨v, rfl⟩ := l.1; simp [Weak.Rows.off _ _ (g ·.1)]
  refine ⟨Weak.Invariant.img ((action h thick based plain).odd_one (Y.all.one_mem_sub a)) t v l.1, mem_hull.2 fun i u y b s n q k => ?_⟩
  have up : ample H b := q ▸ (ample H).add (good i) (p.isConvex n)
  have turn {a s} (g : ample H a) (k : s ∈ Y.all.sec ↑(b - a)) v : spare t • ((R.cone h c m).act a b s *ᵥ v) = (R.cone h c m).act a b (t • s) *ᵥ (spare t • v) := by
    have := (action h thick based plain).smul t k
    simp only [R.rows_act h c m g up] at this
    exact funext fun _ => by simp only [this, mulVec, dotProduct, Pi.smul_apply, smul_sum, smul_mul', Matrix.smul_apply]
  obtain ⟨w, o⟩ := mem_hull.1 l.2 n q (Y.hasSwaps.copy t⁻¹ k)
  replace o := congrArg (spare t • ·) o
  simp only [Mx.lin_apply, ← mulVec_mulVec] at o
  rw [turn g (Y.hasSwaps.copy t⁻¹ k), turn (good i) (q ▸ mem_step (p.sec n) _), smul_inv_smul, central_fixed, ← Weak.spare_mulVec t (F.odd_slice (h := h) i), mulVec_mulVec] at o
  exact ⟨_, o⟩

theorem steady' (k : p.Mem u y) : (R.rows h c m).Steady (F.sub p e) u y := by
  refine ⟨p.isConvex k, p.sec k, fun g => ?_, fun {a v} g => ?_⟩ <;> have up := (ample H).add g (p.isConvex k) <;> have cv := isConvex_of_ample g <;> rw [R.rows_act h c m g up]
  · obtain ⟨W, w, x, z⟩ := p.inv k cv
    rw [R.rows_act h c m g g, R.rows_act h c m up up]
    exact ⟨_, (see_matrix_mul c m w (act_mem (Poles.joins k cv))).symm.trans (congrArg _ x), (see_matrix_mul c m (act_mem (Poles.joins k cv)) w).symm.trans (congrArg _ z)⟩
  exact fun l => ⟨⟨v, rfl⟩, (congrArg (· *ᵥ v ∈ F.hull p c m e a) (R.rows_act h c m g g)).mpr (hull_mem cv cv (Y.all.one_mem_sub a) (hull_of_mul k cv l.2))⟩

variable {S : Matrix ρ ρ Y.Ring} (mem : ∀ i j, S i j ∈ Y.all.sec ↑(deg i - deg j)) (scalar : Lies ∅ (steady mem).1)
include scalar

theorem homology_le (k : F.IsKept p c m e) (k' : F.IsKept p c m e') (i) : Rk (Mx.img (F.slice c m e' i) ⊓ ⨅ l, (Mx.img (F.slice c m e l)).comap (Mx.lin ((R.cone h c m).act _ _ (S l i))))
    (Mx.img (F.slice c m e i) ⊔ ⨆ l, (Mx.img (F.slice c m e' l)).map (Mx.lin ((R.cone h c m).act _ _ (S i l)))) ≤ .ofReal (homology (F.on h c m (steady mem)) e.range e'.range) := by
  obtain ⟨r, le, key⟩ := exists_homology (F.on h c m (steady mem)) e e'
  have same : R.hide (F.on h c m (steady mem)) = od (F.on h c m (steady mem)) := R.hide_eq (Weak.lies_of_spare (B.countable.mono Set.subset_union_left) fun g f =>
    ((F.fold_mem h _).1.loc_smul g).symm.trans (congrArg (c.loc m) ((A.ι.lies_iff.2 (F.lies_fold scalar)).fixed (by simpa using f))))
  have step i l w := (R.cone h c m).val_step (F.isConvex l) (F.isConvex i) (mem i l) w
  refine (Rk.mono_left (X' := Mx.img (F.slice c m r i) ⊔ _) ?_).trans ((Rk.sup_self ..).trans_le ((Rk.anti_right bot_le).trans
    ((Mx.Rk_img _).trans_le (ENNReal.ofReal_le_ofReal ((Mx.rk_mul_le_right ..).trans (by simpa using le))))))
  rintro _ ⟨top, cycle⟩
  obtain ⟨v, rfl⟩ := ((R.cone h c m).range_val (F.isConvex i)).ge ((k'.hull_eq i).ge top).1
  obtain ⟨x, q⟩ := (k'.dvd_iff (v := Pi.single i v)).2 fun l => by obtain rfl | n := eq_or_ne l i; exacts [by rwa [Pi.single_eq_same], by simp [n]]
  obtain ⟨s, t, eq⟩ := key od x (by
    rw [_root_.map_mul, mul_assoc, ← q, ← same, ← equiv_step, k.dvd_iff]
    exact fun l => by rw [Fintype.sum_eq_single i fun _ n => by simp [n], Pi.single_eq_same, step]; exact (Submodule.mem_iInf _).1 cycle l)
  choose w val using (F.equiv h c m).surjective
  rw [_root_.map_mul, mul_assoc, ← q, ← same, ← val (od e * s), ← val (od e' * t), ← val (od r * x), ← equiv_step, ← map_add, ← map_add] at eq
  rw [← Pi.single_eq_same (M := fun i => (R.cone h c m).Row (deg i)) i v, (F.equiv h c m).injective eq, Pi.add_apply, Pi.add_apply, map_add, map_add, add_comm, map_sum]
  refine Submodule.add_mem_sup ⟨fun _ => x, ?_⟩ (Submodule.add_mem_sup (k.dvd_iff.1 ⟨_, val _⟩ i) (sum_mem fun l _ => Submodule.mem_iSup_of_mem l ⟨_, k'.dvd_iff.1 ⟨_, val _⟩ l, (step ..).symm⟩))
  rw [val_eq, val, Mx.lin_apply, slice, ← mulVec_mulVec, funext (mulVec_diagonal (fun _ : Unit => od r) _)]

variable {thick based plain} {Y' : X.Over} {φ : Op (c.Λ m).L →+* Y'.C} {N : Weak.Rows Y'.C (ample H) R.n Y'.all.sec} {W : Finset (Deg H)} {η : ℝ} {ω : ℝ → ℝ}
  (n : (action h thick based plain).Near (F.sub p e) (F.sub p e') φ N Q W η ω) (k : F.IsKept p c m e) (k' : F.IsKept p c m e') (good : ∀ i, ample H (deg i) ∧ deg i ∈ W)
  (steps : ∀ i l, S i l = 0 ∨ deg l + Q = deg i) {i : ρ}
include k k' good steps

theorem near_low (first : ∀ l, S i l = 0) : Rk (Mx.img (F.slice c m e' i) ⊓ Mx.img (n.E (deg i))) (Mx.img (F.slice c m e i)) ≤
    Fintype.card ρ • ENNReal.ofReal η + .ofReal (homology (F.on h c m (steady mem)) e.range e'.range) := by
  refine (Rk.triangle ..).trans (add_le_add ?_ ((Rk.anti_right (sup_le le_rfl (iSup_le fun l => ?_))).trans (F.homology_le p mem scalar k k' i)))
  swap; rintro _ ⟨v, -, rfl⟩; rw [first, (R.cone h c m).act_zero (F.isConvex l) (F.isConvex i)]; simp
  refine (Rk.anti_right (inf_le_inf_right _ (inf_le_left (b := Mx.img (n.E (deg i)))))).trans ((Rk.self_inf ..).trans_le ((Rk.mono_left inf_le_right).trans
    ((Rk.iInf_le_sum (ι := ρ) ..).trans (sum_le_card_nsmul univ _ (ENNReal.ofReal η) fun (l : ρ) _ => (Rk.map_left (f := Mx.lin ((R.cone h c m).act (deg i) (deg l) (S l i))) _ _).ge.trans ?_))))
  obtain z | q := steps l i
  · exact (Rk.eq_zero (by rintro _ ⟨v, -, rfl⟩; rw [z, (R.cone h c m).act_zero (F.isConvex i) (F.isConvex l)]; simp)).trans_le bot_le
  have := (n.step (good i).2 (by simpa [← q] using mem l i)).1
  rw [q, F.sub_eq p k (good l).1] at this
  rwa [show (action h thick based plain).R.act _ _ (S l i) = _ from R.rows_act h c m (good i).1 (good l).1] at this

theorem near_high (last : ∀ l, S l i = 0) : Rk (Mx.img (F.slice c m e' i)) (Mx.img (F.slice c m e i) ⊔ Mx.img (n.W (deg i))) ≤
    .ofReal (homology (F.on h c m (steady mem)) e.range e'.range) := by
  refine (Rk.mono (le_inf le_rfl (le_iInf fun l v _ => ?_)) (sup_le_sup_left (iSup_le fun l => ?_) _)).trans (F.homology_le p mem scalar k k' i)
  · rw [last, (R.cone h c m).act_zero (F.isConvex i) (F.isConvex l)]; simp
  obtain z | q := steps i l
  · rintro _ ⟨v, -, rfl⟩; rw [z, (R.cone h c m).act_zero (F.isConvex l) (F.isConvex i)]; simp
  have := (n.step (good l).2 (by simpa [← q] using mem i l)).2
  rw [q, F.sub_eq p k' (good l).1] at this
  rwa [show (action h thick based plain).R.act _ _ (S i l) = _ from R.rows_act h c m (good l).1 (good i).1] at this

end Folding

end Inner

end FormsAsCovers.Summit.Prime
