import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated Filter Topology Set

theorem rk_fibre {L : Lin} [Ranked L] (f : L.Map Unit Unit) (X Y) : rk (X ⊓ f.preimage Y) + rk (f.image X ⊔ Y) = rk X + rk Y := by
  have a := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, inf_of_le_right (f.preimage_mono bot_le)] at a
  linarith [f.rk_exact X, rk_sup_add_inf (f.image X) Y]

variable {T α : Type} [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [IsTriangulated T] {B B' : T} {X : α → T} {a b : α}

theorem Rank.le_of_comp (ρ : Rank T) {Y} {f : B ⟶ Y} {g : B' ⟶ Y} (i) (e : i ≫ g = f) : ρ.rk f ≤ ρ.rk g := e ▸ ρ.comp_le_right ..

theorem Rank.le_source (ρ : Rank T) (f : B ⟶ B') : ρ.rk f ≤ ρ.rk (𝟙 B) := by simpa using ρ.comp_le_left (𝟙 _) f

theorem Rank.le_target (ρ : Rank T) (f : B ⟶ B') : ρ.rk f ≤ ρ.rk (𝟙 B') := ρ.le_of_comp f (by simp)

theorem Rank.sylvester (ρ : Rank T) {Y} (f : B ⟶ B') (g : B' ⟶ Y) : ρ.rk f + ρ.rk g ≤ ρ.rk (𝟙 B') + ρ.rk (f ≫ g) := by
  simpa using ρ.frobenius f (𝟙 _) g

namespace Picture

section

variable {ρ : Rank T} (P : Picture ρ X)

theorem im_le {f : B ⟶ X a} {g : B' ⟶ X a} (i) (e : i ≫ g = f) : P.im a f ≤ P.im a g :=
  sup_eq_right.1 <| .symm <| eq_of_le_of_rk_le le_sup_right <| by
    rw [← P.im_desc, P.rk_im, P.rk_im]
    exact mul_le_mul_of_nonneg_left (ρ.le_of_comp (biprod.desc i (𝟙 _)) (by ext <;> simp [e])) P.unit_pos.le

def top (a : α) : P.L.Sub Unit := P.im a (𝟙 _)

theorem im_le_top (f : B ⟶ X a) : P.im a f ≤ P.top a := P.im_le f (by simp)

@[simp] theorem im_neg (f : B ⟶ X a) : P.im a (-f) = P.im a f := (P.im_le (-𝟙 _) (by simp)).antisymm (P.im_le (-𝟙 _) (by simp))

theorem image_le_top (s : X a ⟶ X b) {Y} (l : Y ≤ P.top a) : (P.map a b s).image Y ≤ P.top b := by
  grw [l, top, ← P.im_comp]; exact P.im_le_top _

theorem excess_im₂ (f : B ⟶ X a) (g : B' ⟶ X a) : exc (P.im a g) (P.im a f) = P.unit * (ρ.rk (biprod.desc f g) - ρ.rk f) := by
  rw [exc, sup_comm, ← P.im_desc, P.rk_im, P.rk_im, mul_sub]

end

variable {σ : Angles (Cls T)} {K : ℝ} {M : ℝ → ℝ → ℝ} {τ : Twice σ K M} (P : Picture τ.ρ X) {U V : P.L.Sub Unit} {t : ℝ}

def deg (f : B ⟶ X a) : ℝ := P.unit * τ.ρ'.rk f

theorem deg_le {f : B ⟶ X a} {g : B' ⟶ X a} (i) (e : i ≫ g = f) : P.deg f ≤ P.deg g :=
  mul_le_mul_of_nonneg_left (τ.ρ'.le_of_comp i e) P.unit_pos.le

def epigraph (a : α) : Set (P.L.Sub Unit × ℝ) := closure {p | ∃ (B : T) (f : B ⟶ X a), P.im a f = p.1 ∧ P.deg f ≤ p.2}

def ht (a : α) (U : P.L.Sub Unit) : ℝ := sInf {t | (U, t) ∈ P.epigraph a}

theorem nonneg_of_mem (m : (U, t) ∈ P.epigraph a) : 0 ≤ t :=
  closure_minimal (t := {p : _ × ℝ | 0 ≤ p.2}) (by exact fun _ ⟨_, f, _, l⟩ => (mul_nonneg P.unit_pos.le (τ.ρ'.nonneg f)).trans l)
    (isClosed_le (by fun_prop) (by fun_prop)) m

theorem ht_le (m : (U, t) ∈ P.epigraph a) : P.ht a U ≤ t := csInf_le ⟨0, fun _ => P.nonneg_of_mem⟩ m

theorem ht_mem (l : U ≤ P.top a) : (U, P.ht a U) ∈ P.epigraph a := by
  refine IsClosed.csInf_mem (s := {t | (U, t) ∈ P.epigraph a}) (isClosed_closure.preimage (by fun_prop))
    ⟨P.deg (𝟙 (X a)), Metric.mem_closure_iff.2 fun ε p => ?_⟩ ⟨0, fun _ => P.nonneg_of_mem⟩
  obtain ⟨B, f, d⟩ := P.dense l ε p
  exact ⟨(P.im a f, P.deg (𝟙 (X a))), ⟨B, f, rfl, P.deg_le f (by simp)⟩, by simpa [Prod.dist_eq, dist_comm] using d⟩

theorem ht_im_le (f : B ⟶ X a) : P.ht a (P.im a f) ≤ P.deg f := P.ht_le (subset_closure ⟨B, f, rfl, le_rfl⟩)

theorem induction (l : U ≤ P.top a) (p : P.L.Sub Unit → ℝ → Prop) (c : IsClosed {x : _ × ℝ | p x.1 x.2})
    (h : ∀ (B) (f : B ⟶ X a) (t), P.deg f ≤ t → p (P.im a f) t) : p U (P.ht a U) :=
  closure_minimal (t := {x : _ × ℝ | p x.1 x.2}) (by exact fun x ⟨B, f, e, k⟩ => show p _ _ from e ▸ h B f _ k) c (P.ht_mem l)

theorem ht_bot : P.ht a ⊥ = 0 := by
  have e : P.im a (0 : X a ⟶ _) = ⊥ := by rw [← rk_eq_zero, P.rk_im]; simp
  exact le_antisymm (by simpa [e, deg] using P.ht_im_le (0 : X a ⟶ X a)) (P.nonneg_of_mem (P.ht_mem bot_le))

theorem lsc : LowerSemicontinuousOn (P.ht a) (Iic (P.top a)) := fun U _ t l => by
  have o := (isCompact_Icc (a := 0) (b := t)).eventually_forall_of_forall_eventually (P := fun V s => (V, s) ∉ P.epigraph a) (x₀ := U)
    fun s m => isClosed_closure.isOpen_compl.mem_nhds fun k => ((P.ht_le k).trans m.2).not_gt l
  filter_upwards [nhdsWithin_le_nhds o, self_mem_nhdsWithin] with V h m
  exact not_le.1 fun k => h _ ⟨P.nonneg_of_mem (P.ht_mem m), k⟩ (P.ht_mem m)

theorem eventually_lt {U : ℕ → P.L.Sub Unit} (l : ∀ n, U n ≤ P.top a) (h : Tendsto U atTop (𝓝 V)) (k : t < P.ht a V) :
    ∀ᶠ n in atTop, t < P.ht a (U n) :=
  (tendsto_nhdsWithin_iff.2 ⟨h, .of_forall l⟩).eventually (P.lsc V (le_of_tendsto' h l) t k)

theorem exists_seq (l : U ≤ P.top a) : ∃ (B : ℕ → T) (f : ∀ n, B n ⟶ X a), Tendsto (fun n => P.im a (f n)) atTop (𝓝 U) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, P.deg (f n) < P.ht a U + ε := by
  obtain ⟨x, m, t⟩ := mem_closure_iff_seq_limit.1 (P.ht_mem l)
  choose B f e k using m
  exact ⟨B, f, by simpa only [e] using t.fst_nhds, fun ε p => (t.snd_nhds.eventually_lt_const (lt_add_of_pos_right _ p)).mono fun n => (k n).trans_lt⟩

theorem exists_inf (f : B ⟶ X a) (s : X a ⟶ X b) (g : B' ⟶ X b) : ∃ (A : T) (p : A ⟶ X a), P.deg (p ≫ s) ≤ P.deg g ∧
    P.im a p = P.im a f ⊓ (P.map a b s).preimage (P.im b g) ∧ P.deg p + P.deg (biprod.desc (f ≫ s) g) = P.deg f + P.deg g := by
  obtain ⟨A, p, q, e, h⟩ := exists_pullback f s g
  refine ⟨A, p ≫ f, P.deg_le q (by simp [e]), eq_of_le_of_rk_le (le_inf (P.im_le p rfl) ?_) ?_, by simp only [deg, ← mul_add, h]⟩
  · rw [← Lin.Map.image_le_iff, ← P.im_comp]; exact P.im_le q (by simp [e])
  · have := rk_fibre (P.map a b s) (P.im a f) (P.im b g)
    simp only [← P.im_comp, ← P.im_desc, P.rk_im] at this ⊢
    linear_combination this - P.unit * h τ.ρ

theorem ht_mono : MonotoneOn (P.ht a) (Iic (P.top a)) := fun U u V v l => le_of_forall_pos_le_add fun ε p => by
  obtain ⟨B, f, s, -⟩ := P.exists_seq u
  obtain ⟨B', g, t, k⟩ := P.exists_seq v
  obtain ⟨n, x, y⟩ := ((k _ (half_pos p)).and
    (P.eventually_lt (fun n => inf_le_left.trans (P.im_le_top _)) (s.inf_nhds t) (sub_lt_self _ (half_pos p)))).exists
  obtain ⟨A, q, d, e, -⟩ := P.exists_inf (f n) (𝟙 _) (g n)
  have : P.im a q = P.im a (f n) ⊓ P.im a (g n) := e.trans <| SetLike.ext fun x => by
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, and_congr_right_iff]
    exact fun m => by rw [P.map_id (P.im_le_top _ m)]
  rw [inf_of_le_left l, ← this] at y; rw [Category.comp_id] at d
  linarith [P.ht_im_le q]

theorem ht_fibre (s : X a ⟶ X b) (u : U ≤ P.top a) (v : V ≤ P.top b) :
    P.ht a (U ⊓ (P.map a b s).preimage V) + P.ht b ((P.map a b s).image U ⊔ V) ≤ P.ht a U + P.ht b V := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨B, f, x, h⟩ := P.exists_seq u
  obtain ⟨B', g, y, k⟩ := P.exists_seq v
  have q : 0 < ε / 4 := by positivity
  have i := P.eventually_lt (fun n => inf_le_left.trans (P.im_le_top _))
    (x.inf_nhds (((P.map a b s).continuous_preimage.tendsto _).comp y)) (sub_lt_self _ q)
  have j := P.eventually_lt (fun n => sup_le (P.image_le_top s (P.im_le_top _)) (P.im_le_top _))
    ((((P.map a b s).continuous_image.tendsto _).comp x).sup_nhds y) (sub_lt_self _ q)
  obtain ⟨n, h, k, i, j⟩ := ((h _ q).and ((k _ q).and (i.and j))).exists
  obtain ⟨A, r, -, e, d⟩ := P.exists_inf (f n) s (g n)
  simp only [Function.comp, ← e, ← P.im_comp, ← P.im_desc] at i j
  linarith [P.ht_im_le r, P.ht_im_le (biprod.desc (f n ≫ s) (g n))]

variable (σ) in
def _root_.SteinbergRankThree.Picard.Slices.Angles.loss (β : ℝ) (f : B ⟶ B') : ℝ := σ.above β (cls B) + σ.below (-β) (cone f)

theorem _root_.SteinbergRankThree.Picard.Slices.Angles.loss_nonneg (σ : Angles (Cls T)) (β) (f : B ⟶ B') : 0 ≤ σ.loss β f :=
  add_nonneg (σ.above_nonneg ..) (σ.below_nonneg ..)

theorem _root_.SteinbergRankThree.Picard.Slices.Angles.loss_anti (σ : Angles (Cls T)) (f : B ⟶ B') : Antitone (σ.loss · f) := fun _ _ l =>
  add_le_add (σ.above_anti _ l) (σ.below_mono _ (neg_le_neg l))

variable {β r : ℝ}

theorem deg_le_ht (m : β ∈ Icc 0 (1 / 3)) (l : 11 / 10 * β < r) (f : B ⟶ X a) (v : V ≤ P.top a) :
    P.deg f + (1 - r) * exc V (P.im a f) ≤ P.ht a V + (1 + r) * exc (P.im a f) V + P.unit * ((M β (1 + r) + M (-β) (1 - r)) * σ.loss β f) := by
  refine P.induction v (fun V t => P.deg f + (1 - r) * exc V (P.im a f) ≤ t + (1 + r) * exc (P.im a f) V + _)
    (isClosed_le (by fun_prop) (by fun_prop)) fun B' g t d => ?_
  obtain ⟨Q, p, _, s⟩ := distinguished_cocone_triangle f
  obtain ⟨Q', q, _, s'⟩ := distinguished_cocone_triangle g
  have x := τ.low (β := β) (c := 1 + r) (f ≫ q) (by grind) (by grind)
  have y := τ.high (β := -β) (c := 1 - r) (g ≫ p) (by grind) (by grind)
  have z := τ.ρ'.le_of_comp (f := biprod.desc f g) (g := biprod.desc g f) (biprod.desc biprod.inr biprod.inl) (by ext <;> simp)
  have e (ρ : Rank T) : ρ.rk (biprod.desc f g) = ρ.rk f + ρ.rk (g ≫ p) := ρ.rk_desc s g
  have e' (ρ : Rank T) : ρ.rk (biprod.desc g f) = ρ.rk g + ρ.rk (f ≫ q) := ρ.rk_desc s' f
  grw [← d]
  simp only [P.excess_im₂, e, e', deg, Angles.loss, show cone f = cls Q from cone_eq s] at z ⊢
  have := P.unit_pos.le
  linear_combination P.unit * (x + y + z + mul_nonneg (τ.M_nonneg β (1 + r)) (σ.below_nonneg (-β) (cls Q)) +
    mul_nonneg (τ.M_nonneg (-β) (1 - r)) (σ.above_nonneg β (cls B)))

theorem narrow_im (m : β ∈ Icc 0 (1 / 3)) (l : 11 / 10 * β < r) (f : B ⟶ X a) {ε}
    (e : P.unit * ((M β (1 + r) + M (-β) (1 - r)) * σ.loss β f) ≤ ε) : Narrow (P.ht a) (P.top a) (P.im a f) r ε where
  le := P.im_le_top f
  low k := by
    have := P.deg_le_ht m l f (k.trans (P.im_le_top f))
    rw [excess_eq_zero₂.2 k, excess_of_ge₂ k] at this; linarith [P.ht_im_le f]
  high k v := by
    have := P.deg_le_ht m l f v
    rw [excess_eq_zero₂.2 k, excess_of_ge₂ k] at this; linarith [P.ht_im_le f]

theorem abs_rk_sub_le (z : σ.below (-(1 / 2)) (cls (X a)) ≤ 0) (l : β ≤ 1 / 2) (f : B ⟶ X a) :
    |rk (P.im a f) - P.unit * (σ.Z (cls B)).re| ≤ P.unit * (2 * K * σ.loss β f) ∧
      |P.deg f - P.unit * ((σ.Z (cls B)).re + (σ.Z (cls B)).im)| ≤ P.unit * (2 * K * σ.loss β f) := by
  have k := τ.K_nonneg; have u := P.unit_pos
  have x : K * σ.below (-(1 / 2)) (cone f) ≤ K * σ.loss β f := by
    gcongr; exact (le_add_of_nonneg_left (σ.above_nonneg ..)).trans (σ.loss_anti f l)
  have y : K * σ.tail (1 / 2) (cls B) ≤ K * σ.loss β f := by
    gcongr; refine le_trans (add_le_add le_rfl ?_) (σ.loss_anti f l)
    grw [σ.below_le (tri_cone f).prev, z, σ.below_unshift, add_zero]
    exact σ.below_mono _ (sub_le_self _ Real.pi_nonneg)
  simp only [P.rk_im, deg, ← mul_sub, abs_mul, abs_of_pos u, mul_le_mul_iff_right₀ u, abs_le]
  obtain ⟨_, _⟩ := abs_le.1 (τ.rk_id B); obtain ⟨_, _⟩ := abs_le.1 (τ.rk_id' B)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [τ.inj f, τ.inj' f, τ.ρ.le_source f, τ.ρ'.le_source f]

end Picture

end SteinbergRankThree.Picard.Slices
