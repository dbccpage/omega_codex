import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.KernelTransfer
import Gln.GaussianModel.SteinbergForms.Canonical.BestApproximation
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Completeness

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {k k₀ : SubField K} {P ι κ : Type} [Finite ι] [Finite κ] {X M lo hi : K.Mod ι} {ε δ t μ C : ℝ} {w : Weight P}

structure Ground (k k₀ : SubField K) : Prop extends Split k k₀ where
  scalar (t : ℝ) : k (scalarGraph t)

variable (k) in
def Spanned (M : K.Mod ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (b : K.Map κ ι), k b.graph ∧ b.act (ball 0) = M

theorem Split.lat (h : Split k k₀) {A : K.Sub ι} (a : k A) : Spanned k (lat A) := ⟨ι, _, h.exists_basis a (rk_le_card A)⟩

namespace Spanned

theorem act (x : Spanned k X) {f : K.Map ι κ} (m : k f.graph) : Spanned k (f.act X) :=
  have ⟨_, _, b, h, e⟩ := x; ⟨_, _, f.comp b, Class.HasMap.comp m h, by rw [act_comp, e]⟩

protected theorem map (x : Spanned k X) (f : Mat ι κ) : Spanned k (X.map f) := by simpa using x.act (Class.HasMap.ofMat f)

protected theorem prod {M : K.Mod κ} : Spanned k X → Spanned k M → Spanned k (X.prod M) := fun ⟨_, _, a, p, e⟩ ⟨_, _, b, q, f⟩ =>
  ⟨_, _, a.prod b, Class.HasMap.prod p q, by rw [← ball_prod, act_prod, e, f]⟩

protected theorem sup (x : Spanned k X) (m : Spanned k M) : Spanned k (X ⊔ M) := by
  convert (x.prod m).map (.fst + .snd) using 1; exact sup_eq_map ..

protected theorem pow {X : K.Mod Unit} : Spanned k X → Spanned k (X.pow ι) := fun ⟨_, _, a, p, e⟩ => by
  convert Spanned.map (k := k) (X := X.right ι) ⟨_, _, a.right ι, Class.HasMap.pi fun _ => p, by rw [← ball_right, act_right, e]⟩ (.pull (·, ()))
  ext x; exact ⟨fun m => Lin.Sub.mem_map.2 ⟨(x ·.1), by simpa using m, by simp [Function.comp_def]⟩, fun m => by
    obtain ⟨z, a, rfl⟩ := Lin.Sub.mem_map.1 m; simpa using a⟩

variable (h : Ground k k₀)
include h

protected theorem twist (x : Spanned k X) (t) : Spanned k (twist t X) :=
  act_scalarMap t X ▸ x.act (by rw [graph_scalarMap]; exact Class.inter _ fun _ => Class.comap _ (h.scalar t))

theorem inf_sub {A} (a : k A) : Spanned k X → Spanned k (X ⊓ sub A) := fun ⟨_, _, b, p, e⟩ => by
  rw [← e, ← act_inf_preact, preact_sub, inf_comm]; exact (h.lat (Class.HasMap.preimage p a)).act p

protected theorem inf (x : Spanned k X) (m : Spanned k M) : Spanned k (X ⊓ M) := by
  convert ((x.prod m).inf_sub h (Class.HasMap.one (ι := ι))).map .fst
  ext; rw [mem_map_fst, Hom.map_graph]; simp [Lin.Sub.Rel, Lin.Map.mem_graph]

end Spanned

theorem bdd_len (v : X ≲ lo) {Z : P → K.Mod ι} (l : ∀ y, lo ≤ Z y) : Bdd fun y => len X (Z y) := .of_mem fun y => ⟨len_nonneg .., len_mono_right _ (l y)⟩

variable [w.IsMean]

theorem Ground.exists_best (h : Ground k k₀) (w : Weight P) [w.IsMean] {Z : P → K.Mod ι} (a : Spanned k lo) (b : Spanned k hi) (l : lo ≤ hi) (v : hi ≲ lo)
    (ge : ∀ y, lo ≤ Z y) (z : ∀ y, Spanned k (hi ⊓ Z y)) (c : ℝ) (e : 0 < ε) : ∃ X ∈ Set.Icc lo hi, Spanned k X ∧
      ∀ M ∈ Set.Icc lo hi, c * len M lo - (w fun y => len M (Z y)) ≤ c * len X lo - (w fun y => len X (Z y)) + ε := by
  let T : TorsionPair K ι := ⟨hi, lo, l, v⟩
  let Z' y := T.elt (hi ⊓ Z y) ⟨le_inf l (ge y), inf_le_left⟩
  obtain ⟨X, x, best⟩ := Canonical.exists_rational_max (Q := (· ∈ closure {X : T.Sub | Spanned k X.val})) ⟨subset_closure a, subset_closure b,
    fun x y => map_mem_closure₂ (by fun_prop) x y fun _ x _ y => Spanned.inf h x y, fun x y => map_mem_closure₂ (by fun_prop) x y fun _ x _ y => Spanned.sup x y⟩
    isClosed_closure w (Z := Z') (Z₀ := ⊥) (fun y => subset_closure (z y)) (subset_closure a) (c - 1) le_rfl
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt e (|c| + 1)
  obtain ⟨X', x, d⟩ := Metric.mem_closure_iff.1 x δ δ₀
  have eq (X : T.Sub) : c * len X.val lo - (w fun y => len X.val (Z y)) = c * rk X - w fun y => exc X (Z' y) := by
    simp only [TorsionPair.exc_eq_len_val, Z', TorsionPair.val_element, inf_comm hi, len_inf_of_le (show _ ≤ hi from X.mem.2)]; rfl
  refine ⟨X'.val, X'.mem, x, fun M m => (eq (T.elt M m)).trans_le ?_⟩
  have bdd (X : T.Sub) : Bdd fun y => exc X (Z' y) := .of_mem fun _ => ⟨exc_nonneg .., excess_le_rk₂ ..⟩
  have p := w.mono (f := fun y => exc X' (Z' y)) (g := fun y => δ + exc X (Z' y)) fun y => by grw [excess_triangle₄ X' X, excess_le_dist₂ X', dist_comm, d]
  have q : c * (rk X - rk X') ≤ |c| * δ := by grw [le_abs_self (c * _), abs_mul, abs_rk_sub_le, d]
  replace best := best (T.elt M m)
  rw [eq]; simp only [excess_eq_rank_sub_rank_inf₂, Weight.map_sub, Weight.map_add, Weight.const, Weight.IsMean.mass_eq] at p ⊢; linarith

variable {Q : K.Sub Unit} {A : P → K.Sub Unit} {S U : Set Site}

theorem exists_move (s : S.Countable) (u : U.Countable) (d : Disjoint U S) (X : K.Mod ι) : ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ Lies Uᶜ (move g X) :=
  have ⟨T, t, e, o⟩ := exists_lies_union S X
  have ⟨g, f, off⟩ := exists_copy s t u e
  ⟨g, f, Lies.mono (Lies.copy o f) (d.union_right off).subset_compl_left⟩

theorem Ground.exists_balanced (h : Ground k k₀) (q : k Q) (a : ∀ y, k (A y)) (corank : ∀ y, exc Q (A y) = μ) (μ₀ : 0 < μ) (s : S.Countable) (u : U.Countable)
    (d : Disjoint U S) (oQ : On S Q) (oA : ∀ y, On S (A y)) (t₀ : 0 < t) (e : 0 < ε) (deep : ∀ᶠ θ in atTop, Pure.Balanced w Q A μ (lat Q) θ ε) :
    ∃ Λ ≤ lat Q, lat Q ≲ Λ ∧ Spanned k Λ ∧ Lies Uᶜ Λ ∧ Pure.Balanced w Q A μ Λ t (3 * ε) := by
  obtain ⟨y⟩ := w.nonempty
  have Q₀ : 0 < rk Q := μ₀.trans_le (corank y ▸ excess_le_rk₂ ..)
  let F (X Z : K.Mod Unit) := μ / rk Q * len X Z - w fun y => len X (Z ⊔ sub (A y))
  have add {X M Z} (a : Z ≤ M) (b : M ≤ X) (v : X ≲ Z) : F X Z = F X M + F M Z := by
    have this (y) : len X (Z ⊔ sub (A y)) = len X (M ⊔ sub (A y)) + len M (Z ⊔ sub (A y)) := by rw [len_eq_of_le_left b (Z ⊔ sub (A y)), ← sup_assoc, sup_eq_left.2 a]
    simp only [F, this, w.map_add, ← len_add a b v]; ring
  have zero {X t} (p : 0 ≤ t) (a : X ≤ lat Q) (b : lat Q ≲ X) : F X (twist t X) = 0 := by
    have : span X = Q := by simpa using a.within.span_le.antisymm b.span_le
    obtain rfl | p := p.eq_or_lt
    · simp [F, twist_zero, len_of_le]
    simp only [F, len_twist_self X p.le, Pure.len_sup_sub p X _ (by within), this, corank, w.const, Weight.IsMean.mass_eq]; field_simp; ring
  have iff (Λ t ε) : Pure.Balanced w Q A μ Λ t ε ↔ ∀ B ≤ Λ, F B (twist t Λ) ≤ t * ε * μ := forall₂_congr fun B _ => by
    simp only [F]; constructor <;> intro l <;> linear_combination l
  by_contra! no
  have grow (m : ℕ) : ∃ X ∈ Set.Icc (twist (m * t) (lat Q)) (lat Q), 2 * (m * t * ε * μ) ≤ F X (twist (m * t) (lat Q)) := by
    induction m with
    | zero => exact ⟨lat Q, by simp [twist_zero, F, len_of_le]⟩
    | succ m ih =>
      obtain ⟨M, mem, big⟩ := ih
      have le := mem.1.trans mem.2
      have lo := (h.lat q).twist h (m * t)
      obtain ⟨X, mX, x, best⟩ := h.exists_best w (Z := fun y => twist (m * t) (lat Q) ⊔ sub (A y)) lo (h.lat q) le (by within) (fun _ => le_sup_left)
        (fun y => by rw [inf_comm, sup_inf_assoc_of_le _ le, inf_comm]; exact lo.sup ((h.lat q).inf_sub h (a y))) (μ / rk Q) (by positivity : 0 < t * ε * μ)
      obtain ⟨Λ, ⟨l₁, l₂⟩, x, off, same⟩ : ∃ Λ ∈ Set.Icc (twist (m * t) (lat Q)) (lat Q), Spanned k Λ ∧ Lies Uᶜ Λ ∧ F Λ (twist (m * t) (lat Q)) = F X (twist (m * t) (lat Q)) := by
        obtain ⟨g, f, off⟩ := exists_move s u d X
        obtain ⟨_, _, b, p, e⟩ := x
        have fix : move g (lat Q) = lat Q := by rw [move_lat, On.fixed oQ f]
        refine ⟨move g X, by rw [← fix, ← move_twist]; simpa only [Set.mem_Icc, move_le_move_iff] using mX,
          ⟨_, _, (perm g).onMap b, by simpa using k.perm_mem g p, by rw [← e, move_act, move_ball]⟩, off, ?_⟩
        simp only [F, ← len_move g X, Hom.map_sup, move_twist, fix, move_sub, On.fixed (oA _) f]
      obtain ⟨B, l, gain⟩ : ∃ B ≤ Λ, t * (3 * ε) * μ < F B (twist t Λ) := by simpa [iff] using no Λ l₂ (by within) x off
      have l₃ : twist ((m + 1 : ℕ) * t) (lat Q) ≤ twist t Λ := by grw [← l₁, twist_twist]; simp [add_mul, add_comm]
      have l₄ := sup_le l (twist_le Λ t₀.le)
      refine ⟨B ⊔ twist t Λ, ⟨le_sup_of_le_right l₃, l₄.trans l₂⟩, ?_⟩
      have e₁ : F (B ⊔ twist t Λ) (twist t Λ) = F B (twist t Λ) := by simp only [F, len_sup, len_sup_of_le (le_sup_left (a := twist t Λ))]
      have e₂ := add l₃ (twist_le Λ t₀.le) (by within)
      rw [add l₃ le_sup_right (by within), e₁]
      rw [show (m + 1 : ℕ) * t = t + m * t by push_cast; ring, ← twist_twist] at e₂ ⊢
      rw [add (twist_le _ t₀.le) l₁ (by within), zero t₀.le le (by within), zero t₀.le l₂ (by within)] at e₂
      linarith [show F M _ ≤ F X _ + _ from best M mem]
  obtain ⟨m, deep, m₀⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const t₀).eventually deep).and (eventually_gt_atTop 0)).exists
  obtain ⟨X, mem, l⟩ := grow m
  linarith [(iff ..).1 deep X mem.2, show 0 < m * t * ε * μ by positivity]

theorem Ground.exists_generating (h : Ground k k₀) {M Z : P → K.Mod Unit} {B} {s : ℝ} (g : Pure.Generates w Q A μ M B C ε δ (δ * ε)) (q : k Q) (a : ∀ y, k (A y))
    (bM : ∀ y, M y ≲ ball 0) (z : ∀ y, Spanned k (Z y)) (range : ∀ y, Z y ∈ Set.Icc (twist s (lat Q)) (twist (-s) (lat Q))) (near : (w fun y => gens (M y) (Z y ⊔ sub (A y))) ≤ δ * ε * μ)
    (near' : (w fun y => gens (Z y) (M y ⊔ sub (A y))) ≤ ε * μ) (Q₀ : 0 < rk Q) (μ₀ : 0 < μ) (t₀ : 0 < t) (e : 0 < ε) (δ₀ : 0 < δ) : ∃ X, Spanned k X ∧ X ≲ lat Q ∧
      (w fun y => gens (twist t X) (M y ⊔ sub (A y))) ≤ 5 * ε * μ ∧ (w fun y => gens (twist (t + C) (M y)) (X ⊔ sub (A y))) ≤ ε * μ := by
  obtain ⟨y⟩ := w.nonempty
  obtain ⟨r, lB, large⟩ := ((g.le.within.inf g.within).eventually.and (eventually_ge_atTop s)).exists
  replace lB : B ≤ twist (-r) (lat Q) := twist_le_iff.1 lB
  have le (y) : Z y ≤ twist (-r) (lat Q) := (range y).2.trans (by gcongr)
  have ge (y) : _ ≤ Z y ⊔ sub (A y) := le_sup_of_le_left (range y).1
  have top := (h.lat q).twist h (-r)
  obtain ⟨X, ⟨l₁, l₂⟩, x, best⟩ := h.exists_best w ((h.lat q).twist h s) top ((range y).1.trans (le y)) (by within) ge
    (fun y => by rw [inf_comm, sup_inf_assoc_of_le _ (le y), inf_comm]; exact (z y).sup (top.inf_sub h (a y))) (3 * ε * μ / rk Q)
    (by positivity : 0 < min (t * (δ * ε * μ)) (t * (ε * μ)))
  have bdd {N Y} (v : N ≲ lat Q) : Bdd fun y => len N (Y ⊔ (Z y ⊔ sub (A y))) := bdd_len (by within) fun y => le_sup_of_le_right (ge y)
  refine ⟨X, x, by within, (w.mono fun y => gens_trans _ (Z y) _ _ (by within [le y])).trans ?_, ?_⟩
  · have l := sup_le (twist_le X t₀.le) l₁
    have key := best _ ⟨le_sup_right, l.trans l₂⟩
    have split (y) := len_eq_of_le_left l (Z y ⊔ sub (A y)) (by within [ge y])
    simp only [split, w.map_add, ← len_add le_sup_right l (by within)] at key
    have a : len X (twist t X ⊔ twist s (lat Q)) ≤ t * rk Q := (len_le_mul_rk t₀.le le_sup_left).trans (by gcongr; simpa using l₂.within.span_le)
    have b := w.mono (f := fun y => t * gens (twist t X) (Z y ⊔ sub (A y))) (fun y => (le_len_sup_twist _ _ t₀.le).trans_eq (by congr 1; have := ge y; order))
      (by fun_prop) (bdd (N := X) (Y := twist t X ⊔ twist s (lat Q)) (by within))
    replace a := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 3 * ε * μ / rk Q)
    rw [mul_left_comm, div_mul_cancel₀ _ Q₀.ne'] at a
    rw [w.const_mul] at b; rw [w.map_add]
    nlinarith [min_le_right (t * (δ * ε * μ)) (t * (ε * μ))]
  · simp only [← twist_twist, ← gens_twist_sub (-t) (twist t _), twist_twist (-t), neg_add_cancel, twist_zero]
    refine g.onto _ ?_
    have key := best (B ⊓ twist (-t) X ⊔ X) ⟨le_sup_of_le_right l₁, sup_le (inf_le_of_left_le lB) l₂⟩
    have split (y) := len_sup_eq (B ⊓ twist (-t) X) X (Z y ⊔ sub (A y)) (by within [ge y])
    simp only [split, w.map_add] at key
    rw [len_sup_eq (B ⊓ twist (-t) X) X (twist s (lat Q)), sup_eq_left.2 l₁, ← len_sup_twist_eq_ker B X t₀.le] at key
    have b := w.mono (g := fun y => t * (gens B (M y ⊔ sub (A y)) + gens (M y) (Z y ⊔ sub (A y)))) (fun y => by
      refine (len_le_mul_gens t₀.le (le_sup_of_le_left (twist_le_iff.2 inf_le_right))).trans (mul_le_mul_of_nonneg_left ?_ t₀.le)
      exact (gens_mono inf_le_left le_sup_right).trans (gens_trans B (M y) _ _ (by within [bM y]))) (bdd (N := B ⊓ twist (-t) X) (Y := X) (by within))
    grw [w.const_mul, w.map_add, g.inside, near] at b
    rw [← gens_twist t, twist_twist, add_neg_cancel, twist_zero]
    refine le_of_mul_le_mul_left ((le_len_sup_twist _ _ t₀.le).trans (le_of_mul_le_mul_left ?_ (by positivity : 0 < 3 * ε * μ / rk Q))) t₀
    rw [show 3 * ε * μ / rk Q * (t * (δ * rk Q)) = 3 * (t * (δ * ε * μ)) by field_simp]
    linarith [min_le_left (t * (δ * ε * μ)) (t * (ε * μ))]

end SteinbergForms.Cover.Rational
