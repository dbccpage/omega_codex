import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.SiuInequality
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Main
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.TrivialUnits

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Topology GaussianTensorProducts.Product.Transfer Finset
open Filter hiding map map_map map_sup
open Chow (of)
open Powers (IsRuzsa)

variable {E E' E₀ E₁ I : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup E₀] [AddCommGroup E₁] {a N k m : ℕ} {Z : Numbers E a} {Y : Numbers E' N} {f : E →+ E'}
  {A b x : Chow E}

variable (E) in
def degree (k : ℕ) : Submodule ℝ (Chow E) := .span ℝ (of '' {P | IsPolytope P}) ^ k

instance : SetLike.GradedMonoid (degree E) := Submodule.nat_power_gradedMonoid _

theorem free_mem : IsFree x → x ∈ degree E 1 | ⟨P, p, _, e⟩ => (pow_one (M := Submodule ℝ (Chow E)) _).ge (Submodule.subset_span ⟨P, p, e⟩)

theorem pow_mem_degree (h : IsFree x) (k : ℕ) : x ^ k ∈ degree E k := by simpa using SetLike.pow_mem_graded k (free_mem h)

theorem prod_mem_degree {s : Finset I} {x : I → Chow E} (h : ∀ i, x i ∈ degree E k) : ∏ i ∈ s, x i ∈ degree E (#s * k) := by
  simpa using SetLike.prod_mem_graded (degree E) (fun _ => k) x (F := s) fun i _ => h i

theorem toric_mem {D : Val E → ℝ} : IsToric D → of D ∈ degree E 1
  | ⟨_, _, p, q, e⟩ => e ▸ Chow.of_sub p.toric q.toric ▸ sub_mem (free_mem (free_of p)) (free_mem (free_of q))

theorem num_degree (Z : Numbers E a) (m : x ∈ degree E k) (ne : k ≠ a) : Z.num x = 0 := by
  rw [degree, Submodule.span_pow] at m
  refine (Submodule.span_le (p := Z.num.ker)).2 (fun _ m => ?_) m
  obtain ⟨g, mem, rfl⟩ := Set.mem_pow_iff_prod.1 m
  choose P _ e using mem
  simpa [e] using Z.graded P ne

theorem free_under (h : IsFree A) (k : IsFree b) : Under A (A + b) ∧ Under b (A + b) := ⟨.left h.nef k.nef, .right h.nef k.nef⟩

theorem under_trans (h : Under A b) (k : Under b x) : Under A x := ⟨h.1, sub_add_sub_cancel x b A ▸ add_mem k.2 h.2⟩

theorem under_sum {s : Finset I} {x : I → Chow E} (h : ∀ i, x i ∈ nef E) {i} (m : i ∈ s) : Under (x i) (∑ i ∈ s, x i) := by
  classical exact add_sum_erase s x m ▸ .left (h i) (sum_mem fun _ _ => h _)

theorem under_prod {s : Finset I} {x y : I → Chow E} (h : ∀ i, Under (x i) (y i)) : Under (∏ i ∈ s, x i) (∏ i ∈ s, y i) :=
  prod_hom_rel (.refl (one_mem _)) fun i _ _ => (h i).mul

theorem under_map (f : E →+ E') (h : Under A b) : Under (Chow.map f A) (Chow.map f b) :=
  have l := (Subsemiring.closure_le (t := (nef E').comap (Chow.map f).toRingHom)).2 (Set.image_subset_iff.2 fun _ (p : IsPolytope _) => ((free_of p).map f).nef)
  ⟨l h.1, map_sub (Chow.map f) b A ▸ l h.2⟩

structure Covers (Y : Numbers E' N) (Z : Numbers E a) (f : E →+ E') : Prop where
  pos : 0 < a
  le : a ≤ N
  big : ∃ A, IsFree A ∧ 0 < top Z A
  ruzsa : IsRuzsa Y Z f

namespace Covers
variable (h : Covers Y Z f)
include h

theorem exists_eq {x} (m : x ∈ degree E' k) (e : N = a + k) : ∃ c, ∀ z, Y.num (Chow.map f z * x) = c * Z.num z := by
  subst e
  obtain ⟨_, ⟨A, p, z, rfl⟩, big⟩ := h.big
  rw [degree, Submodule.span_pow] at m
  refine Submodule.span_induction (fun x m => ?_) ⟨0, by simp⟩ (fun _ _ _ _ ⟨c, u⟩ ⟨d, v⟩ => ⟨c + d, by simp [mul_add, add_mul, u, v]⟩)
    (fun t _ _ ⟨c, u⟩ => ⟨t * c, by simp [u, mul_assoc]⟩) m
  obtain ⟨g, mem, rfl⟩ := Set.mem_pow_iff_prod.1 m
  choose P q e using mem
  simpa only [e] using Powers.exists_projection Y Z f h.pos p z big h.ruzsa q

theorem null {z} (m : z ∈ degree E a) (e : Z.num z = 0) (x) : Y.num (Chow.map f z * x) = 0 := by
  refine LinearMap.congr_fun (Chow.linearMap_ext (f := Y.num ∘ₗ .mulLeft ℝ (Chow.map f z)) (g := 0) fun k P p => ?_) x
  have l : ∏ i, of (P i) ∈ degree E' k := by simpa using prod_mem_degree (s := univ) fun i => toric_mem (p i).toric
  obtain k | k := eq_or_ne (a + k) N
  · simpa [e] using (h.exists_eq l k.symm).choose_spec z
  refine num_degree Y (SetLike.mul_mem_graded (Submodule.map_le_iff_le_comap.1 ((Submodule.map_pow _ (Chow.map f) a).trans_le (?_ : _ ≤ degree E' a)) m) l) k
  refine pow_le_pow_left' ?_ a
  rw [Submodule.map_span_le]
  exact Set.forall_mem_image.2 fun _ p => Submodule.subset_span ⟨_, IsPolytope.comp p f, (Chow.map_of _ (IsPolytope.toric p)).symm⟩

theorem tendsto (e : N = a + k) {R} : IsFree x → IsFree R →
    Tendsto (fun t : ℕ => top Y ((t : ℝ) • Chow.map f x + R) / t ^ a) atTop (𝓝 (N.choose a * Y.num (Chow.map f x ^ a * R ^ k))) := by
  subst e
  obtain ⟨_, ⟨A, p, z, rfl⟩, big⟩ := h.big
  rintro ⟨Q, q, q0, rfl⟩ ⟨R, r, r0, rfl⟩
  simpa only [Powers.of_nsmul_real q, map_smul, map_pow, top] using h.ruzsa.tendsto h.pos p z big q r q0 r0

theorem vanish (fr : IsFree A) (x) : Y.num (Chow.map f A ^ (a + 1) * x) = 0 := by
  induction x using Chow.induction with
  | add x y a b => simp [mul_add, a, b]
  | prod c k P p =>
  rw [mul_smul_comm, map_smul]
  refine smul_eq_zero_of_right _ ?_
  obtain ⟨Q, q, -, eq⟩ := fr.map f
  by_cases! e : N ≠ a + (k + 1)
  · simpa [Fin.prod_univ_add, eq] using Y.graded (Fin.append (fun _ : Fin (a + 1) => Q) P) (by omega)
  have r : IsFree (∑ i, of (P i)) := .sum (free_of <| p ·)
  have lim := (h.tendsto e fr r).div_atTop tendsto_natCast_atTop_atTop
  have u := Under.prod (s := univ) fun i => under_sum (of_mem_nef <| p ·) (mem_univ i)
  replace fr := fr.map f
  generalize ∑ i, of (P i) = R, Chow.map f A = A at *
  refine le_antisymm (ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun t z => ?_)) (by rw [pow_succ', mul_assoc]; exact fr.mul_nonneg Y (mul_mem (pow_mem fr.nef _) u.1))
  obtain ⟨x, y⟩ := free_under (fr.nat t) r
  have i := (fr.nat t).mul_le Y ((Under.refl (pow_mem x.1 a)).mul u)
  have j := (fr.nat t).mul_le Y ((x.pow a).mul (y.pow k))
  have l := r.mul_nonneg Y (pow_mem ((fr.nat t).add r).nef (a + k))
  rw [div_div, le_div_iff₀' (by positivity), top, show _ ^ N = _ from (congrArg _ e).trans (pow_succ' ((t : ℝ) • A + R) (a + k)), add_mul, map_add]
  rw [card_fin, ← mul_assoc, ← pow_succ', smul_pow, smul_mul_assoc, map_smul, pow_succ] at i
  exact (i.trans (pow_add ((t : ℝ) • A + R) a k ▸ j)).trans (le_add_of_nonneg_right l)

theorem vanish_mul {y B} (fr : IsFree A) (u : Under y (B ^ a)) (free : IsFree B) {x} (n : x ∈ nef E') : Y.num (Chow.map f (A * y) * x) = 0 := by
  have z := h.vanish (fr.add free) x
  rw [pow_succ', mul_assoc] at z; nth_rw 1 [map_add] at z
  rw [add_mul, map_add, ← map_pow] at z
  rw [map_mul (Chow.map f), mul_assoc]
  linarith [(fr.map f).mul_le Y ((under_map f u).mul (.refl n)), (fr.map f).mul_le Y ((under_map f ((free_under fr free).2.pow a)).mul (.refl n)),
    (fr.map f).mul_nonneg Y (mul_mem (under_map f u).1 n), (free.map f).mul_nonneg Y (mul_mem (under_map f (.refl (pow_mem (fr.add free).nef a))).1 n)]

theorem num_map (l : a < N) (z) : Y.num (Chow.map f z) = 0 := LinearMap.congr_fun (Chow.linearMap_ext (f := Y.num ∘ₗ (Chow.map f).toLinearMap) (g := 0) fun k _ =>
  Powers.map_prod_eq_of_pow fun P p _ => by
    obtain e | e := eq_or_ne k N
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (e ▸ l : a + 1 ≤ k)
      simpa [pow_add] using h.vanish (free_of p) (Chow.map f (of P) ^ j)
    · simpa using num_degree Y (pow_mem_degree ((free_of p).map f) k) e) z

theorem leads (e : N = a + k) {R} (r : IsFree R) {z} (ne : Y.num (Chow.map f z * R ^ k) ≠ 0) : Leads Z Y f := by
  obtain ⟨⟨c, eq⟩, A, fr, big⟩ := And.intro (h.exists_eq (pow_mem_degree r k) e) h.big
  have pos : 0 < c := lt_of_le_of_ne' (nonneg_of_mul_nonneg_left (by
    rw [top, ← eq, map_pow, ← mul_pow_sub_one h.pos.ne', mul_assoc]; exact (fr.map f).mul_nonneg Y (mul_mem (pow_mem (fr.map f).nef _) (pow_mem r.nef _))) big)
    (left_ne_zero_of_mul (eq z ▸ ne))
  exact ⟨R, r, N.choose a * c, mul_pos (mod_cast Nat.choose_pos h.le) pos, fun x fr => by simpa only [← map_pow, eq, mul_assoc, top] using h.tendsto e fr r⟩

theorem comap (g : E₀ →+ E) (big : ∃ A, IsFree A ∧ 0 < top (Z.comap g) A) : Covers Y (Z.comap g) (f.comp g) := ⟨h.pos, h.le, big, fun P Q R p q r p0 q0 r0 => by
  have := h.ruzsa _ _ _ (p.comp g) (q.comp g) r (fun _ => p0 _) (fun _ => q0 _) r0
  simpa only [← Chow.map_of _ p.toric, ← Chow.map_of _ q.toric, Numbers.comap_num, map_pow, map_add, Square.map_map] using this⟩

end Covers

section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Powers
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {K : SubField Ω} [Volume.Exact K] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Powers.Flow K}
  (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable Variety.late (𝓚.ruler R)) (e : 𝓢.D = N)

theorem covers_factor (j) (pos : 0 < (𝓕 j).d) (le : (𝓕 j).d ≤ N) : Covers (𝓚.numbers 𝓢 e) (𝓕 j).numbers (.single (fun j => (𝓕 j).E) j) :=
  ⟨pos, le, ⟨_, free_of (R j).polytope, (div_pos_iff_of_pos_right (by positivity)).1 (R j).big⟩, fun P Q T p q t p0 q0 t0 big => by
    have := 𝓚.vol_le_ratio 𝓢 e j p q t p0 q0 t0 (div_pos big (by positivity))
    simp only [Volume.vol, Chow.of_add (isPolytope_lift p).toric t.toric, Chow.of_add (isPolytope_lift q).toric t.toric, Chow.of_add p.toric q.toric] at this
    rw [Chow.map_of _ p.toric, Chow.map_of _ q.toric]
    exact ((div_le_iff₀ (by positivity)).1 this).trans_eq (by unfold Powers.lift; field_simp)⟩

theorem lead_pos {i} (pos : 0 < (𝓕 i).d) (dim : N = (𝓕 i).d + k) (base : 𝓚.HasBase i k) :
    0 < (𝓚.numbers 𝓢 e).num (Chow.map (.single (fun j => (𝓕 j).E) i) (of (R i).Q) ^ (𝓕 i).d * (∑ j, Chow.map (.single (fun j => (𝓕 j).E) j) (of (R j).Q)) ^ k) := by
  have lim := (covers_factor 𝓚 𝓢 e i pos (by omega)).tendsto dim (free_of (R i).polytope) (.sum (s := univ) fun j => (free_of (R j).polytope).map (.single (fun j => (𝓕 j).E) j))
  subst dim
  obtain ⟨c, p, l⟩ := Compositum.exists_leading 𝓢 e base (by omega)
  have := one_pos.trans_le <| le_of_tendsto_of_tendsto (by simpa using l 1 one_pos 1 one_pos) ((lim.div_const c).div_const (((𝓕 i).d + k).factorial : ℝ)) <|
    (eventually_gt_atTop 0).mono fun t z => by
      have q (j) := (isPolytope_lift (R j).polytope).toric
      have := Compositum.hull_along_mul (i := i) 𝓢 e (t := t) (Λ := c * t ^ (𝓕 i).d) (by positivity) one_pos (by positivity)
      simp only [Rat.cast_one, one_smul, Rat.cast_natCast, Powers.Flow.along_one] at this
      beta_reduce
      grw [this, min_le_left, Volume.vol, show Powers.lift i ((t : ℝ) • (R i).Q) = (t : ℝ) • Powers.lift i (R i).Q from rfl, Chow.of_add ((q i).natCast_smul t) (.sum fun j _ => q j),
        Chow.of_sum fun j _ => q j, Chow.of_natCast_smul (q i)]
      simp only [Chow.map_of _ (R _).polytope.toric]; unfold Powers.lift top; exact le_of_eq (by ring)
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right p).1 ((div_pos_iff_of_pos_right (by positivity)).1 this)) (by positivity)

end

variable [Fintype I] [DecidableEq I] {f : I → E →+ E'}

theorem pos_prod (h : ∀ i, Covers Y Z (f i)) (dim : a = m + 2) (p : IsFree b) (q : IsFree A) {B} (e : ∀ i, Chow.map (f i) b = B)
    (pos : 0 < Y.num (B ^ 2 * (∑ i, Chow.map (f i) A) ^ (Fintype.card I * m))) : 0 < Y.num (B ^ 2 * ∏ i, Chow.map (f i) A ^ m) := by
  simp only [sum_pow_eq_sum_piAntidiag, mul_sum, ← nsmul_eq_mul (α := Chow E'), mul_smul_comm, map_sum, map_nsmul] at pos
  obtain ⟨k, mem, pos⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt pos)
  replace pos := lt_of_nsmul_lt_nsmul_right _ ((nsmul_zero _).trans_lt pos)
  have le (i) : k i ≤ m := not_lt.1 fun l => pos.ne' <| by
    obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_lt l
    refine .trans (congrArg _ ?_) ((h i).vanish_mul (y := A ^ m * b ^ 2) q (by rw [dim, pow_add]; exact ((free_under q p).1.pow m).mul ((free_under q p).2.pow 2))
      (q.add p) (mul_mem (pow_mem (q.map (f i)).nef j) (prod_mem (t := univ.erase i) fun j _ => pow_mem (q.map (f j)).nef (k j))))
    rw [← mul_prod_erase _ _ (mem_univ i), eq, ← e i]; simp only [map_mul, map_pow]; ring
  simpa only [fun i => (sum_eq_sum_iff_of_le fun i _ => le i).1 ((mem_piAntidiag.1 mem).1.trans (by simp)) i (mem_univ i)] using pos

theorem Covers.leads_prod {i} (h : Covers Y Z (f i)) (e : N = a + #(univ.erase i) * m) (p : IsFree b) (q : IsFree A)
    (pos : 0 < Y.num (Chow.map (f i) b ^ 2 * ∏ j, Chow.map (f j) A ^ m)) : Leads Z Y (f i) := by
  refine h.leads e (.sum (s := univ) fun j => q.map (f j)) (z := b * (b * A ^ m)) (pos.trans_le ?_).ne'
  rw [← mul_prod_erase _ _ (mem_univ i), pow_mul']
  simp only [sq, map_mul, map_pow, mul_assoc]
  exact (p.map _).mul_le Y ((Under.refl (p.map _).nef).mul ((Under.refl (pow_mem (q.map _).nef _)).mul (.prod fun j => (under_sum (fun j => (q.map (f j)).nef) (mem_univ j)).pow m)))

structure IsProduct (Y : Numbers E' N) (Z : Numbers E a) (m : ℕ) (β : E₀ →+ E) (f : I → E →+ E') : Prop where
  dim : a = m + 2
  total : N = 2 + Fintype.card I * m
  covers (i) : Covers Y Z (f i)
  same (i j z x) : Y.num (Chow.map (f i) (Chow.map β z) * x) = Y.num (Chow.map (f j) (Chow.map β z) * x)
  flat {b : Chow E₀} : IsFree b → ∀ i x, Y.num (Chow.map (f i) (Chow.map β b) ^ 3 * x) = 0
  pos : ∃ b A, IsFree b ∧ IsFree A ∧ ∀ i, 0 < Y.num (Chow.map (f i) (Chow.map β b) ^ 2 * ∏ j, Chow.map (f j) A ^ m)

namespace IsProduct
variable {β : E₀ →+ E} (h : IsProduct Y Z m β f)
include h

theorem dim_eq (i : I) : N = a + #(univ.erase i) * m := by rw [h.total, Fintype.card, ← card_erase_add_one (mem_univ i)]; linarith [h.dim]

theorem leads (i) : Leads Z Y (f i) := let ⟨_, _, p, q, l⟩ := h.pos; (h.covers i).leads_prod (h.dim_eq i) (p.map β) q (l i)

theorem degree_pos {b K i} (p : IsFree b) (pos : 0 < Y.num (Chow.map (f i) (Chow.map β b) ^ 2 * ∏ j, Chow.map (f j) A ^ m)) (fr : IsFree K) (u : Under A K) :
    0 < Z.num (Chow.map β b ^ 2 * K ^ m) ∧ ∃ c > 0, ∀ z, Y.num (Chow.map (f i) z * ∏ j ∈ univ.erase i, Chow.map (f j) K ^ m) = c * Z.num z := by
  obtain ⟨c, e⟩ := (h.covers i).exists_eq (prod_mem_degree (s := univ.erase i) fun j => pow_mem_degree (fr.map (f j)) m) (h.dim_eq i)
  replace p := p.map β
  have z : 0 ≤ Z.num (Chow.map β b ^ 2 * K ^ m) := by rw [sq, mul_assoc]; exact p.mul_nonneg Z (mul_mem p.nef (pow_mem fr.nef m))
  have l : 0 < c * Z.num (Chow.map β b ^ 2 * K ^ m) := pos.trans_le <| by
    simp only [← e, sq, map_mul, map_pow, mul_assoc, mul_prod_erase _ (fun j => Chow.map (f j) K ^ m) (mem_univ i)]
    exact (p.map _).mul_le Y ((Under.refl (p.map _).nef).mul (under_prod fun i => (under_map _ u).pow m))
  exact ⟨pos_of_mul_pos_right l (pos_of_mul_pos_left l z).le, c, pos_of_mul_pos_left l z, e⟩

theorem exists_degree : ∃ b A, IsFree b ∧ IsFree A ∧ ∀ {K}, IsFree K → Under A K → ∀ i, 0 < Z.num (Chow.map β b ^ 2 * K ^ m) ∧
    ∃ c > 0, ∀ z, Y.num (Chow.map (f i) z * ∏ j ∈ univ.erase i, Chow.map (f j) K ^ m) = c * Z.num z :=
  let ⟨b, A, p, q, l⟩ := h.pos; ⟨b, A, p, q, fun fr u i => h.degree_pos p (l i) fr u⟩

omit [DecidableEq I] in
theorem comap {g : E₁ →+ E'} {f' : I → E →+ E₁} (e : ∀ i, g.comp (f' i) = f i) : IsProduct (Y.comap g) Z m β f' := by
  have k (i x) : Chow.map g (Chow.map (f' i) x) = Chow.map (f i) x := by rw [Square.map_map, e]
  refine ⟨h.dim, h.total, fun i => { h.covers i with ruzsa := ?_ }, ?_, ?_, ?_⟩ <;> simp only [IsRuzsa, Numbers.comap_num, map_mul, map_pow, map_add, map_prod, k]
  exacts [fun P Q R p q r a b c => Chow.map_of g r.toric ▸ (h.covers i).ruzsa P Q _ p q (r.comp g) a b fun _ => c _, fun _ _ _ _ => h.same ..,
    fun p _ _ => h.flat p .., h.pos]

end IsProduct

open Period.Over in
theorem Transfers.mem_trivialUnits [Module ℚ E] [Module ℚ E'] {f : E →+ E'} {d e} (h : Transfers Z Y d f) (big : ∃ A, IsFree A ∧ 0 < top Z A) (dim : a = e + 1) (dim' : N = d + 1) {v} :
    v ∈ trivialUnits Z → f v ∈ trivialUnits Y := by
  rintro ⟨D, null, le⟩
  obtain ⟨A, -, C, below⟩ := h.exists_below big dim 0
  have eq {E : Type} [AddCommGroup E] (v : E) : (fun G : Val E => |G v|)⁺ = fun G => |G v| := posPart_eq_self.2 fun _ => abs_nonneg _
  replace below := @below v 0 ⟨by fun_prop, fun p => by
    simpa [eq] using IsNull.num_le null (isPolytope_abs v).toric .zero (by rwa [zero_add]) (pow_mem (of_mem_nef p) e)⟩
  refine ⟨_, ⟨(isPolytope_abs (f v)).toric, fun _ => abs_nonneg _, Powers.Vol.num_eq_zero Y (fun _ => abs_nonneg _) fun m k H p => ⟨0, .zero, ?_⟩⟩, fun _ => le_rfl⟩
  simpa [eq, show m = d by omega] using below.le p

end FormsAsCovers.Summit.Square
