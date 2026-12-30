import Gln.GaussianModel.RankTwo.Leaf.Tube.Product
import Gln.GaussianModel.RankTwo.Leaf.Jensen.GenericPointsOfDiscs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Polynomial Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}
  (V : Place 𝓕 K) {T : τ → Qbar[X] → Qbar[X]} {v v' : ℕ} {π π' α : Qbar} {ε ε' : ℝ}

namespace Tube
variable {s t t' : ℝ}

structure Order (t : ℝ) (x : τ → Qbar) : Prop where
  adm : Adm x
  le : ∀ᶠ i in τ.𝒰, V.abs (x i) ≤ V.radius (t * τ.N i)

instance : SumClosed (Order V t) where
  congr h e := ⟨SumClosed.congr h.1 e, (h.2.and e).mono fun _ h => h.2 ▸ h.1⟩
  neg h := ⟨SumClosed.neg h.1, by simpa using h.2⟩
  long_sum {ι s f} k h := by
    refine ⟨SumClosed.long_sum k fun x m => (h x m).1, (τ.𝒰.em fun i => (s i).Nonempty).elim (fun n => ?_) fun n => n.mono fun i n => ?_⟩
    · obtain ⟨x, m⟩ := (n.mono fun i n => have ⟨u, m, l⟩ := V.ultra.finset_image_add_of_nonempty (f i) n
        show ∃ x, (∃ u ∈ s i, f i u = x) ∧ V.abs (∑ u ∈ s i, f i u) ≤ V.abs x from ⟨_, ⟨u, m, rfl⟩, l⟩).choice
      exact (m.and (h x (m.mono fun _ => And.left)).2).mono fun _ h => h.1.2.trans h.2
    · rw [Finset.not_nonempty_iff_eq_empty.1 n, sum_empty, map_zero]; exact (V.radius_pos _).le

instance : PolyClosed (Order V 0) where
  one := ⟨RingClosed.one, by simp⟩
  mul h k := ⟨RingClosed.mul h.1 k.1, (h.2.and k.2).mono fun i h => by simp at h ⊢; grw [h.1, h.2]; simp⟩
  choose s k := ⟨.choose s k, .of_forall fun _ => by simpa using V.abs_intCast_le (_ : ℕ)⟩

theorem powers (h : V.abs α ≤ 1) : Powers (Order V 0) α := fun _ s =>
  ⟨.pow _ s, .of_forall fun _ => by simpa using pow_le_one₀ (V.abs.nonneg _) h⟩

theorem oper_mem_ball (h : Entries (Order V s) (operMatrix (fun i => Nat.card κ * Width.N τ i) (fun i => Nat.card ι * Width.N τ i) T)) {x}
    (m : x ∈ (ball 0 : K.Mod ι)) : sub.onMap (V.polys.oper ι κ T) x ∈ (ball s : K.Mod κ) := by
  cases nonempty_fintype ι
  rw [← Acts.map_oper, mem_ball_iff]; intro k'
  simp only [Acts.oper, Acts.op_apply, ← sum_fn]
  refine sum_mem fun k _ => ?_
  have e := h.part (.monomials _ ι) (.monomials _ κ) k' k
  refine V.integral (e.mono fun _ => Order.adm) ?_ (by rw [Hom.map_graph]; exact Lin.Map.mem_image.2 ⟨_, mem_ball_iff.1 m k, rfl⟩)
  generalize Space.part (.monomials (.N τ) ι) (.monomials (.N τ) κ) (operMatrix _ _ T) k' k = a at e
  by_contra n
  obtain ⟨y, l⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i n =>
    show ∃ y, (∃ u v, a i u v = y) ∧ ¬V.abs y ≤ V.radius (s * τ.N i) by unfold Place.radius; grind).choice
  obtain ⟨i, a, b⟩ := (l.and (e (l.mono fun _ => And.left)).le).exists
  exact a.2 b

structure Integral (t : ℝ) (T : τ → Qbar[X] → Qbar[X]) : Prop where
  oper : IsOper Adm T
  le {j : τ → ℕ} (k : τ → ℕ) : Short j → ∀ᶠ i in τ.𝒰, V.abs ((T i (X ^ j i)).coeff (k i)) ≤ V.radius (t * (j i - k i))

theorem Integral.id (t) : Integral V t fun _ p => p := ⟨.id, fun k _ => .of_forall fun i => by
  rw [coeff_X_pow]; split <;> simp [*, (V.radius_pos _).le]⟩

def discLat (v : ℕ) (π : Qbar) : K.Mod (Fin v) := (sub.onMap (V.polys.affine (Fin v) π 0)).preimage (ball 0)

theorem ne_zero_of_abs (h : V.abs π = V.radius t) : π ≠ 0 := V.abs.pos_iff.1 (h ▸ V.radius_pos t)

variable {V} in
theorem Integral.mem (h : Integral V t T) (a : V.abs π = V.radius t) (a' : V.abs π' = V.radius t')
    (l : ∀ i p, ∀ k < v' * τ.N i, (T i p).coeff k ≠ 0 → s * τ.N i ≤ (t' - t) * k) {x} (m : x ∈ discLat V v π) :
    sub.onMap (V.polys.oper (Fin v) (Fin v') T) x ∈ twist s (discLat V v' π') := by
  have e : twist s (discLat V v' π') = (sub.onMap (V.polys.affine (Fin v') π' 0)).preimage (ball s) := by
    simp only [discLat, Lin.Map.preimage, ← Hom.map_graph]; simp [-Hom.map_graph]
  have i : x = (V.polys.map sub).affine _ π⁻¹ 0 ((V.polys.map sub).affine _ π 0 x) := by
    rw [Acts.affine_affine _ (.adm _) (.adm _) (.adm _) (.adm _), mul_inv_cancel₀ (ne_zero_of_abs V a), mul_zero, add_zero, Acts.affine,
      Acts.map_oper, ← Acts.affine, Acts.affine_one]; simp
  rw [e, Lin.Map.mem_preimage, i, Acts.affine, ← Acts.map_oper, ← Acts.map_oper, Acts.oper_affine _ h.oper (.adm _) (.adm _)]
  have o := h.oper.comp (.affine (.adm π⁻¹) (.adm 0))
  rw [Acts.oper_oper_cut _ (.affine (.adm _) (.adm _)) o, Acts.affine, Acts.map_oper, Acts.map_oper]
  refine oper_mem_ball V (.of_nat (fun i u j => ((T i ((X ^ j).comp (C π⁻¹ * X + C 0)) %ₘ X ^ (Nat.card (Fin v') * Width.N τ i)).comp (C π' * X + C 0)).coeff u)
    fun k j b c => ?_) (Lin.Map.mem_preimage.1 m)
  have q : Short j := ((Width.Linear.short (Q := .N τ)).mul _).mono (c.mono fun _ => le_of_lt)
  refine ⟨(((IsOper.affine (.adm π') (.adm 0)).comp ((IsOper.cut _).comp o)).2 (.X_pow q)).2 k, ?_⟩
  filter_upwards [h.le k q, b] with i h b
  have c (p : Qbar[X]) : (p %ₘ X ^ (Nat.card (Fin v') * Width.N τ i)).coeff (k i) = p.coeff (k i) := by
    rw [modByMonic_eq_sub_mul_div, coeff_sub, coeff_X_pow_mul', ite_eq_right b.not_ge, sub_zero]
  rw [C_0, add_zero, add_zero, comp_C_mul_X_coeff, c, X_pow_comp, mul_pow, ← C_pow, C_mul', (‹Integral V t T›.oper.linear i).map_smul, coeff_smul]
  by_cases z : (T i (X ^ j i)).coeff (k i) = 0
  · simp [z, (V.radius_pos _).le]
  simp only [smul_eq_mul, map_mul, map_pow, map_inv₀]
  grw [h]
  simp only [a, a', ← V.radius_neg, V.radius_pow, ← V.radius_add, V.radius_le_radius]
  linarith [l i _ _ (by simpa using! b) z]

theorem discLat_le (a : V.abs π = V.radius t) (a' : V.abs π' = V.radius t') (p : s ≤ 0) (l : s ≤ v * (t' - t)) :
    discLat V v π ≤ twist s (discLat V v π') := fun x m => by
  simpa using (Integral.id V t).mem (v' := v) (s := s) a a' (fun i _ k b _ => by
    have : (k : ℝ) < v * τ.N i := mod_cast b
    obtain c | c := le_total t t' <;> nlinarith [k.cast_nonneg (α := ℝ), (τ.N i).cast_nonneg (α := ℝ)]) m

theorem exists_chinese (a : V.abs π = V.radius t) (B : Finset Qbar) (l : V.abs α ≤ V.radius t) (d : ∀ β ∈ B, V.abs (α - β) = V.radius t) (e : 0 ≤ ε)
    (e' : 0 ≤ ε') : ∃ T, Integral V t T ∧ (∀ i p k, (T i p).coeff k ≠ 0 → k < (ε + #B * ε') * τ.N i) ∧
    (∀ i p, (Width.N τ).root α ε i ∣ p - T i p) ∧ ∀ β ∈ B, ∀ i p, (Width.N τ).root β ε' i ∣ T i p := by
  have n := ne_zero_of_abs V a
  have r := V.radius_pos t
  have P {β} (l : V.abs β ≤ V.radius t) : Powers (Order V 0) (β / π) := powers V (by rwa [map_div₀, a, div_le_one r])
  have P' (β) (m : β ∈ B) : Powers (Order V 0) (β / π) := by simpa [sub_div] using (P l).sub (P (d β m).le)
  have f := IsMonic.root (Q := .N τ) (P l) e
  have g := IsMonic.equation (Q := .N τ) P' fun _ _ => e'
  obtain ⟨u, w, -, W, b⟩ := Bezout.root_equation (Q := .N τ) (t := ε) (ε := fun _ => ε') (P l) P' fun β m =>
    have : V.abs (α / π - β / π) = 1 := by rw [← sub_div, map_div₀, d β m, a, div_self r.ne']
    ⟨fun h => by simp [h] at this, powers V (by simp [this])⟩
  have o := (IsOper.mul g.poly).comp (f.rem.comp (.mul W))
  have m : Order V 0 ≤ Adm := fun _ => Order.adm
  have A {f} (h : IsPoly (Order V 0) f) : IsPoly Adm f := ⟨h.1, fun n => (h.2 n).adm⟩
  have D {β ε i q} (h : (Width.N τ).root (β / π) ε i ∣ q) : (Width.N τ).root β ε i ∣ q.comp (C π⁻¹ * X) := by
    obtain ⟨q, rfl⟩ := h
    rw [mul_comp, Width.root, Width.root, pow_comp]
    exact (pow_dvd_pow_of_dvd ⟨C π⁻¹, by simp [div_eq_mul_inv]; ring⟩ _).mul_right _
  refine ⟨fun i p => ((Width.N τ).equation B (· / π) (fun _ => ε') i * (w i * p.comp (C π * X) %ₘ (Width.N τ).root (α / π) ε i)).comp (C π⁻¹ * X),
    ⟨?_, fun {j} k s => ((o.2 (.X_pow s)).2 k).le.mono fun i h => ?_⟩, fun i p k h => ?_, fun i p => ?_,
    fun β m i p => D ((dvd_prod_of_mem (fun β => (Width.N τ).root (β / π) ε' i) m).mul_right _)⟩
  · exact ((IsOper.affine (.adm π⁻¹) (.adm 0)).comp ((IsOper.of_monomials o.1 fun _ s => A (o.2 (.X_pow s))).comp (.affine (.adm π) (.adm 0)))).congr (by simp)
  · rw [comp_C_mul_X_coeff, X_pow_comp, mul_pow, ← C_pow, C_mul', (o.linear i).map_smul, coeff_smul]
    simp only [smul_eq_mul, map_mul, map_pow, map_inv₀]
    grw [h]
    simp only [a, ← V.radius_neg, V.radius_pow, ← V.radius_add, V.radius_le_radius]; linarith
  · rw [comp_C_mul_X_coeff] at h
    have := (le_degree_of_ne_zero (left_ne_zero_of_mul h)).trans_lt (Acts.degree_mul_lt_add (k := #B * (Width.N τ).len ε' i) (n := (Width.N τ).len ε i)
      ((natDegree_prod_le ..).trans (by simp [Width.root])) ((degree_modByMonic_lt _ (f.monic i)).trans_eq (by simp [Width.root])))
    refine (Nat.cast_lt.2 (Nat.cast_lt.1 this)).trans_le ?_
    have z {ε : ℝ} (e : 0 ≤ ε) : (Width.N τ).len ε i ≤ ε * τ.N i := Nat.floor_le (by positivity)
    push_cast; grw [z e, z e']; linarith
  · have : p = (p.comp (C π * X)).comp (C π⁻¹ * X) := by simp [comp_assoc, ← mul_assoc, ← C_mul, n]
    nth_rw 1 [this]; rw [← sub_comp]
    generalize p.comp (C π * X) = q
    refine D ⟨u i * q + (Width.N τ).equation B (· / π) (fun _ => ε') i * (w i * q /ₘ (Width.N τ).root (α / π) ε i), ?_⟩
    rw [modByMonic_eq_sub_mul_div]; linear_combination -q * b i

theorem oper_mem_kernel (h : IsOper Adm T) (e : 0 ≤ ε)
    (d : ∀ i (p : Qbar[X]), p.degree < (v * τ.N i : ℕ) → (T i p).degree < (v' * τ.N i : ℕ) ∧ (Width.N τ).root α ε i ∣ T i p) (x) :
    V.polys.oper (Fin v) (Fin v') T x ∈ V.emb (𝒜.zeros v' α ε) := by
  have q := IsMonic.root (Q := .N τ) (.adm α) e
  rw [V.models.zeros, Acts.kernel_eq _ (.adm _) e, Acts.multiples, Acts.polys_eq_top _ (by simp), top_inf_eq, Lin.Map.mem_preimage, Acts.rem,
    Acts.oper_oper_cut _ q.rem h, ← Acts.oper_congr_cut _ .zero (.of_forall fun i p l => ?_)]
  · simp
  obtain ⟨a, b⟩ := d i p (by simpa using! l)
  rw [cut_eq_self (p := T i p) (by simpa using! a), (modByMonic_eq_zero_iff_dvd (q.monic i)).2 b]

theorem onMap_mem {f : K.Map ι κ} {Z : K.Sub κ} (h : ∀ x, f x ∈ Z) (x) : sub.onMap f x ∈ sub Z := by
  have : sub f.range ≤ sub Z := sub_le_sub_iff_le.2 (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (h x))
  exact this (by simp)

theorem degree_lt_of_coeff {p : Qbar[X]} {i} (h : ∀ k, p.coeff k ≠ 0 → k < s * τ.N i) (l : s ≤ v) : p.degree < (v * τ.N i : ℕ) :=
  (degree_lt_iff_coeff_zero ..).2 fun k b => by_contra fun n => (h k n).not_ge (by grw [l]; exact mod_cast b)

theorem sub_mem_kernel (h : IsOper Adm T) (e : 0 ≤ ε) (c : ∀ i p k, (T i p).coeff k ≠ 0 → k < s * τ.N i) (l : s ≤ v)
    (d : ∀ i p, (Width.N τ).root α ε i ∣ p - T i p) (x) : x - V.polys.oper (Fin v) (Fin v) T x ∈ V.emb (𝒜.zeros v α ε) := by
  have := oper_mem_kernel V (v' := v) (IsOper.id.sub h) e (fun i p b =>
    ⟨(degree_sub_le ..).trans_lt (max_lt b (degree_lt_of_coeff (c i p) l)), d i p⟩) x
  rw [Acts.oper_sub _ .id h] at this; simpa using this

theorem le_sup_of_map {f : K.Map ι ι} {Z : K.Sub ι} {L M : K.Mod ι} (h : ∀ x, x - f x ∈ Z) (m : ∀ x ∈ L, sub.onMap f x ∈ M) : L ≤ M ⊔ sub Z :=
  fun x l => Lin.Sub.mem_sup.2 ⟨_, m x l, _, onMap_mem (f := 1 - f) (by simpa using h) x, by simp⟩

end Tube

namespace Place
open Tube
variable {t t' : ℚ}

def polyLat (v : ℕ) (t : ℚ) : K.Mod (Fin v) := discLat V v (V.exists_abs_eq t).choose

theorem polyLat_eq (h : V.abs π = V.radius t) : V.polyLat v t = (sub.onMap (V.polys.affine (Fin v) π 0)).preimage (ball 0) :=
  le_antisymm ((discLat_le V (V.exists_abs_eq t).choose_spec h le_rfl (by simp)).trans_eq (twist_zero _))
    ((discLat_le V h (V.exists_abs_eq t).choose_spec le_rfl (by simp)).trans_eq (twist_zero _))

@[simp] theorem polyLat_zero : V.polyLat v 0 = ball 0 := by rw [V.polyLat_eq (π := 1)] <;> simp

theorem polyLat_le_twist {s : ℝ} (p : s ≤ 0) (l : s ≤ v * (t' - t)) : V.polyLat v t ≤ twist s (V.polyLat v t') :=
  discLat_le V (V.exists_abs_eq t).choose_spec (V.exists_abs_eq t').choose_spec p l

theorem polyLat_mono (l : t ≤ t') : V.polyLat v t ≤ V.polyLat v t' :=
  (V.polyLat_le_twist le_rfl (mul_nonneg v.cast_nonneg (by simpa))).trans_eq (twist_zero _)

theorem twist_polyLat_le (l : t ≤ t') : twist (v * (t' - t)) (V.polyLat v t') ≤ V.polyLat v t :=
  twist_le_iff.2 (V.polyLat_le_twist (neg_nonpos.2 (mul_nonneg v.cast_nonneg (by simpa))) (by linarith))

theorem polyLat_within (v t) : V.polyLat v t ≲ ball 0 ∧ ball 0 ≲ V.polyLat v t := by
  have (t t' : ℚ) : V.polyLat v t ≲ V.polyLat v t' := (V.polyLat_le_twist (min_le_left ..) (min_le_right ..)).trans_within (twist_within ..)
  exact V.polyLat_zero ▸ ⟨this .., this ..⟩

@[simp] theorem span_polyLat : span (V.polyLat v t) = ⊤ := by simpa using (V.polyLat_within v t).2.span_le

theorem lies_polyLat (v t) : Lies 𝒜.sites (V.polyLat v t) := by
  have : On V.polys.sites (V.polys.affine (Fin v) (V.exists_abs_eq t).choose 0).graph := Tube.on_oper V.polys (.affine (.adm _) (.adm _))
  rw [polyLat, discLat, Lin.Map.preimage, ← Hom.map_graph, ← V.models.sites]; sites

theorem twist_polyLat_le_sup (l : t ≤ t') (a : V.abs α ≤ V.radius t') (e : ε ∈ Set.Icc 0 1) (n : 1 ≤ v) :
    twist (t' - t) (V.polyLat v t') ≤ V.polyLat v t ⊔ sub (V.emb (𝒜.zeros v α ε)) := by
  obtain ⟨T, h, c, d, -⟩ := exists_chinese V (V.exists_abs_eq t').choose_spec ∅ a (by simp) e.1 le_rfl
  rw [twist_le_iff, Hom.map_sup, twist_sub]
  refine le_sup_of_map (sub_mem_kernel V h.oper e.1 c (by simpa using e.2.trans (mod_cast n)) d) fun _ =>
    h.mem (V.exists_abs_eq t').choose_spec (V.exists_abs_eq t).choose_spec fun i p k _ z => ?_
  have : (k : ℝ) ≤ τ.N i := (c i p k z).le.trans (by grw [e.2]; simp)
  have : (t : ℝ) ≤ t' := mod_cast l
  nlinarith

theorem polyLat_le_twist_sup (l : t ≤ t') (a : V.abs α = V.radius t) (e : ε ∈ Set.Icc 0 1) (n : 1 ≤ v) :
    V.polyLat v t ≤ twist ((v - 1) * (t' - t)) (V.polyLat v t') ⊔ sub (V.emb (𝒜.zeros v α ε)) := by
  obtain ⟨T, h, c, d, b⟩ := exists_chinese V (V.exists_abs_eq t).choose_spec {0} a.le (by simpa) e.1 (v - 1).cast_nonneg
  refine le_sup_of_map (sub_mem_kernel V h.oper e.1 c (by simp [n]; linarith [e.2]) d) fun _ =>
    h.mem (V.exists_abs_eq t).choose_spec (V.exists_abs_eq t').choose_spec fun i p k _ z => ?_
  have := b 0 (by simp) i p
  rw [Width.root, Width.len_nat, C_0, sub_zero, X_pow_dvd_iff] at this
  have : ((v - 1 : ℕ) * τ.N i : ℝ) ≤ k := mod_cast not_lt.1 (mt (this k) z)
  rw [Nat.cast_pred n] at this
  have : (t : ℝ) ≤ t' := mod_cast l
  nlinarith

theorem polyLat_le_inf_sup (B : Finset Qbar) (a : V.abs α ≤ V.radius t) (d : ∀ β ∈ B, V.abs (α - β) = V.radius t) (e : 0 ≤ ε) (n : ε + #B * ε ≤ v) :
    V.polyLat v t ≤ V.polyLat v t ⊓ sub (B.inf fun β => V.emb (𝒜.zeros v β ε)) ⊔ sub (V.emb (𝒜.zeros v α ε)) := by
  obtain ⟨T, h, c, d, b⟩ := exists_chinese V (V.exists_abs_eq t).choose_spec B a d e e
  refine le_sup_of_map (sub_mem_kernel V h.oper e c n d) fun x m => ⟨?_, onMap_mem (fun x => ?_) _⟩
  · exact (twist_zero _).le (h.mem (V.exists_abs_eq t).choose_spec (V.exists_abs_eq t).choose_spec (by simp) m)
  · simpa using fun β m => oper_mem_kernel V h.oper e (fun i p _ => ⟨degree_lt_of_coeff (c i p) n, b β m i p⟩) x

end Place
end RankTwoForms.Leaf
