import Gln.GaussianModel.MaassForms.Classes.Height
import Gln.GaussianModel.MaassForms.Classes.Product.Heights
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.Variety.Degree.ProductDistribution
import Gln.GaussianModel.MaassForms.Variety.Hull.Mixture

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} {α : Type*} {X Y : Sys Ω} {N A K B : Ω.Sub Unit}

namespace Product
variable {V : Product Ω ι}

theorem fixed_sys_of_excess_pos (c : V.const N) (b : V.FiniteHeight₂ A) (p : 0 < exc N A) : V.Fixed (sys N A) :=
  V.fixed_sys.2 ⟨c, b.1, p, V.FiniteHeight₂.inf (V.finiteHeight_of_const₂ c) b⟩

theorem Fixed.degree_nonneg (x : V.Fixed X) (i) : 0 ≤ (V.var i).degree X :=
  div_nonneg ((V.var i).ht_nonneg ((V.finiteHeight_iff₂.1 x.bdl).2 i)) X.rank_nonneg

theorem fixed_of_const (h : X.Over V.const V.const) : V.Fixed X := ⟨h.mono le_rfl V.const_le, V.finiteHeight_of_const₂ (V.const.inf h.source h.kernel)⟩

theorem degree_eq_zero {R : Set ι} {i} (h : X.Over V.const (V.fieldOn R)) (n : i ∉ R) : (V.var i).degree X = 0 := V.degree_of_notMem h n

@[simp] theorem Fixed.one : V.Fixed 1 := fixed_of_const .one
@[simp] theorem degree_one (i) : (V.var i).degree 1 = 0 := degree_eq_zero (R := ∅) .one id

private theorem mul_spec (x : V.Fixed X) (y : V.Fixed Y) :
    V.Fixed (X * Y) ∧ ∀ i, (V.var i).degree (X * Y) = (V.var i).degree X + (V.var i).degree Y := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  obtain ⟨c, f, p, b⟩ := V.fixed_sys.1 x
  obtain ⟨c', f', p', b'⟩ := V.fixed_sys.1 y
  simp only [sys_mul n a n' a', fixed_sys, Curve.Var.degree_sys, Degree.kernel_mul n a n' a', excess_inf_sup_of_on_compl₂ n a n' a']
  have B := V.FiniteHeight₂.sup (V.FiniteHeight₂.inf b (V.finiteHeight_of_const₂ c')) (V.FiniteHeight₂.inf (V.finiteHeight_of_const₂ c) b')
  refine ⟨⟨V.const.inf c c', V.field.sup f f', by positivity, B⟩, fun i => ?_⟩
  have v := V.isVar i; set h := V.height i
  have m := V.const_le c; have m' := V.const_le c'
  have s {N A : Ω.Sub Unit} (c : V.const N) (b : V.FiniteHeight₂ (N ⊓ A)) : IsSubbundlePair (h.emb (N ⊓ A)) (h.emb N) :=
    ⟨(v.bdl_iff b.1).2 ((V.finiteHeight_iff₂.1 b).2 i), (h.neutral c).1, h.emb.mono b.1 (V.const_le c) inf_le_left⟩
  have := Adds.ht_eq (adds_inf (s c b) (s c' b')
    (by sites [h.on m n, h.on m' n', h.on b.1 (Class.inf _ n a), h.on b'.1 (Class.inf _ n' a')]))
  rw [← h.emb.map_inf b.1 m', ← h.emb.map_inf m b'.1, ← h.emb.map_sup (V.field.inf b.1 m') (V.field.inf m b'.1),
    (Class.inf _ (h.neutral c) (h.neutral c')).2, (h.neutral c).2, (h.neutral c').2, v.ht_eq B.1, v.ht_eq b.1, v.ht_eq b'.1, h.emb.rk_eq m,
    h.emb.rk_eq m', h.emb.rk_eq b.1, h.emb.rk_eq b'.1, ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂] at this
  simp only [sub_zero] at this; rw [this]; field_simp

theorem Fixed.mul (x : V.Fixed X) (y : V.Fixed Y) : V.Fixed (X * Y) := (mul_spec x y).1
theorem degree_mul (x : V.Fixed X) (y : V.Fixed Y) (i) : (V.var i).degree (X * Y) = (V.var i).degree X + (V.var i).degree Y := (mul_spec x y).2 i

theorem Fixed.pow (x : V.Fixed X) (m : ℕ) : V.Fixed (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => exact pow_succ X m ▸ h.mul x

theorem degree_pow (x : V.Fixed X) (m : ℕ) (i) : (V.var i).degree (X ^ m) = m * (V.var i).degree X := by
  induction m with
  | zero => simp
  | succ m h => simp [pow_succ, degree_mul (x.pow m) x, h, add_mul]

theorem Fixed.prod {s : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ s, V.Fixed (X a)) : V.Fixed (∏ a ∈ s, X a) :=
  s.prod_induction X V.Fixed (fun _ _ => .mul) .one x

theorem degree_prod {s : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ s, V.Fixed (X a)) (i) :
    (V.var i).degree (∏ a ∈ s, X a) = ∑ a ∈ s, (V.var i).degree (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h => rw [Finset.forall_mem_cons] at x; rw [Finset.prod_cons, Finset.sum_cons, degree_mul x.1 (.prod x.2), h x.2]

theorem Fixed.sub (x : V.Fixed (sys N A)) (c : V.const K) (l : K ≤ N) (p : 0 < exc K A) : V.Fixed (sys K A) := by
  obtain ⟨-, f, -, b⟩ := V.fixed_sys.1 x
  exact V.fixed_sys.2 ⟨c, f, p, by simpa only [← inf_assoc, inf_of_le_left l] using V.FiniteHeight₂.inf (V.finiteHeight_of_const₂ c) b⟩

theorem Fixed.quot (x : V.Fixed (sys N A)) (b : V.FiniteHeight₂ B) (l : B ≤ N) (p : 0 < exc N (A ⊔ B)) : V.Fixed (sys N (A ⊔ B)) := by
  obtain ⟨c, f, -, a⟩ := V.fixed_sys.1 x
  exact V.fixed_sys.2 ⟨c, V.field.sup f b.1, p, inf_sup_assoc_of_le A l ▸ V.FiniteHeight₂.sup a b⟩

theorem excess_mul_degree_sys (c : V.const N) (i) : exc N A * (V.var i).degree (sys N A) = V.ht i (N ⊓ A) := by
  rw [Curve.Var.degree_sys]
  exact mul_div_cancel_of_imp' fun z => by rw [inf_of_le_left (excess_eq_zero₂.1 z)]; exact V.ht_eq_zero (V.const_le_fieldOn ∅ c) id

theorem degree_pieces (x : V.Fixed (sys N A)) (c : V.const K) (l : K ≤ N) (i) :
    exc K A * (V.var i).degree (sys K A) + exc N (A ⊔ K) * (V.var i).degree (sys N (A ⊔ K)) ≤ exc N A * (V.var i).degree (sys N A) := by
  obtain ⟨n, -, -, b⟩ := V.fixed_sys.1 x
  have k := (V.var i).const_iff.1 (V.const_le_var i c)
  have := (V.var i).ht_sup_inf ((V.finiteHeight_iff₂.1 b).2 i) k.1
  rw [inf_sup_assoc_of_le A l, inf_right_comm, inf_of_le_right l] at this
  rw [excess_mul_degree_sys c, excess_mul_degree_sys n, excess_mul_degree_sys n]; linarith [k.2]

variable [Fintype α] {p : α → ℝ} {Z : α → Sys Ω}

theorem ht_mix {κ : Type} [Finite κ] {Q : Partition Ω α} {A : α → Ω.Sub κ} {i} (q : Q.In V.const.toClass) (b : ∀ a, (V.var i).Subbundle₃ (A a))
    (o : ∀ a, Q.Off (A a)) : V.ht i (Q.mix A) = ∑ a, rk (Q a) * V.ht i (A a) := by
  have v := V.isVar i; set h := V.height i
  have f a : V.field (A a) := V.var_field i ▸ (b a).1
  have m : Q.In V.field.toClass := fun a => V.const_le (q a)
  let Q' : Partition h.L α := ⟨fun a => h.emb (Q a), by rw [← h.emb.map_finsetSup fun a _ => m a]; simp, by simp [h.emb.rk_eq (m _)]⟩
  rw [ht, ← v.ht_eq (m.mix f), h.emb.map_mix (Q' := Q') m (fun _ => rfl) f,
    Partition.In.ht_mix (Q := Q') (fun a => h.neutral (q a)) (fun a => (v.bdl_iff (f a)).2 (b a)) fun a c => h.indep (f a) (m c) (o a c)]
  simp only [Q', v.ht_eq (f _), h.emb.rk_eq (m _)]

theorem Fixed.mix (h : X.IsMix V.const p Z) (r : 0 < X.rank) (z : ∀ a, V.Fixed (Z a)) : V.Fixed X := by
  obtain ⟨Q, N, A, q, rfl, h⟩ := h
  have z a := V.fixed_sys.1 ((h a).2.2.1 ▸ z a)
  exact V.fixed_sys.2 ⟨q.mix fun a => (z a).1, Partition.In.mix (fun a => V.const_le (q a)) fun a => (z a).2.1, by simpa using r,
    Q.mix_inf N A ▸ Partition.In.mix (fun a => V.finiteHeight_of_const₂ (q a)) fun a => (z a).2.2.2⟩

theorem degree_mix (h : X.IsMix V.const p Z) (r : 0 < X.rank) (z : ∀ a, V.Fixed (Z a)) (i) :
    (V.var i).degree X = ∑ a, p a * (V.var i).degree (Z a) := by
  obtain ⟨Q, N, A, q, rfl, h⟩ := h
  choose n o e m using h
  simp only [← e, Sys.rank_sys, fixed_sys] at z m r ⊢
  refine mul_left_cancel₀ r.ne' ?_
  rw [excess_mul_degree_sys (q.mix fun a => (z a).1), ← Q.mix_inf, ht_mix q (fun a => (V.finiteHeight_iff₂.1 (z a).2.2.2).2 i) fun a => Class.inf _ (n a) (o a),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← excess_mul_degree_sys (z a).1, ← mul_assoc, m]; ring

theorem exists_fixed_mix (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1) (z : ∀ a, V.Fixed (Z a)) : ∃ X, V.Fixed X ∧ X.IsMix V.const p Z :=
  (Sys.exists_isMix V.rich.packings (fun a => (z a).over.pos) p0 p1).imp fun _ h => ⟨.mix h (h.over V.const_le fun a => (z a).over).pos z, h⟩

theorem Fixed.exists_rpow (x : V.Fixed X) {t : ℝ} {m : ℕ} (h : 0 ≤ t) (l : t < m) :
    ∃ Y, V.Fixed Y ∧ Y.IsMix V.const ![t / m, 1 - t / m] (fun a => X ^ ![m, 0] a) ∧ ∀ i, (V.var i).degree Y = t * (V.var i).degree X := by
  have p := h.trans_lt l
  obtain ⟨Y, y, e⟩ := exists_fixed_mix (p := ![t / m, 1 - t / m]) (Fin.forall_fin_two.2 ⟨div_nonneg h p.le, sub_nonneg.2 ((div_le_one p).2 l.le)⟩)
    (by simp) fun a => x.pow (![m, 0] a)
  exact ⟨Y, y, e, fun i => by rw [degree_mix e y.over.pos fun _ => x.pow _]; simp [degree_pow x, ← mul_assoc, div_mul_cancel₀ _ p.ne']⟩

variable (V) in
theorem exists_degree_eq (i : ι) {t : ℝ} (h : 0 ≤ t) : ∃ X, V.Fixed X ∧ X.Over V.const (V.fieldOn {i}) ∧ (V.var i).degree X = t := by
  have := (V.curve i).rich
  have m := V.frame_mem i 1
  obtain ⟨ψ, n⟩ := not_forall.1 (mt (Curve.Ground.rational_of_frame (V.frames_subset i m) (by simp)) (V.var i).not_rational)
  have b := V.finiteHeight_kernel m ψ
  have p : 0 < exc ⊤ ((V.frame i 1).K (ψ.about (V.pt i))) := (exc_nonneg ..).lt_of_ne' fun z => n (by
    rw [excess_eq_zero₂, top_le_iff] at z; rw [var_pt, z]; exact Class.top _)
  have x := fixed_sys_of_excess_pos (Class.top _) b p
  have d := (x.degree_nonneg i).lt_of_ne' fun z => n ((V.var i).const_iff.2 ⟨(V.finiteHeight_iff₂.1 b).2 i, by
    simpa only [z, mul_zero, top_inf_eq, var_pt] using (excess_mul_degree_sys (V := V) (A := (V.frame i 1).K (ψ.about (V.pt i))) (Class.top _) i).symm⟩)
  obtain ⟨Y, y, e, f⟩ := x.exists_rpow (div_nonneg h d.le) (Nat.lt_succ_floor _)
  exact ⟨Y, y, e.over (V.const_le_fieldOn _) fun _ => (Sys.over_sys.2 ⟨Class.top _, V.fieldOn_K m (Set.mem_singleton i) ψ, p⟩).pow _, by rw [f, div_mul_cancel₀ _ d.ne']⟩

end Product
end Maass
