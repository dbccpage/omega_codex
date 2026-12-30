import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.ApproximateIsomorphisms
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.GradingAction
import Gln.GaussianModel.FormsAsCovers.HallTheorem.PigeonholePrinciple

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {L : Lin} {ι : Type} [Finite ι] (Q : L.Sub Unit)

def vectors : AddSubgroup L.M := Q.group.comap (Pi.constAddMonoidHom Unit _)

abbrev corner : Lin where
  M := vectors Q
  IsSub {ι} A := ∃ X : L.Sub ι, ∀ x, x ∈ A ↔ (fun i => (x i).1) ∈ X
  top := ⟨⊤, by simp⟩
  inf := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩
  map {ι _ _ _} f _ := fun ⟨X, h⟩ => ⟨(X ⊓ Q.pow ι).map f, fun y =>
    have e (x) := f.app_natural (vectors Q).subtype x
    ⟨fun ⟨x, m, q⟩ => ⟨_, ⟨(h x).1 m, mem_pow.2 fun i => (x i).2⟩, q ▸ funext (e x)⟩, fun ⟨x, m, q⟩ =>
      ⟨fun i => ⟨x i, mem_pow.1 m.2 i⟩, (h _).2 m.1, funext fun k => Subtype.ext ((e _ k).symm.trans (congrFun q k))⟩⟩⟩
  comap f _ := fun ⟨X, h⟩ => ⟨X.comap f, fun x => (h _).trans (iff_of_eq (congrArg (· ∈ X) (funext (f.app_natural (vectors Q).subtype x)).symm))⟩

variable {Q}

def out (X : (corner Q).Sub ι) : L.Sub ι := X.isSub.choose ⊓ Q.pow ι

theorem mem_out {X : (corner Q).Sub ι} {x} : x ∈ out X ↔ ∃ y ∈ X, (fun i => (y i).1) = x :=
  ⟨fun m => ⟨fun i => ⟨x i, mem_pow.1 m.2 i⟩, (X.isSub.choose_spec _).2 m.1, rfl⟩,
    fun ⟨y, m, e⟩ => e ▸ ⟨(X.isSub.choose_spec _).1 m, mem_pow.2 fun i => (y i).2⟩⟩

theorem val_mem_out {X : (corner Q).Sub ι} {y : ι → vectors Q} : (fun i => (y i).1) ∈ out X ↔ y ∈ X :=
  ⟨fun m => (X.isSub.choose_spec _).2 m.1, fun m => mem_out.2 ⟨y, m, rfl⟩⟩

def res (a : Op L) (h : a.range ≤ Q) : Op (corner Q) :=
  let f : AddMonoid.End (vectors Q) := AddMonoidHom.mk' (fun x => ⟨a x, h (Op.mem_range.2 ⟨x, rfl⟩)⟩) fun _ _ => Subtype.ext (map_add a ..)
  ⟨f, ⟨a.graph.group.comap ((vectors Q).subtype.compLeft _), a.graph, fun _ => .rfl⟩, fun v w => mem_graph.trans <| by
    rw [unit_fun_eq, Subtype.ext_iff]; rfl⟩

@[simp] theorem res_apply (a : Op L) (h : a.range ≤ Q) (x) : (res a h x).1 = a x.1 := rfl

section
variable [Ranked L] [ne : Fact (Q ≠ ⊥)]

theorem rk_pos' : 0 < rk Q := (rk_nonneg Q).lt_of_ne' (by simpa using ne.out)

instance : Ranked (corner Q) := .of (fun X => rk (out X) / rk Q)
  (by
    rw [div_eq_one_iff_eq rk_pos'.ne']; congr 1; ext x
    exact ⟨fun m => mem_pow.1 m.2 (), fun m => mem_out.2 ⟨fun _ => ⟨x (), m⟩, trivial, rfl⟩⟩)
  (fun f X => by
    have e (x : _ → vectors Q) : f.app (fun i => (x i).1) = fun k => (f.app x k).1 := funext (f.app_natural (vectors Q).subtype x)
    rw [← add_div, ← rk_exact f (out X)]; congr 3 <;> ext x
    · simp only [mem_out, mem_inf, Lin.Sub.mem_comap, Lin.Sub.mem_bot, ← exists_and_right]
      refine exists_congr fun y => and_right_comm.trans (and_congr_right fun h => ?_)
      simp [← h.2, e, funext_iff]
    · simp [mem_out, e])
  fun {_} _ X Y l => div_lt_div_of_pos_right (rk_strictMono (lt_of_le_not_ge (fun _ m => mem_out.2 ((mem_out.1 m).imp fun _ h => ⟨l.le h.1, h.2⟩))
    fun h => l.not_ge fun _ m => val_mem_out.1 (h (val_mem_out.2 m)))) rk_pos'

theorem norm_corner {p a : Op L} (r : p.range = Q) (i : a * p = a) {b : Op (corner Q)} (e : ∀ x, (b x).1 = a x.1) : ‖b‖ = ‖a‖ / rk Q := by
  suffices out b.range = a.range by rw [← Op.rk_range, ← Op.rk_range, ← this]; exact dite_eq_left (c := Finite Unit) inferInstance
  refine Lin.Sub.ext fun v => mem_out.trans ⟨fun ⟨y, m, q⟩ => ?_, fun m => ?_⟩
  · obtain ⟨x, m⟩ := Op.mem_range.1 m; exact Op.mem_range.2 ⟨x.1, by rw [← e, m, ← q]⟩
  · obtain ⟨x, m⟩ := Op.mem_range.1 m
    exact ⟨fun _ => b ⟨p x, r.le (Op.mem_range.2 ⟨x, rfl⟩)⟩, Op.mem_range.2 ⟨_, rfl⟩, funext fun _ => by rw [e, ← Op.mul_apply, i, m]⟩

end

variable {B : Type} [Ring B] {A : Set (Op L)} (G : Grading A Q) (φ : B →+* Op L) (m : ∀ b, φ b ∈ A)

theorem range_le_of_total {a : Op L} (h : G.total * a = a) : a.range ≤ Q := ((range_le_idem G.total_idem).2 h).trans G.range_total.le

def rep : B →+* Op (corner Q) := .mk' ⟨⟨fun b => res (G.gr (φ b)) (range_le_of_total G (by simp)),
  Op.ext fun x => Subtype.ext (show G.gr _ x.1 = x.1 by simpa using (Op.mem_range_idem G.total_idem).1 (G.range_total.ge x.2))⟩,
  fun _ _ => Op.ext fun x => Subtype.ext (show G.gr _ x.1 = G.gr _ (G.gr _ x.1) by simp [G.gr_mul (m _) (m _)])⟩
  fun _ _ => Op.ext fun x => Subtype.ext (show G.gr _ x.1 = G.gr _ x.1 + G.gr _ x.1 by simp [G.gr_add])

@[simp] theorem rep_apply (b x) : (rep G φ m b x).1 = G.gr (φ b) x.1 := rfl

variable [Tensor L] [Complete L] [Products L] [Fact (Q ≠ ⊥)]

theorem norm_rep (b) : ‖rep G φ m b‖ = ‖G.gr (φ b)‖ / rk Q := norm_corner G.range_total (by simp) fun _ => rfl

theorem nearIso_of_near {ι : Type} [Fintype ι] {η} {a b : ι → B} (h : Near η (fun i => rep G φ m (a i)) fun i => rep G φ m (b i)) :
    NearIso (η * rk Q) G.total G.total (fun i => G.gr (φ (a i))) fun i => G.gr (φ (b i)) := by
  have : Maass.IsRich L := ⟨Products.out.rich⟩
  obtain ⟨Ψ, h⟩ := h
  obtain ⟨θ, l⟩ := Hall.exists_op_in (out Ψ)
  have fix (x : vectors Q) : G.total x = x := (Op.mem_range_idem G.total_idem).1 (G.range_total.ge x.2)
  let t := res (G.total * θ) (range_le_of_total G (by simp [← mul_assoc]))
  have := (le_err (θ := t) (Ψ := Ψ) fun x ⟨g, d⟩ => by
    obtain ⟨y, p, e⟩ := Lin.Sub.mem_comap.1 d
    have := @l (Sum.elim (fun _ => x (.inl ())) fun _ => θ (x (.inl ()))) ⟨mem_graph.2 rfl, _, val_mem_out.2 p, by simpa [funext_iff] using e⟩
    refine val_mem_out.1 ?_; convert this using 1; ext (_ | _); rfl
    exact (congrArg Subtype.val (mem_graph.1 g)).symm.trans (fix ⟨_, mem_pow.1 this.2 (.inr ())⟩)).trans h.le
  refine ⟨G.total * θ * G.total, by simp [mul_assoc]; simp [← mul_assoc], (div_le_iff₀ rk_pos').1 (le_of_eq_of_le ?_ this)⟩
  rw [add_div, Finset.sum_div, norm_corner (b := t) (a := G.total * θ * G.total) G.range_total (by simp [mul_assoc]) fun x => show G.total (θ x.1) = _ by simp [fix]]
  congr 1
  · have := rk_pos' (Q := Q); rw [G.norm_total]; field_simp; ring
  · exact Finset.sum_congr rfl fun i _ => (norm_corner G.range_total (by simp [sub_mul, mul_assoc]) fun x => by
      change G.total (θ (G.gr _ x.1)) - G.gr _ (G.total (θ x.1)) = _
      simp [fix, show ∀ a x, G.total (G.gr a x) = G.gr a x from fun a => DFunLike.congr_fun G.total_mul_gr]).symm

end FormsAsCovers.Tuples.Stab
