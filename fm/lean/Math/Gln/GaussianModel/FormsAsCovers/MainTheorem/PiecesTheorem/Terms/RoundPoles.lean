import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BasePoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along

variable {P R Ω : Type} [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h u v : Deg H} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {B : Ground} {A : B.Tame tripleUltrafilter}

local notation "I" => ℕ × ℕ × ℕ

theorem keeps_ratio {x c w : Op A.L} {Z} (e : x * (w * c) = x) (fix : w * c * c = c) (i : Keeps c Z) (j : Keeps (x * c) Z) : Keeps x Z := by
  have same : img c Z = img (w * c) Z := eq_of_le_of_rk_le (by nth_rw 1 [← fix, img_mul]; exact img_mono i) (by rw [img_mul]; exact Ends.rk_img_le ..)
  change img x Z ≤ Z; rwa [← e, img_mul, ← same, ← img_mul]

theorem exists_broad {w} (h : X.Effective w) {U : Set Site} (c : U.Countable) : ∃ t, IsUnit t ∧ Y.IsBroad w t ∧ Lies Uᶜ t := by
  obtain ⟨⟨t, unit, a, b, p, q, le, k⟩, J, d⟩ := And.intro (h Y) (exists_avoid c)
  obtain ⟨g, e⟩ := exists_move_eq J t
  exact ⟨g • t, unit.map (MulSemiringAction.toRingHom _ _ g), ⟨a, b, p, q, le, fun s m => by simpa using Y.hasSwaps.copy g (k _ (Y.hasSwaps.copy g⁻¹ m))⟩,
    e ▸ (lies_move J (Nominal.lies t)).mono (Set.image_univ.trans_le d.subset_compl_right)⟩

theorem corner_comm {K : Type} [Ring K] [IsDedekindFiniteMonoid K] {w c e : K} (h : w * c = e) (i : e * e = e) (a : e * c = c) (b : c * e = c) (p : e * w = w) (q : w * e = w) : c * w = e := by
  have k := mul_eq_one_symm (show (w + (1 - e)) * (c + (1 - e)) = 1 by simp [mul_add, add_mul, mul_sub, sub_mul, *])
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, i, b, p] at k
  linear_combination (norm := abel) k

variable [OpField R] [OpField Ω] [Consts Y.C R] [Serves Y.C R] {Ξ : Exchange Y.C R} {T : NearSectionPair H Ξ} {N : Sites T A} {φ : R →ₒ Ω} {W : Yoneda.Plane Ξ φ T.reserved} (V : Piece N Z ω o h n)
  {p p' : V.inner.Poles N.splits}

theorem exists_left_unit (k : Sites.IsSpanning N W V.Q o) {a b : Deg H} {m : ℕ} {y : Y.Ring} (j : Joins a b fun _ => y) (unit : IsUnit y) (e : a + T.deg (m, m) = b) :
    ∃ w : Matrix (Fin (V.inner.n a)) (Fin (V.inner.n b)) (Op A.L), w * V.inner.act a b (fun _ => y) = V.inner.act a a 1 := by
  have := k.finite
  obtain ⟨g, moved⟩ := exists_move_eq T.free fun _ : I => y
  have mem : g • y ∈ Y.all.sec ↑(b + o - (a + o)) := by rw [add_sub_add_right_eq_sub]; exact Y.hasSwaps.copy g (j.3 0)
  have lies := moved ▸ lies_move T.free (Nominal.lies fun _ : I => y)
  obtain ⟨w, eq⟩ := k.legs.exists_left W k.clears k.thick k.liftingCondition (add_sub_assoc a o _ ▸ j.1.add k.base) (V.R a j.1).generates (V.R a j.1).1 (V.R b j.2).1 (R := T.room Set.countable_empty) (y := g • y)
    ⟨fun _ => mem, Lies.mono (x := fun _ : I => g • y) lies (by simp [NearSectionPair.room]), steady_mem mem⟩ (unit.map (MulSemiringAction.toRingHom _ _ g)) (m := m) (by rw [← e, add_right_comm])
  refine exists_retraction ((V.inner.mul (.one j.1) j).trans (congrArg _ (_root_.mul_one _))) ?_
  rw [Sites.rk_act_eq V.R j, Sites.rk_act_eq V.R (.one j.1), (exists_move_eq T.free (1 : I → Y.Ring)).choose_spec, smul_one, NearSectionPair.sec_one, moved, ← eq]; exact Mx.rk_mul_le_right ..

theorem lies_entry (m : p.Mem v 1) {y : Y.Ring} {U : Set Site} (on : Lies U y) {i} {C : Matrix (Fin (V.inner.n (ω.deg d h i))) (Fin (V.inner.n (ω.deg d h i))) (Op A.L)}
    (one : V.inner.act _ (ω.deg d h i) 1 * C = C) (j : Joins (ω.deg d h i) (ω.deg d h i + v) fun _ => y)
    (e : V.inner.act (ω.deg d h i) (ω.deg d h i + v) (fun _ => (1 : Subring.center Y.Ring)) * C = V.inner.act _ _ fun _ => y) : Lies (B.rows ∪ N.site '' U) ((V.G.row i * C * V.G.col i) () ()) := by
  obtain ⟨S, sub, few, on⟩ := on.exists_countable
  have lies (a b) : C a b ∈ lying _ (B.rows ∪ N.site '' U) := ⟨_, Set.union_subset_union_right _ (Set.image_mono sub), (B.countable.mono Set.subset_union_left).union (few.image _), fun g k => by
    have f (s m) := k s (.inl m)
    obtain ⟨⟨W, -, inv, -⟩, γ, site⟩ := And.intro (p.inv m j.1) (V.inner.exists_perm f)
    let φ := MulSemiringAction.toRingHom 𝔖 (Op A.L) g
    have fix {a b} {y : Y.Ring} (e : γ • y = y) (j : Joins a b fun _ => y) : (V.inner.act a b fun _ => y).map φ = V.inner.act a b fun _ => y :=
      (V.inner.smul j f site).symm.trans (congrArg _ (funext fun _ => e))
    have x := congrArg (·.map φ) e
    have z := congrArg (·.map φ) one
    simp only [Matrix.map_mul, fix (on.fixed fun s m => N.site.injective ((site s).symm.trans (k _ (.inr ⟨s, m, rfl⟩)))) j, fix (Ends.smul_central γ 1) (Inner.Poles.joins m j.1),
      show (V.inner.act _ _ 1).map φ = V.inner.act _ _ 1 from fix (smul_one γ) (.one j.1)] at x z
    exact congrFun₂ (show C.map φ = C by rw [← z, ← inv, Matrix.mul_assoc, x, ← e, ← Matrix.mul_assoc, inv, one]) a b⟩
  have u (q) : V.G.U () q ∈ lying _ (B.rows ∪ N.site '' U) := (((lies_prod.1 V.G.lies).1.apply _).apply _).mono Set.subset_union_left
  have v (q) : V.G.V q () ∈ lying _ (B.rows ∪ N.site '' U) := (((lies_prod.1 V.G.lies).2.apply _).apply _).mono Set.subset_union_left
  exact Subring.sum_mem (lying _ _) fun _ _ => mul_mem (Subring.sum_mem _ fun _ _ => mul_mem (u _) (lies ..)) (v _)

set_option maxHeartbeats 1600000 in
variable {V} in
theorem Piece.HasAdmissiblePoles.extend (fair : V.HasAdmissiblePoles p) (one : ∀ {u y}, p.Mem u y → y = 1 ∧ 0 ≤ u.1) (le : ∀ {u y}, p.Mem u y → p'.Mem u y) (all : ∀ m : ℕ, p.Mem (T.deg (m, m)) 1)
    (back : ∀ {u y}, p'.Mem u y → IsUnit y.1 ∧ ∃ m : ℕ, X.Effective ↑(T.deg (m, m) - u)) (cv : Limit.IsConvex h.1)
    (thin : ∀ {u y}, p'.Mem u y → ∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, u.1 p < U p + h.1 p) (spans : Sites.IsSpanning N W V.Q o) : V.HasAdmissiblePoles p' := by
  have unit : 1 ∈ (V.plain p).ops := .inl ⟨1, V.G.fold.map_one⟩
  let E (i l) (x : Matrix (Fin (V.inner.n (ω.deg d h i))) (Fin (V.inner.n (ω.deg d h l))) (Op A.L)) := (V.G.row i * x * V.G.col l) () ()
  have mul {r i l} (x : Matrix (Fin (V.inner.n (ω.deg d h r))) (Fin (V.inner.n (ω.deg d h i))) (Op A.L))
      (y : Matrix (Fin (V.inner.n (ω.deg d h i))) (Fin (V.inner.n (ω.deg d h l))) (Op A.L)) (e : V.inner.act (ω.deg d h i) (ω.deg d h i) 1 * y = y) : E r i x * E i l y = E r l (x * y) := by
    refine (Fintype.sum_unique fun t => (V.G.row r * x * V.G.col i) () t * (V.G.row i * y * V.G.col l) t ()).symm.trans (Matrix.mul_apply.symm.trans (congrFun₂ (show _ = V.G.row r * (x * y) * V.G.col l from ?_) () ()))
    conv_rhs => rw [← e, ← V.G.col_row]
    simp only [Matrix.mul_assoc]
  have key {x} {S : Set Site} (count : S.Countable) (rows : B.rows ⊆ Sᶜ) (op : x ∈ (V.plain p').ops) :
      ∃ w c, x * (w * c) = x ∧ c * w = w * c ∧ w * c * c = c ∧ Lies Sᶜ c ∧ c ∈ (V.plain p).ops ∧ x * c ∈ (V.plain p).ops ∧ w * c ∈ (V.plain p).ops := by
    by_cases old : x ∈ (V.plain p).ops
    · exact ⟨1, 1, by simp only [mul_one, true_and]; exact ⟨.of_fixed smul_one, unit, old, unit⟩⟩
    obtain ⟨i, l, x, ⟨mem, fix, u, y, s, m, j, e⟩, rfl⟩ := op.resolve_left (old <| .inl ·)
    have c := V.G.isConvex l
    have cancel {a : Deg H} (c : Limit.IsConvex a.1) {k} {x z : Matrix (Fin (V.inner.n a)) (Fin k) (Op A.L)}
        (e : V.inner.act a (a + u) (fun _ => y) * x = V.inner.act a (a + u) (fun _ => y) * z) : V.inner.act a a 1 * x = V.inner.act a a 1 * z :=
      (p'.inv m c).elim fun W k => by rw [← k.2.1, Matrix.mul_assoc, e, Matrix.mul_assoc]
    obtain lt | above := lt_or_ge (ω.level d i) (ω.level d l)
    · have z := cancel (V.G.isConvex i) (x := x) (z := 0) (by
        rw [e, Matrix.mul_zero]; exact V.inner.null j (Ends.seq_null cv (thin m) lt (by have := j.mem; rwa [ω.deg_eq] at this)))
      exact (old (.inl ⟨0, by rw [← fix, z]; simp⟩)).elim
    obtain ⟨inv, k, eff⟩ := back m
    obtain ⟨t, inj, broad, off⟩ := exists_broad (Y := Y) eff (count.preimage N.site.injective)
    have pole := all k
    generalize eq : T.deg (k, k) = v at pole broad
    have up (i) := Inner.Poles.joins pole (V.G.isConvex i)
    have jy : Joins (ω.deg d h l) (ω.deg d h l + v) fun _ => y.1 * t := ⟨c, (up l).2, fun _ => by rw [add_sub_cancel_left]; exact broad.mem (p.isConvex pole) (by simp) (p'.sec m)⟩
    have js : Joins (ω.deg d h l) (ω.deg d h i + v) fun q => s q * t := ⟨c, (up i).2, fun q => broad.mem (by
      rw [ω.deg_eq]; beta_reduce; rw [add_sub_right_comm, sub_eq_add_neg, ← sub_nsmul _ above]
      exact Divisors.add_mem (nsmul_mem (S := (convex P).Convex) cv _) (p.isConvex pole)) (le_of_eq ((Submodule.coe_add ..).symm.trans (congrArg _ (by abel)))) (j.mem q)⟩
    obtain ⟨C, frac, val⟩ := Inner.Poles.exists_fraction pole c jy
    obtain ⟨W, left⟩ := exists_left_unit V spans jy (inv.mul inj) (congrArg _ eq)
    have idem := (V.inner.mul (.one c) (.one c)).trans (by rw [mul_one])
    have id := (V.inner.mul (.one c) (up l)).trans (by rw [mul_one])
    obtain ⟨D, first, a, b⟩ : ∃ D : Matrix (Fin (V.inner.n (ω.deg d h l))) (Fin (V.inner.n (ω.deg d h l))) (Op A.L),
        D * C = V.inner.act _ _ 1 ∧ V.inner.act _ (ω.deg d h l) 1 * D = D ∧ D * V.inner.act (ω.deg d h l) _ 1 = D :=
      ⟨V.inner.act (ω.deg d h l) (ω.deg d h l) 1 * (W * V.inner.act (ω.deg d h l) (ω.deg d h l + v) fun _ => (1 : Subring.center Y.Ring)),
        by rw [Matrix.mul_assoc, Matrix.mul_assoc, val, left, idem], by rw [← Matrix.mul_assoc, idem], by rw [Matrix.mul_assoc, Matrix.mul_assoc, id]⟩
    have right : C * V.inner.act (ω.deg d h l) (ω.deg d h l) 1 = C := (p.inv pole c).elim fun W k => by
      rw [← frac.one]; nth_rw 1 3 [← k.2.1]; rw [Matrix.mul_assoc W, val, Matrix.mul_assoc, V.inner.mul (.one c) jy, mul_one]
    replace first := (mul _ _ frac.one).trans (congrArg _ first)
    have last := (mul _ _ frac.one).trans (congrArg _ frac.one)
    have whole : x * V.inner.act (ω.deg d h l) (ω.deg d h l) 1 = x := by
      simpa only [← Matrix.mul_assoc, fix] using cancel (V.G.isConvex i) (x := x * V.inner.act (ω.deg d h l) (ω.deg d h l) 1) (z := x) (by rw [← Matrix.mul_assoc, e, V.inner.mul (.one c) j, mul_one])
    refine ⟨E l l D, E l l C, ?_⟩
    rw [first]
    refine ⟨(mul _ _ idem).trans (congrArg _ whole), corner_comm first ((mul _ _ idem).trans (congrArg _ idem)) last ((mul _ _ idem).trans (congrArg _ right))
        ((mul _ _ a).trans (congrArg _ a)) ((mul _ _ idem).trans (congrArg _ b)), last,
      (lies_entry V pole (off.of fun γ e => by rw [smul_mul', Ends.smul_central, e]) frac.one jy val).mono (Set.union_subset rows (Set.image_preimage_subset _ Sᶜ)), .inr ⟨l, l, C, frac, rfl⟩,
      .inr ⟨i, l, x * C, ⟨Inner.mul_mem mem frac.mem, by rw [← Matrix.mul_assoc, fix], _, _, _, pole, js, ?_⟩, (mul _ _ frac.one).symm⟩,
      .inr ⟨l, l, _, ⟨Inner.act_mem (.one c), idem, _, _, _, pole, up l, id⟩, rfl⟩⟩
    have comm (s : I → Y.Ring) : s * (fun _ => (1 : Subring.center Y.Ring).1) = (fun _ => (1 : Subring.center Y.Ring).1) * s := Commute.one_right s
    have y₁ := Inner.Poles.joins m (up i).2
    have i₁ : Joins (Y := Y) (ω.deg d h i + u) (ω.deg d h i + v + u) fun _ => (1 : Subring.center Y.Ring).1 := ⟨j.2, y₁.2, by rw [add_sub_add_right_eq_sub]; exact (up i).mem⟩
    have s₁ : Joins (ω.deg d h l + v) (ω.deg d h i + v + u) s := ⟨(up l).2, y₁.2, by rw [add_right_comm, add_sub_add_right_eq_sub]; exact j.mem⟩
    have k := cancel (up i).2 (x := V.inner.act (ω.deg d h i) _ (fun _ => (1 : Subring.center Y.Ring)) * (x * C)) (z := V.inner.act _ _ fun q => s q * t) (by
      rw [← Matrix.mul_assoc, V.inner.mul (up i) y₁, comm, ← V.inner.mul (Inner.Poles.joins m (V.G.isConvex i)) i₁]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ x, e, ← Matrix.mul_assoc, V.inner.mul j i₁, ← comm, ← V.inner.mul (up l) s₁]
      rw [Matrix.mul_assoc, val, V.inner.mul jy s₁, V.inner.mul js y₁]
      exact congrArg _ (funext fun q => (Commute.left_comm (Subring.mem_center_iff.1 y.2 (s q)) t)))
    rwa [← Matrix.mul_assoc, V.inner.mul (up i) (.one (up i).2), V.inner.mul js (.one (up i).2), one_mul, one_mul] at k
  have pole {x} (m : x ∈ (V.plain p).ops) : V.HasPole p' x := (hasPole one m).imp fun _ => .imp fun _ => .imp_left (.imp_left le)
  obtain ⟨M, keeps, small, copy, all⟩ := fair.spans
  have sub : (V.plain p).ops ⊆ (V.plain p').ops := Set.union_subset_union_right _ fun _ ⟨i, l, x, ⟨a, b, u, y, s, m, k⟩, e⟩ => ⟨i, l, x, ⟨a, b, u, y, s, le m, k⟩, e⟩
  refine ⟨fun m => (key Set.countable_empty (by simp) m).imp fun _ => .imp fun _ k => ⟨k.1, k.2.1, k.2.2.2.2.imp pole (.imp pole pole)⟩, le fair.unit, M, fun S U count apart k x m off => ?_,
    small.trans (Submonoid.closure_mono sub), copy, fun S a b X X' c d k => all a b X X' c d fun x m => k x ⟨⟨sub m.1.1, m.1.2⟩, m.2⟩⟩
  obtain ⟨w, c, e, -, fix, i, a, b, -⟩ := key count (Set.subset_union_left.trans apart.subset_compl_right) m
  exact keeps_ratio e fix (keeps count apart k _ a i) (keeps count apart k _ b ((lying _ _).mul_mem off i))

end FormsAsCovers.Summit.Prime.Term
