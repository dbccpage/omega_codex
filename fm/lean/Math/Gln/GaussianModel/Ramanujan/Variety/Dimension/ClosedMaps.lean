import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

noncomputable section
namespace RamanujanBound.Variety
open Function

theorem _root_.RamanujanBound.Dim.exists_valuation {k A G K : Type} [CommRing k] [CommRing A] [Algebra k A] [AddCommMonoid G] [Field K] (deg : G → Submodule k A)
    [SetLike.GradedMonoid deg] (φ : A →+* K) (p : Ideal A) [hp : p.IsPrime] (h : ∀ g, ∀ a ∈ deg g, φ a = 0 → a ∈ p) : ∃ V : ValuationSubring K,
    ∀ ⦃g a b⦄, a ∈ deg g → b ∈ deg g → b ∉ p → V.valuation (φ a) ≤ V.valuation (φ b) ∧ (a ∈ p → V.valuation (φ a) < V.valuation (φ b)) := by
  have one := SetLike.one_mem_graded deg
  let F (J : Ideal A) : AddSubgroup K :=
    { carrier := {z | ∃ g a b, a ∈ deg g ∧ b ∈ deg g ∧ a ∈ J ∧ b ∉ p ∧ φ a = z * φ b}
      zero_mem' := ⟨0, 0, 1, zero_mem _, one, zero_mem _, p.one_notMem, by simp⟩
      neg_mem' := fun ⟨g, a, b, h⟩ => ⟨g, -a, b, by simpa using h⟩
      add_mem' := fun ⟨g, a, b, ha, hb, m, n, e⟩ ⟨l, c, d, hc, hd, m', n', e'⟩ => ⟨g + l, a * d + b * c, b * d,
        add_mem (SetLike.mul_mem_graded ha hd) (SetLike.mul_mem_graded hb hc), SetLike.mul_mem_graded hb hd,
        add_mem (J.mul_mem_right _ m) (J.mul_mem_left _ m'), hp.mul_notMem n n', by simp [e, e']; ring⟩ }
  have mul {J z w} : z ∈ F ⊤ → w ∈ F J → z * w ∈ F J := fun ⟨g, a, b, ha, hb, _, n, e⟩ ⟨l, c, d, hc, hd, m, n', e'⟩ =>
    ⟨g + l, _, _, SetLike.mul_mem_graded ha hc, SetLike.mul_mem_graded hb hd, J.mul_mem_left _ m, hp.mul_notMem n n', by simp [e, e']; ring⟩
  let R : Subring K :=
    { carrier := F ⊤, zero_mem' := (F ⊤).zero_mem, add_mem' := (F ⊤).add_mem, neg_mem' := (F ⊤).neg_mem, mul_mem' := mul
      one_mem' := ⟨0, 1, 1, one, one, trivial, p.one_notMem, by simp⟩ }
  let I : Ideal R := { carrier := {z | z.1 ∈ F p}, zero_mem' := (F p).zero_mem, add_mem' := (F p).add_mem, smul_mem' := fun c _ => mul c.2 }
  have top : (1 : K) ∉ F p := by
    rintro ⟨g, a, b, ha, hb, m, n, e⟩
    exact n ((p.sub_mem_iff_right m).1 (h g _ (sub_mem ha hb) (by simp [e])))
  obtain ⟨V, le, lt⟩ := I.image_subset_nonunits_valuationSubring (I.ne_top_iff_one.2 top)
  refine ⟨V, fun g a b ha hb n => ?_⟩
  have z : φ b ≠ 0 := mt (h g b hb) n
  have pos : 0 < V.valuation (φ b) := V.valuation.pos_iff.2 z
  have mem {J} (m : a ∈ J) : φ a / φ b ∈ F J := ⟨g, a, b, ha, hb, m, n, by simp [z]⟩
  rw [← div_le_one₀ pos, ← div_lt_one₀ pos, ← map_div₀]
  exact ⟨V.valuation_le_one ⟨_, le (mem trivial)⟩, fun m => V.mem_nonunits_iff.1 (lt ⟨⟨_, mem trivial⟩, mem m, rfl⟩)⟩

section
variable {k k' Γ : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} [LinearOrderedCommGroupWithZero Γ] {x z : X.Point}
  {v : Valuation X.A Γ}

def Point.IsCentre (x : X.Point) (v : Valuation X.A Γ) : Prop :=
  ∀ ⦃g a b⦄, a ∈ X.deg g → b ∈ X.deg g → b ∉ x.ideal → v a ≤ v b ∧ (a ∈ x.ideal → v a < v b)

theorem Point.IsCentre.map (h : x.IsCentre v) (f : Map X Y) : (f.pt x).IsCentre (v.comap f.ring) := fun _ _ _ a b => by
  rw [f.mem_pt a, f.mem_pt b]
  exact h (f.map_mem a) (f.map_mem b)

theorem Point.IsCentre.le (h : x.IsCentre v) (l : ∀ a ∈ z.ideal, v a = 0) : z ≤ x :=
  le_of_forms fun s m => by_contra fun n => by simpa [l _ m] using h (zero_mem _) s.mem n

variable [X.Projective]

theorem Point.IsCentre.unique (h : x.IsCentre v) (h' : z.IsCentre v) : x = z := by
  suffices ∀ {x z : X.Point}, x.IsCentre v → z.IsCentre v → x ≤ z from (this h h').antisymm (this h' h)
  refine fun {x z} h h' => le_of_forms fun s m => by_contra fun n => ?_
  obtain ⟨g, hg⟩ := X.exists_ample
  obtain ⟨r, ⟨b, hb, nb⟩, c, hc, nc⟩ := ((hg x 0).and (hg z (-s.deg))).exists
  have ha : s.val * c ∈ X.deg (0 + r • g) := X.mul_mem s.mem hc
  exact (h' hb ha (z.isPrime.mul_notMem n nc)).1.not_gt ((h ha hb nb).2 (x.ideal.mul_mem_right _ m))

theorem exists_centre (v : Valuation X.A Γ) (int : ∀ c : k, v (algebraMap k _ c) ≤ 1) (rel : ¬ X.irr ≤ v.supp) : ∃ x : X.Point, x.IsCentre v := by
  classical
  obtain ⟨h, hh, gen, pow⟩ : ∃ h, X.Polarises h ∧ X.Generated h ∧ ∀ r ≠ 0, X.deg h ^ r = X.deg (r • h) := by
    obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
    obtain ⟨n, p, z⟩ := (hh.eventually_pow_deg.and (Filter.eventually_ne_atTop 0)).exists
    exact ⟨_, hh.nsmul z, gen.nsmul n, p⟩
  let B (γ : Γ) : Submodule k X.A :=
    { v.leAddSubgroup γ with smul_mem' := fun c a (m : v a ≤ γ) => show v (c • a) ≤ γ by simpa [Algebra.smul_def] using mul_le_mul' (int c) m }
  obtain ⟨s, hs, max⟩ : ∃ s ∈ X.deg h, X.deg h ≤ B (v s) := by
    obtain ⟨t, e⟩ := X.fg_deg h
    obtain ⟨s, m, l⟩ := (insert 0 t).exists_max_image v (by simp)
    rw [← e, ← Submodule.span_insert_zero, ← Finset.coe_insert]
    exact ⟨s, Submodule.subset_span m, Submodule.span_le.2 l⟩
  have bound {r : ℕ} (n : r ≠ 0) {a} (m : a ∈ X.deg (r • h)) : v a ≤ v s ^ r := by
    refine (?_ : X.deg h ^ r ≤ B (v s ^ r)) ((pow r n).ge m)
    clear n m
    induction r with
    | zero => exact Submodule.one_le.2 (show v 1 ≤ _ by simp)
    | succ r ih => exact (pow_succ _ r).trans_le (Submodule.mul_le.2 fun a p b q => show v _ ≤ _ by
        simpa [pow_succ] using mul_le_mul' (ih p) (max q))
  have pos : 0 < v s := by
    obtain ⟨a, m, n⟩ := gen (.of _ rel)
    exact (zero_lt_iff.2 ((mem_core m).not.1 n)).trans_le (max m)
  let I : Ideal X.A :=
    { carrier := {a | ∀ c, ∀ r ≠ 0, v (X.O.proj (r • h) (c * a)) < v s ^ r}
      zero_mem' := by simp [pow_pos pos]
      add_mem' := fun a b c r n => by rw [mul_add, map_add]; exact v.map_add_lt (a c r n) (b c r n)
      smul_mem' := fun b _ m c => by simpa [mul_assoc] using m (c * b) }
  let T : Submonoid X.A :=
    { carrier := {a | ∃ r : ℕ, a ∈ X.deg (r • h) ∧ v a = v s ^ r}
      one_mem' := ⟨0, by simpa using X.one_mem⟩
      mul_mem' := fun ⟨r, a, e⟩ ⟨t, b, e'⟩ => ⟨r + t, X.mul_mem a b (add_smul ..).symm, by simp [e, e', pow_add]⟩ }
  obtain ⟨P, hP, le, d⟩ := I.exists_le_prime_disjoint T <| Set.disjoint_left.2 fun a m ⟨r, ha, e⟩ => (m s (r + 1) (by simp)).ne <| by
    rw [X.O.proj_of_mem (X.mul_mem hs ha (succ_nsmul' ..).symm), map_mul, e, pow_succ']
  let x : X.Point := .of P fun l => d.notMem_of_mem_left (hP.radical_le_iff.2 l (hh.mem_radical hs)) ⟨1, by simpa⟩
  have mem {r : ℕ} (n : r ≠ 0) {a} (m : a ∈ X.deg (r • h)) : a ∈ x.ideal ↔ v a < v s ^ r := by
    refine (mem_core m).trans ⟨fun p => (bound n m).lt_of_ne fun e => d.notMem_of_mem_left p ⟨r, m, e⟩, fun l => le fun c t n => ?_⟩
    have := bound n (X.mul_mem (X.O.proj_mem (t • h - r • h) c) (X.pow_mem hs r) (sub_add_cancel ..))
    rw [← smul_eq_mul, X.O.proj_smul_right m, smul_eq_mul, map_mul]
    rw [map_mul, map_pow] at this
    obtain z | z := eq_zero_or_pos (v (X.O.proj (t • h - r • h) c))
    · simp [z, pow_pos pos]
    · exact (mul_lt_mul_of_pos_left l z).trans_le this
  refine ⟨x, fun g a b ha hb nb => ?_⟩
  obtain ⟨r, ⟨c, hc, nc⟩, n⟩ := ((hh.ample x (-g)).and (Filter.eventually_ne_atTop 0)).exists
  have ha := X.mul_mem ha hc (add_neg_cancel_left ..)
  have l := not_lt.1 ((mem n (X.mul_mem hb hc (add_neg_cancel_left ..))).not.1 (x.isPrime.mul_notMem nb nc))
  rw [map_mul] at l
  have z : 0 < v c := zero_lt_iff.2 (right_ne_zero_of_mul ((pow_pos pos r).trans_le l).ne')
  rw [← mul_le_mul_iff_left₀ z, ← mul_lt_mul_iff_left₀ z, ← map_mul]
  exact ⟨(bound n ha).trans l, fun m => ((mem n ha).1 (x.ideal.mul_mem_right _ m)).trans_le l⟩

theorem Point.exists_centre (x : X.Point) (v : Valuation x.ideal.ResidueField Γ) (int : ∀ c : k, v (algebraMap X.A _ (algebraMap k _ c)) ≤ 1) :
    ∃ z, x ≤ z ∧ z.IsCentre (v.comap (algebraMap X.A _)) := by
  obtain ⟨z, h⟩ := Variety.exists_centre (v.comap (algebraMap X.A _)) int fun l => x.relevant fun _ m => by simpa using l m
  exact ⟨z, h.le (by simp), h⟩

end

variable {k : Type} [CommRing k] {X Y : Variety k} [X.Projective] [Y.Projective] {x : X.Point} {y : Y.Point}

theorem Point.exists_ge_over (p : Ideal k) [p.IsPrime] (h : x.ideal.comap (algebraMap k X.A) ≤ p) :
    ∃ z, x ≤ z ∧ z.ideal.comap (algebraMap k X.A) = p := by
  have : SetLike.GradedMonoid fun _ : ℕ => (⊤ : Submodule k k) := { one_mem := trivial, mul_mem := by simp }
  obtain ⟨V, H⟩ := Dim.exists_valuation (fun _ : ℕ => (⊤ : Submodule k k)) ((algebraMap X.A x.ideal.ResidueField).comp (algebraMap k _)) p
    fun _ _ _ z => h (x.ideal.algebraMap_residueField_eq_zero.1 z)
  replace H (a b) := @H 0 a b trivial trivial
  obtain ⟨z, l, c⟩ := x.exists_centre V.valuation fun c => by simpa using (H c 1 p.one_notMem).1
  replace c (a b : k) := c (SetLike.algebraMap_mem_graded X.deg a) (SetLike.algebraMap_mem_graded X.deg b)
  refine ⟨z, l, le_antisymm (fun a m => by_contra fun n => ?_) fun a m => by_contra fun n => ?_⟩
  · exact (H 1 a n).1.not_gt ((c a 1 (by simpa using z.ideal.one_notMem)).2 m)
  · exact (c 1 a n).1.not_gt ((H a 1 p.one_notMem).2 m)

theorem Point.exists_special [IsLocalRing k] (x : X.Point) : ∃ z, x ≤ z ∧ ∀ c ∈ IsLocalRing.maximalIdeal k, algebraMap k X.A c ∈ z.ideal :=
  (exists_ge_over _ (IsLocalRing.le_maximalIdeal_of_isPrime _)).imp fun _ h => ⟨h.1, h.2.ge⟩

namespace Map
variable (f : Map Y X) [f.Linear]

theorem exists_ge (h : f.pt y ≤ x) : ∃ z, y ≤ z ∧ f.pt z = x := by
  obtain ⟨V, H⟩ := Dim.exists_valuation X.deg ((algebraMap Y.A y.ideal.ResidueField).comp f.ring) x.ideal
    fun _ _ m z => h ((f.mem_pt m).2 (Ideal.algebraMap_residueField_eq_zero.1 z))
  obtain ⟨z, l, c⟩ := y.exists_centre V.valuation fun c => by
    simpa [Linear.commutes] using (H (SetLike.algebraMap_mem_graded X.deg c) X.one_mem x.ideal.one_notMem).1
  exact ⟨z, l, (c.map f).unique H⟩

theorem isClosedMap : IsClosedMap f.pt := fun Z hZ => by
  obtain ⟨t, e⟩ := exists_finset_generic hZ
  convert isClosed_biUnion_finset (s := t) fun y _ => isClosed_Ici (a := f.pt y)
  ext x
  simp only [Set.mem_image, e, Set.mem_iUnion]
  exact ⟨fun ⟨z, ⟨y, m, l⟩, e⟩ => ⟨y, m, e ▸ f.pt_mono l⟩, fun ⟨y, m, l⟩ => (f.exists_ge l).imp fun _ h => ⟨⟨y, m, h.1⟩, h.2⟩⟩

theorem isMax_pt (h : IsMax y) : IsMax (f.pt y) := fun x l => by
  obtain ⟨z, a, rfl⟩ := f.exists_ge l
  exact f.pt_mono (h a)

theorem surjective_of_le (h : ∀ x, ∃ y, f.pt y ≤ x) : Surjective f.pt := fun x => (h x).elim fun _ l => (f.exists_ge l).imp fun _ => And.right

theorem mem_range_pt : x ∈ Set.range f.pt ↔ ∀ s : X.Form, (∀ y : Y.Point, f.ring s.val ∈ y.ideal) → s.val ∈ x.ideal := by
  refine ⟨fun ⟨y, e⟩ s h => e ▸ (f.mem_pt s.mem).2 (h y), fun h => by_contra fun n => ?_⟩
  obtain ⟨s, -, n, l⟩ := exists_chart f.isClosedMap.isClosed_range.isOpen_compl n
  exact n (h s fun y => (f.mem_pt s.mem).1 (by_contra fun n => l n ⟨y, rfl⟩))

theorem exists_chart_subset {U : Set Y.Point} (hU : IsOpen U) (h : ∀ y, f.pt y = x → y ∈ U) :
    ∃ s : X.Form, s.val ∈ X.irr ∧ s.val ∉ x.ideal ∧ ∀ y : Y.Point, f.ring s.val ∉ y.ideal → y ∈ U := by
  obtain ⟨s, m, n, l⟩ := exists_chart (x := x) (f.isClosedMap _ hU.isClosed_compl).isOpen_compl fun ⟨y, n, e⟩ => n (h y e)
  exact ⟨s, m, n, fun y n => by_contra fun c => l ((f.mem_pt s.mem).not.2 n) ⟨y, c, rfl⟩⟩

end Map
end RamanujanBound.Variety
