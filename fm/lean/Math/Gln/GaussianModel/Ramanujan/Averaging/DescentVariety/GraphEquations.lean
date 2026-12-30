import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Defs
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.LocalUnits
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

namespace RamanujanBound.Average

open Variety Function TensorProduct

noncomputable section

variable {k : Type} [Field k] {X Y P : Variety k} {n : ℕ} {S S' : Type} [CommRing S] [CommRing S']

namespace Stage

section
variable (V : X.G → AddSubgroup X.A) [SetLike.GradedMonoid V]

def parts : Subring X.A where
  carrier := {a | ∀ g, X.O.proj g a ∈ V g}
  zero_mem' := by simp
  add_mem' a b g := by simpa using add_mem (a g) (b g)
  neg_mem' a g := by simpa using a g
  one_mem' g := by
    rw [X.O.proj_eq_ite X.one_mem]
    split_ifs with e
    exacts [e ▸ SetLike.one_mem_graded V, zero_mem _]
  mul_mem' {a b} ha hb g := by
    rw [← X.O.sum_proj a, Finset.sum_mul, map_sum]
    refine sum_mem fun h _ => ?_
    rw [← smul_eq_mul, X.O.proj_smul (X.O.proj_mem h a)]
    simpa using SetLike.mul_mem_graded (ha h) (hb (g - h))

variable {V}

theorem mem_parts {g a} (h : a ∈ X.deg g) : a ∈ parts V ↔ a ∈ V g := by
  refine ⟨fun m => X.O.proj_of_mem h ▸ m g, fun m l => ?_⟩
  rw [X.O.proj_eq_ite h]
  split_ifs with e
  exacts [e ▸ m, zero_mem _]

theorem map_mem_parts (f : Map X Y) (h : ∀ g, ∀ a ∈ Y.deg g, f.ring a ∈ V (f.deg g)) (a) : f.ring a ∈ parts V := by
  induction a using Y.O.induction with
  | mem g a m => exact (mem_parts (f.map_mem m)).2 (h g a m)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end

variable (X) in
def coord (j : Fin n) : (X.prod (space k (Fin n))).Form :=
  (X.snd _).form ⟨(1 : ℤ), MvPolynomial.X j, MvPolynomial.isWeightedHomogeneous_X k _ j⟩

theorem coord_mem_irr (j : Fin n) : (coord X j).val ∈ (space k (Fin n)).irr.map (X.snd _).ring :=
  Ideal.mem_map_of_mem _ ((Fintype.prod_unique (M := Ideal (MvPolynomial (Fin n) k)) _).ge (Ideal.subset_span ⟨j, trivial, rfl⟩))

theorem mem_of_coord {V : Subring (X.prod (space k (Fin n))).A} (h : ∀ a, (X.fst _).ring a ∈ V) (h' : ∀ j, (coord X j).val ∈ V) (w) : w ∈ V := by
  have (p : MvPolynomial (Fin n) k) : (X.snd (space k (Fin n))).ring p ∈ V := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ((X.fst (space k (Fin n))).alg.commutes c).trans ((X.snd _).alg.commutes c).symm |>.subst (motive := (· ∈ V)) (h _)
    | add p q a b => exact (V.comap (X.snd _).ring).add_mem a b
    | mul_X p j a => exact (V.comap (X.snd _).ring).mul_mem a (h' j)
  induction w using TensorProduct.inductionOn with
  | add _ _ a b => exact V.add_mem a b
  | tmul a p =>
    have e : (a ⊗ₜ 1 * 1 ⊗ₜ p : X.A ⊗[k] (space k (Fin n)).A) = a ⊗ₜ p := by simp
    exact e ▸ V.mul_mem (h a) (this p)

def ev (φ : X.A →+* S) (v : Fin n → S) : (X.prod (space k (Fin n))).A →+* S :=
  letI := (φ.comp (algebraMap k _)).toAlgebra
  (Algebra.TensorProduct.productMap (R := k) ⟨φ, fun _ => rfl⟩ (MvPolynomial.aeval v)).toRingHom

variable (φ : X.A →+* S) (v : Fin n → S)

theorem ev_fst (a) : ev φ v ((X.fst _).ring a) = φ a :=
  letI := (φ.comp (algebraMap k _)).toAlgebra
  Algebra.TensorProduct.productMap_left_apply ..

theorem ev_coord (j) : ev φ v (coord X j).val = v j :=
  letI := (φ.comp (algebraMap k _)).toAlgebra
  (Algebra.TensorProduct.productMap_right_apply ..).trans (MvPolynomial.aeval_X ..)

theorem exists_scale {α β : (X.prod (space k (Fin n))).A →+* S} (e : ∀ a, α ((X.fst _).ring a) = β ((X.fst _).ring a)) {c d : S}
    (e' : ∀ j, c * α (coord X j).val = d * β (coord X j).val) (w : (X.prod (space k (Fin n))).Form) : ∃ N : ℕ, c ^ N * α w.val = d ^ N * β w.val := by
  let V (g : (X.prod (space k (Fin n))).G) : AddSubgroup (X.prod (space k (Fin n))).A :=
    { carrier := {w | (@LT.lt ℤ _ g.2 0 → w = 0) ∧ c ^ Int.toNat g.2 * α w = d ^ Int.toNat g.2 * β w}
      zero_mem' := by simp
      add_mem' := fun a b => ⟨fun l => by rw [a.1 l, b.1 l, add_zero], by simp only [map_add, mul_add, a.2, b.2]⟩
      neg_mem' := by simp }
  have : SetLike.GradedMonoid V :=
    { one_mem := ⟨fun l => (Int.lt_irrefl 0 l).elim, show c ^ 0 * _ = d ^ 0 * _ by simp⟩
      mul_mem := by
        rintro ⟨_, (i : ℤ)⟩ ⟨_, (j : ℤ)⟩ a b ha hb
        obtain l | hi := lt_or_ge (α := ℤ) i 0
        · rw [ha.1 l, zero_mul]; exact zero_mem _
        obtain l | hj := lt_or_ge (α := ℤ) j 0
        · rw [hb.1 l, mul_zero]; exact zero_mem _
        refine ⟨fun l => ((Int.add_nonneg hi hj).not_gt l).elim, ?_⟩
        erw [Int.toNat_add hi hj]
        rw [map_mul, map_mul, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm (d ^ _)]
        exact congr($(ha.2) * $(hb.2)) }
  refine ⟨_, ((mem_parts (V := V) w.mem).1 (mem_of_coord (map_mem_parts _ fun g a _ => ?_) (fun j => (mem_parts (Form.mem _)).2 ?_) _)).2⟩
  · exact ⟨fun l => (Int.lt_irrefl 0 l).elim, show c ^ 0 * _ = d ^ 0 * _ by rw [e, pow_zero, pow_zero]⟩
  · exact ⟨fun l => (Int.one_nonneg.not_gt l).elim, show c ^ 1 * _ = d ^ 1 * _ by rw [pow_one, pow_one, e']⟩

theorem torsion_le [P.Integral] (z : P.Point) : P.torsion P.A ≤ z.ideal := P.generic_ideal ▸ generic_le z

end Stage

namespace Graph

open Stage

variable {T : Set P.Point} (G : Graph T n)

instance : (P.prod (space k (Fin n))).Homog G.ideal := inferInstanceAs (Homog _ (core _ _))

theorem mem_ideal {g w} (h : w ∈ (P.prod (space k (Fin n))).deg g) : w ∈ G.ideal ↔ ev (.id _) G.num w ∈ P.torsion P.A := mem_core h

theorem exists_chart (z : T) : ∃ (s : P.Form) (t : Fin n → P.Form), s.val ∉ z.1.ideal ∧
    ∀ j, (t j).deg = s.deg + G.deg ∧ (t j).val * G.den.val = s.val * G.num j := by
  choose s hs m using fun j => G.regular j z z.2
  have this (j) : (∏ j, s j).val * G.num j ∈ Ideal.span {G.den.val} :=
    Ideal.mem_of_dvd _ (mul_dvd_mul_right (Form.val_prod _ s ▸ Finset.dvd_prod_of_mem (s · |>.val) (Finset.mem_univ j)) _) (m j)
  choose t e using fun j => Ideal.mem_span_singleton'.1 (this j)
  refine ⟨∏ j, s j, fun j => ⟨_, _, P.O.proj_mem ((∏ j, s j).deg + G.deg) (t j)⟩, by simpa [Ideal.IsPrime.prod_mem_iff], fun j => ⟨rfl, ?_⟩⟩
  refine (mul_comm ..).trans ((P.O.proj_add_smul G.den.mem _ _).symm.trans ?_)
  rw [smul_eq_mul, mul_comm, e]
  exact P.O.proj_of_mem (P.mul_mem (Form.mem _) (G.num_mem j))

def bot (z : T) : P.Form := (G.exists_chart z).choose

def top (z : T) : Fin n → P.Form := (G.exists_chart z).choose_spec.choose

theorem bot_notMem (z : T) : (G.bot z).val ∉ z.1.ideal := (G.exists_chart z).choose_spec.choose_spec.1
theorem deg_top (z j) : (G.top z j).deg = (G.bot z).deg + G.deg := ((G.exists_chart z).choose_spec.choose_spec.2 j).1
theorem top_mul (z j) : (G.top z j).val * G.den.val = (G.bot z).val * G.num j := ((G.exists_chart z).choose_spec.choose_spec.2 j).2
theorem avoids : P.Avoids T G.bot := fun z h => ⟨_, G.bot_notMem ⟨z, h⟩⟩

variable [P.Integral]

theorem mem_torsion {a : P.A} (h : a * G.den.val = 0) : a ∈ P.torsion P.A :=
  (Ideal.IsPrime.mem_or_mem_of_mul_eq_zero inferInstance h).resolve_right G.den_ne

theorem top_notMem (z : T) : ∃ j, (G.top z j).val ∉ z.1.ideal := by
  by_contra! h
  obtain ⟨s, n, m⟩ := G.unit z z.2
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  have := torsion_le z.1 <| G.mem_torsion (a := (G.bot z).val * s.val - ∑ j, c j * (G.top z j).val) <| by
    rw [sub_mul, mul_assoc, ← smul_eq_mul s.val, ← e]
    simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, top_mul, mul_left_comm]
  exact z.1.isPrime.mul_notMem (G.bot_notMem z) n ((Submodule.sub_mem_iff_left _ (sum_mem fun j _ => z.1.ideal.mul_mem_left _ (h j))).1 this)

theorem bot_mul_top (z w j) : (G.bot z).val * (G.top w j).val - (G.bot w).val * (G.top z j).val ∈ P.torsion P.A :=
  G.mem_torsion (by simp only [sub_mul, mul_assoc, top_mul]; ring)

theorem relation (z w j l) : (P.fst _).ring (G.bot z).val * (coord P j).val * (P.fst _).ring (G.top w l).val -
    (P.fst _).ring (G.bot w).val * (coord P l).val * (P.fst _).ring (G.top z j).val ∈ G.ideal := by
  have this (z w j l) : (P.fst _).ring (G.bot z).val * (coord P j).val * (P.fst _).ring (G.top w l).val ∈
      (P.prod (space k (Fin n))).deg ((P.fst _).deg ((G.bot z).deg + (G.bot w).deg + G.deg) + (P.snd _).deg (1 : ℤ)) :=
    Variety.mul_mem _ (Variety.mul_mem _ (Map.map_mem _ (Form.mem _)) (Form.mem _) rfl) (Map.map_mem _ (Form.mem _)) <| by
      simp only [deg_top, map_add, coord, Map.form_deg]; abel
  refine (G.mem_ideal (sub_mem (this z w j l) (add_comm (G.bot w).deg _ ▸ this w z l j))).2 (G.mem_torsion ?_)
  simp only [map_sub, map_mul, ev_fst, ev_coord, RingHom.id_apply, sub_mul, mul_assoc, top_mul]
  ring

theorem ev_top (z : T) (w : (P.prod (space k (Fin n))).Form) (h : w.val ∈ G.ideal) : ev (.id _) (G.top z · |>.val) w.val ∈ P.torsion P.A := by
  obtain ⟨N, e⟩ := exists_scale (α := ev (.id P.A) (G.top z · |>.val)) (β := ev (.id _) G.num) (c := G.den.val) (d := (G.bot z).val)
    (fun a => by rw [ev_fst, ev_fst]) (fun j => by rw [ev_coord, ev_coord, mul_comm, top_mul]) w
  have p : Ideal.IsPrime (P.torsion P.A) := inferInstance
  exact (p.mem_or_mem (e ▸ Ideal.mul_mem_left _ _ ((G.mem_ideal w.mem).1 h))).resolve_left (mt (p.mem_of_pow_mem _) G.den_ne)

end Graph

end

end RamanujanBound.Average
