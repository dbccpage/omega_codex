import Gln.Results.AllFields.AdelicFamilies.FractionalIdeals

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

section
variable {A B : Type} [CommRing A] [CommRing B]
theorem diagonal_one_val (t : Aˣ) : (blockScalarDiagonal 1 t : GL (Fin 2) A).val = !![t.val, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockScalarDiagonal]
theorem diagonal_two_val (t : Aˣ) : (blockScalarDiagonal 2 t : GL (Fin 2) A).val = !![t.val, 0; 0, t.val] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockScalarDiagonal]
theorem diagonalUnit_mul₇ {n : ℕ} (i : ℕ) (s t : Aˣ) : (blockScalarDiagonal i (s * t) : GL (Fin n) A) = blockScalarDiagonal i s * blockScalarDiagonal i t := Units.ext (by
  simp only [blockScalarDiagonal, Units.val_mul, diagonal_mul_diagonal]
  congr; ext a; split_ifs <;> simp)
theorem diagonalUnit_one₆ {n : ℕ} (i : ℕ) : (blockScalarDiagonal i 1 : GL (Fin n) A) = 1 := by
  have := diagonalUnit_mul₇ (n := n) i (1 : Aˣ) 1
  rwa [mul_one, left_eq_mul] at this
theorem generalLinearGroup_map_diagonalUnit {n : ℕ} (f : A →+* B) (i : ℕ) (t : Aˣ) : GeneralLinearGroup.map f (blockScalarDiagonal i t : GL (Fin n) A) = blockScalarDiagonal i (Units.map f.toMonoidHom t) := Units.ext (by
  ext a b
  show f (diagonal _ a b) = diagonal _ a b
  simp only [diagonal_apply]
  split_ifs <;> simp)
theorem scalarDiagonal_mul_comm_two (t : Aˣ) (y : GL (Fin 2) A) : blockScalarDiagonal 2 t * y = y * blockScalarDiagonal 2 t := Units.ext (by
  rw [Units.val_mul, Units.val_mul, diagonal_two_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, mul_comm])
theorem det_diagonalUnit_one (t : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 t : GL (Fin 2) A) = t := Units.ext (by
  rw [GeneralLinearGroup.val_det_apply, diagonal_one_val, det_fin_two_of]; simp)
theorem det_diagonal_two (t : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 2 t : GL (Fin 2) A) = t * t := Units.ext (by
  rw [GeneralLinearGroup.val_det_apply, diagonal_two_val, det_fin_two_of]; simp)
theorem det_val (y : GL (Fin 2) A) : (GeneralLinearGroup.det y).val = y.val 0 0 * y.val 1 1 - y.val 0 1 * y.val 1 0 := det_fin_two _
theorem det_map (f : A →+* B) (y : GL (Fin 2) A) : GeneralLinearGroup.det (GeneralLinearGroup.map f y) = Units.map f.toMonoidHom (GeneralLinearGroup.det y) :=
  Units.ext (f.map_det y.val).symm
theorem mul_val (y z : GL (Fin 2) A) (i j : Fin 2) : (y * z).val i j = y.val i 0 * z.val 0 j + y.val i 1 * z.val 1 j := by
  rw [Units.val_mul, mul_apply, Fin.sum_univ_two]
theorem inv_val (y : GL (Fin 2) A) : y⁻¹.val = (GeneralLinearGroup.det y)⁻¹.val • !![y.val 1 1, -y.val 0 1; -y.val 1 0, y.val 0 0] := by
  rw [coe_units_inv, inv_def, adjugate_fin_two, ← Ring.inverse_unit]; rfl
theorem scal_inv_val (m : Aˣ) (y : GL (Fin 2) A) : (blockScalarDiagonal 2 m * y⁻¹).val =
    (m.val * (GeneralLinearGroup.det y)⁻¹.val) • !![y.val 1 1, -y.val 0 1; -y.val 1 0, y.val 0 0] := by
  rw [Units.val_mul, inv_val, diagonal_two_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, mul_assoc]
end

structure AdelicLinks (𝔫 𝔠 𝔞 𝔟 : Ideals F) (y : GL (Fin 2) (FiniteAdeleRingOf F)) : Prop where
  lev : Integral 𝔫
  int : Integral 𝔠
  a : MemIdealClosure (𝔠 * (𝔞 / 𝔟)) (y.val 0 0)
  b : MemIdealClosure (𝔠 * 𝔞) (y.val 0 1)
  c : MemIdealClosure (𝔠 * 𝔫 * 𝔟⁻¹) (y.val 1 0)
  d : MemIdealClosure 𝔠 (y.val 1 1)
  one : MemIdealClosure 𝔫 (y.val 1 1 - 1)
  det : idealOfIdele (GeneralLinearGroup.det y) = 𝔠 * 𝔠 * (𝔞 / 𝔟)

variable {𝔫 𝔠 𝔠' 𝔞 𝔟 𝔡 : Ideals F} {y z : GL (Fin 2) (FiniteAdeleRingOf F)}

theorem AdelicLinks.mul (p : AdelicLinks 𝔫 𝔠 𝔞 𝔟 y) (r : AdelicLinks 𝔫 𝔠' 𝔟 𝔡 z) : AdelicLinks 𝔫 (𝔠 * 𝔠') 𝔞 𝔡 (y * z) where
  lev := p.lev
  int := p.int.mul r.int
  a := by rw [mul_val]; exact (p.a.mul r.a).cast.add (MemIdealClosure.drop p.lev (p.b.mul r.c).cast)
  b := by rw [mul_val]; exact (p.a.mul r.b).cast.add (p.b.mul r.d).cast
  c := by rw [mul_val]; exact (p.c.mul r.a).cast.add (p.d.mul r.c).cast
  d := by rw [mul_val]; exact (MemIdealClosure.drop p.lev (p.c.mul r.b).cast).add (p.d.mul r.d)
  one := by
    rw [mul_val]
    exact (((MemIdealClosure.drop (p.int.mul r.int) (p.c.mul r.b).cast).add (MemIdealClosure.drop p.int (p.d.mul r.one))).add p.one).of_eq (by ring)
  det := by rw [map_mul, map_mul, p.det, r.det]; ideal_eq
theorem AdelicLinks.cast (p : AdelicLinks 𝔫 𝔠 𝔞 𝔟 y) (e : 𝔠 = 𝔠' := by ideal_eq) : AdelicLinks 𝔫 𝔠' 𝔞 𝔟 y := e ▸ p

theorem AdelicLinks.inv (p : AdelicLinks 𝔫 𝔠 𝔞 𝔟 y) {m : (FiniteAdeleRingOf F)ˣ} (hc : MemIdealClosure 𝔠 m.val) (hn : MemIdealClosure 𝔫 (m.val - 1)) : AdelicLinks 𝔫 (idealOfIdele m / 𝔠) 𝔟 𝔞 (blockScalarDiagonal 2 m * y⁻¹) := by
  have D : MemIdealClosure (𝔠 * 𝔠 * (𝔞 / 𝔟))⁻¹ (GeneralLinearGroup.det y)⁻¹.val := (MemIdealClosure.self _).cast (by rw [map_inv, p.det])
  have s := (MemIdealClosure.self m).mul D
  have k : MemIdealClosure (𝔠 * 𝔫) (m.val - y.val 1 1) := MemIdealClosure.inter (hc.sub p.d) ((hn.sub p.one).of_eq (by ring)) hc hn
  refine ⟨p.lev, hc.integral, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scal_inv_val]; exact (s.mul p.d).cast
  · rw [scal_inv_val]; exact (s.mul p.b.neg).cast
  · rw [scal_inv_val]; exact (s.mul p.c.neg).cast
  · rw [scal_inv_val]; exact (s.mul p.a).cast
  · rw [scal_inv_val]
    refine (D.mul ((k.mul p.a).add (p.b.mul p.c).cast)).cast.of_eq ?_
    have := (GeneralLinearGroup.det y).inv_mul
    rw [det_val] at this
    show _ = m.val * (GeneralLinearGroup.det y)⁻¹.val * y.val 0 0 - 1
    linear_combination -this
  · rw [map_mul, det_diagonal_two, map_inv, map_mul, map_inv, p.det]; ideal_eq
theorem AdelicLinks.inv_one (p : AdelicLinks 𝔫 1 𝔞 𝔟 y) : AdelicLinks 𝔫 1 𝔟 𝔞 y⁻¹ := by
  have := p.inv (m := 1) MemIdealClosure.one (MemIdealClosure.zero.of_eq (sub_self _).symm)
  rw [diagonalUnit_one₆, one_mul] at this
  exact this.cast
theorem AdelicLinks.diag (h : Integral 𝔫) (t : (FiniteAdeleRingOf F)ˣ) (e : idealOfIdele t = 𝔞 / 𝔟) : AdelicLinks 𝔫 1 𝔞 𝔟 (blockScalarDiagonal 1 t) := by
  refine ⟨h, .one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diagonal_one_val, one_mul, ← e]; exact MemIdealClosure.self t
  · rw [diagonal_one_val]; exact MemIdealClosure.zero
  · rw [diagonal_one_val]; exact MemIdealClosure.zero
  · rw [diagonal_one_val]; exact MemIdealClosure.one
  · rw [diagonal_one_val]; exact MemIdealClosure.zero.of_eq (sub_self _).symm
  · rw [det_diagonalUnit_one, e, one_mul, one_mul]
theorem AdelicLinks.scal (h : Integral 𝔫) {m : (FiniteAdeleRingOf F)ˣ} (hn : MemIdealClosure 𝔫 (m.val - 1)) (𝔞 : Ideals F) : AdelicLinks 𝔫 (idealOfIdele m) 𝔞 𝔞 (blockScalarDiagonal 2 m) := by
  have := (AdelicLinks.diag h 1 (𝔞 := 𝔞) (𝔟 := 𝔞) (by ideal_eq)).inv (m := m) (((hn.int h).add MemIdealClosure.one).of_eq (sub_add_cancel _ _)) hn
  rw [diagonalUnit_one₆, _root_.inv_one, mul_one] at this
  exact this.cast
theorem AdelicLinks.entries (p : AdelicLinks 𝔫 1 1 1 y) (i j : Fin 2) : MemIdealClosure 1 (y.val i j) := by
  fin_cases i <;> fin_cases j
  exacts [p.a.cast, p.b.cast, MemIdealClosure.int p.lev p.c.cast, p.d]
theorem AdelicLinks.of_entries (h : Integral 𝔫) (p : ∀ i j, MemIdealClosure 1 (y.val i j)) (r : ∀ i j, MemIdealClosure 1 (y⁻¹.val i j)) (c : MemIdealClosure 𝔫 (y.val 1 0)) (d : MemIdealClosure 𝔫 (y.val 1 1 - 1)) :
    AdelicLinks 𝔫 1 1 1 y := by
  have D (x : GL (Fin 2) (FiniteAdeleRingOf F)) (p : ∀ i j, MemIdealClosure 1 (x.val i j)) : MemIdealClosure 1 (GeneralLinearGroup.det x).val := by
    rw [det_val]; exact (((p 0 0).mul (p 1 1)).sub ((p 0 1).mul (p 1 0))).cast
  refine ⟨h, .one, (p 0 0).cast, (p 0 1).cast, c.cast, p 1 1, d, ct_ext fun v => ?_⟩
  have a := in_unit.1 (D y p) v
  have b := in_unit.1 (D _ r) v
  simp only [ct_mul, idealCount_div, ct_inv, ct_one, map_inv] at a b ⊢
  omega
theorem level_nhds (h : Integral 𝔫) : ∀ᶠ y in 𝓝 (1 : GL (Fin 2) (FiniteAdeleRingOf F)), AdelicLinks 𝔫 1 1 1 y := by
  have o : AdelicLinks 𝔫 1 1 1 1 := diagonalUnit_one₆ (A := FiniteAdeleRingOf F) (n := 2) 1 ▸ AdelicLinks.diag h 1 (by ideal_eq)
  have c (i j : Fin 2) : Continuous fun y : GL (Fin 2) (FiniteAdeleRingOf F) => y.val i j := Units.continuous_val.matrix_elem i j
  have t {u : GL (Fin 2) (FiniteAdeleRingOf F) → FiniteAdeleRingOf F} (hu : Continuous u) {𝔞 : Ideals F} (h1 : MemIdealClosure 𝔞 (u 1)) : ∀ᶠ y in 𝓝 1, MemIdealClosure 𝔞 (u y) :=
    ((isOpen_in 𝔞).preimage hu).mem_nhds h1
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => t (c i j) (o.entries i j),
    eventually_all.2 fun i => eventually_all.2 fun j => t ((c i j).comp continuous_inv) (o.inv_one.entries i j),
    t (c 1 0) o.c, t ((c 1 1).sub continuous_const) o.one] with y p r c d
  exact AdelicLinks.of_entries h p r c.cast d

abbrev fi : GL (Fin 2) F →* GL (Fin 2) (FiniteAdeleRingOf F) := GeneralLinearGroup.map ι

theorem links_iff {I J : Ideal (𝓞 F)} (hn : 𝔫.val = I) (hc : 𝔠.val = J) (γ : GL (Fin 2) F) : Links I J 𝔞 𝔟 γ ↔ AdelicLinks 𝔫 𝔠 𝔞 𝔟 (fi γ) ∧ Positive (arch γ) := by
  have D : FractionalIdeal.spanSingleton _ γ.val.det = (𝔠 * 𝔠 * (𝔞 / 𝔟)).val ↔ idealOfIdele (GeneralLinearGroup.det (fi γ)) = 𝔠 * 𝔠 * (𝔞 / 𝔟) := by
    rw [det_map, fractionalIdeal_principal, toPrincipalIdeal_eq_iff]; rfl
  simp only [Links, ← hn, ← hc, sq, ← Units.val_mul, mem_iff, D, map_sub, map_one]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨integral_of hn, integral_of hc, a, b, c, d, e, f⟩, g⟩, fun ⟨p, g⟩ => ⟨p.a, p.b, p.c, p.d, p.one, p.det, g⟩⟩
theorem links_ne {I J : Ideal (𝓞 F)} {γ : GL (Fin 2) F} (h : Links I J 𝔞 𝔟 γ) : J ≠ ⊥ := by
  rintro rfl
  have := h.2.2.2.2.2.1
  rw [FractionalIdeal.coeIdeal_bot, sq, zero_mul, zero_mul] at this
  exact FractionalIdeal.spanSingleton_ne_zero_iff.2 (GeneralLinearGroup.det γ).ne_zero this

theorem decompose (h : Integral 𝔫) (y : GL (Fin 2) (FiniteAdeleRingOf F)) : ∃ γ 𝔠 𝔞, AdelicLinks 𝔫 𝔠 𝔞 1 (fi γ * y) := by
  have U (x : GL (Fin 2) (FiniteAdeleRingOf F)) : IsUnit (x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0) := det_val x ▸ Units.isUnit _
  obtain ⟨e₁, -, -, c₁, d₁, -⟩ := gcd (U y)
  obtain ⟨e₀, -, -, b₀, a₀, -⟩ := gcd (a := y.val 1 1) (b := y.val 1 0) (c := y.val 0 1) (d := y.val 0 0) (by rw [mul_comm, mul_comm (y.val 1 0)]; exact U y)
  obtain ⟨p, hp⟩ := approx (𝔫 / e₀) (y⁻¹.val 1 0)
  obtain ⟨r, hr⟩ := approx (𝔫 / e₁) (y⁻¹.val 1 1)
  let γ : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![1, 0; p.val, r.val] (by simp)
  have i0 := mul_val y⁻¹ y 1 0
  have i1 := mul_val y⁻¹ y 1 1
  rw [inv_mul_cancel, Units.val_one] at i0 i1
  rw [one_apply_ne (by decide)] at i0
  rw [one_apply_eq] at i1
  have hc : MemIdealClosure 𝔫 ((fi γ * y).val 1 0) := ((hp.mul a₀).cast.add (hr.mul c₁).cast).of_eq (by
    rw [mul_val]
    show _ = ι p.val * _ + ι r.val * _
    linear_combination i0)
  have hd : MemIdealClosure 𝔫 ((fi γ * y).val 1 1 - 1) := ((hp.mul b₀).cast.add (hr.mul d₁).cast).of_eq (by
    rw [mul_val]
    show _ = ι p.val * _ + ι r.val * _ - 1
    linear_combination i1)
  generalize e : fi γ * y = x at hc hd
  obtain ⟨𝔠, u, w, c, d, hu, hw, s, i⟩ := gcd (U x)
  obtain ⟨m, hm⟩ := approx (idealOfIdele (GeneralLinearGroup.det x) / (𝔠 * 𝔠)) (-(u * x.val 0 0 + w * x.val 0 1))
  let δ : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![1, m.val; 0, 1] (by simp)
  have r0 (j) : (fi δ * x).val 0 j = x.val 0 j + ι m.val * x.val 1 j := by
    rw [mul_val]
    show ι 1 * _ + _ = _
    rw [map_one, one_mul]; rfl
  have r1 (j) : (fi δ * x).val 1 j = x.val 1 j := by
    rw [mul_val]
    show ι 0 * _ + ι 1 * _ = _
    rw [map_one, one_mul, map_zero, zero_mul, zero_add]
  have D := MemIdealClosure.self (GeneralLinearGroup.det x)
  rw [det_val] at D
  refine ⟨δ * γ, 𝔠, idealOfIdele (GeneralLinearGroup.det x) / (𝔠 * 𝔠), ?_⟩
  rw [map_mul, mul_assoc, e]
  refine ⟨h, i (hc.int h) (((hd.int h).add MemIdealClosure.one).of_eq (sub_add_cancel _ _)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r0]; exact ((hm.mul c).cast.add (hw.mul D).cast).of_eq (by linear_combination x.val 0 0 * s)
  · rw [r0]; exact ((hm.mul d).cast.sub (hu.mul D).cast).of_eq (by linear_combination x.val 0 1 * s)
  · rw [r1]; exact (MemIdealClosure.inter c hc d hd).cast
  · rw [r1]; exact d
  · rw [r1]; exact hd
  · have : GeneralLinearGroup.det (fi δ * x) = GeneralLinearGroup.det x := Units.ext (by rw [det_val, det_val, r0, r0, r1, r1]; ring)
    rw [this]; ideal_eq

end MainClauses.ArithmeticGeometry.Congruence.Fam
