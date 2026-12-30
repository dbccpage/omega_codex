import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GridPoints
import Gln.GaussianModel.SteinbergForms.Local.Residue.GaussNorm

noncomputable section

namespace SteinbergForms.Leaf

open Finset Grids MvPolynomial IsLocalRing Filter
open SteinbergRankThree.Datum (ℓ)
open Roots (log fn)
open Local.Residue (ValuationIntegers)
open scoped NNReal Local.Residue

variable [SteinbergRankThree.Datum] {m : ℕ} {ι α : Type} {v : Vertex m} {V : Finset Rim} {z : Pt (m + 1)}

namespace Grids

theorem coord_add {u : ℝ} (p : 0 < u) {x y : Roots ℂ_[ℓ]} (a : ‖x‖₊ ≤ pw (ℓ * u)) (b : ‖y‖₊ ≤ pw (ℓ * u)) :
    ‖untilt (x + y).coord - (untilt x.coord + untilt y.coord)‖₊ ≤ pw (min 1 (u / 2)) * pw (ℓ * u) := by
  have two := Curve.two_le
  have q : 0 < ℓ * u - u / 2 := by nlinarith
  have N {x : Roots ℂ_[ℓ]} (a : ‖x‖₊ ≤ pw (ℓ * u)) : gauss (ℓ * u - u / 2) (fn x - teich x.coord) ≤ pw (ℓ * u + u / 2) := by
    simpa [Roots.fn_eq_series, Curve.series] using Curve.series_near p u le_rfl 0 x.coord (by simp) (by simpa)
  have T {c d : Tilted} (a : ‖c‖₊ ≤ pw (ℓ * u)) (b : ‖d‖₊ ≤ pw (ℓ * u)) := (teich_add q c d).trans
    (show _ ≤ pw (ℓ * u + u / 2) by grw [max_le a b, ← pw_add, negPower_le_negPower]; nlinarith)
  have c := nn_add_le a b
  have A := Valuation.map_sub_le _ (Valuation.map_add_le _ (N a) (N b)) (N c)
  rw [← Roots.nnnorm_coord] at a b c
  have d := nn_add_le a b
  have : ‖untilt ((x + y).coord - (x.coord + y.coord))‖₊ ≤ pw (ℓ * u + u / 2) := by
    rw [nnnorm_untilt, ← gauss_teich (ρ := ℓ * u - u / 2)]
    convert Valuation.map_sub_le _ (Valuation.map_sub_le _ A (T a b)) (T d (nn_sub_le c d)) using 2; simp; ring
  have U {c d : Tilted} (a : ‖c‖₊ ≤ pw (ℓ * u)) (b : ‖d‖₊ ≤ pw (ℓ * u)) := (untilt_add c d).trans (mul_le_mul' (negPower_anti (min_le_left 1 (u / 2))) (max_le a b))
  convert nn_add_le (nn_add_le (U a b) (U d (nn_sub_le c d))) (this.trans (by simp [← pw_add, add_comm])) using 2; simp; ring

def place (c : Rim) (y : Roots ℂ_[ℓ]) : ℂ_[ℓ] := untilt (y - c.centre).coord / toC (scalar c.depth)

theorem nnnorm_place (c y) : ‖place c y‖₊ = ‖y - c.centre‖₊ / pw c.depth := by rw [place, nnnorm_div, nnnorm_toC]; simp

theorem place_near {c : Rim} {x y} (a : ‖x - c.centre‖₊ ≤ pw c.depth) (b : ‖x - y‖₊ < pw c.depth) : ‖place c x - place c y‖₊ < 1 := by
  have two := Curve.two_le
  obtain ⟨u, p, e⟩ : ∃ u > (0 : ℝ), c.depth = ℓ * u := ⟨c.depth / ℓ, by have := c.pos; positivity, by field_simp⟩
  rw [place, place, ← sub_div, nnnorm_div, nnnorm_toC, nnnorm_scalar, div_lt_one (negPower_pos _), ← nnnorm_neg]
  rw [← nnnorm_neg, neg_sub] at b; rw [e] at a b ⊢
  convert nn_add_lt ((coord_add p b.le a).trans_lt (mul_lt_of_lt_one_left (negPower_pos _) (by simpa))) (b := untilt (y - x).coord) (by simpa) using 2; simp; ring

theorem exists_place (c : Rim) {t : ℂ_[ℓ]} (l : ‖t‖₊ ≤ 1) : ∃ y, place c y = t := by
  obtain ⟨a, e⟩ := untilt_surjective (t * toC (scalar c.depth))
  obtain ⟨y, rfl⟩ := Roots.exists_coord (a := a) (show ‖a‖₊ < 1 by grw [← nnnorm_untilt, e, nnnorm_mul, nnnorm_toC, l]; simpa using c.pos)
  exact ⟨y + c.centre, by rw [place, add_sub_cancel_right, e, mul_div_cancel_right₀ _ (by rw [← nnnorm_ne_zero_iff, nnnorm_toC]; simp)]⟩

theorem aeval_near {t g : ι → ℂ_[ℓ]} (b : ∀ i, ‖g i‖₊ ≤ 1) (k : ∀ i, ‖t i - g i‖₊ < 1) (F : MvPolynomial ι ℤ) :
    ‖aeval g F‖₊ ≤ 1 ∧ ‖aeval t F - aeval g F‖₊ < 1 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using IsUltrametricDist.nnnorm_intCast_le_one ..
  | add _ _ a b => simpa [add_sub_add_comm] using ⟨nn_add_le a.1 b.1, nn_add_lt a.2 b.2⟩
  | mul_X F i a =>
    refine ⟨by simpa using mul_le_one' a.1 (b i), ?_⟩
    convert nn_add_lt (((nnnorm_mul ..).trans_le (mul_le_of_le_one_left' ((nn_le_iff (k i).le).2 (b i)))).trans_lt a.2)
      (((nnnorm_mul ..).trans_le (mul_le_of_le_one_left' a.1)).trans_lt (k i)) using 2
    simp; ring

abbrev Primitive (F : MvPolynomial ι ℤ) : Prop := F.map (Int.castRingHom (ZMod ℓ)) ≠ 0

theorem Primitive.mul {F G : MvPolynomial ι ℤ} (a : Primitive F) (b : Primitive G) : Primitive (F * G) := by simpa [Primitive] using ⟨a, b⟩

theorem unit_of_dvd {t : ι → ℂ_[ℓ]} (b : ∀ i, ‖t i‖₊ ≤ 1) {F G : MvPolynomial ι ℤ} (h : ‖aeval t G‖₊ = 1) : F ∣ G → ‖aeval t F‖₊ = 1
  | ⟨H, e⟩ => (aeval_near (t := t) b (by simp) F).1.antisymm (by grw [← h, e, map_mul, nnnorm_mul, (aeval_near (t := t) b (by simp) H).1, mul_one])

theorem exists_poly {T} (h : T ∈ v.generic) : ∃ F, Primitive F ∧ ∀ z : Pt (m + 1), log z.base ≠ 0 → ∀ t : Colour m → ℂ_[ℓ], (∀ j, ‖t j‖₊ ≤ 1) →
    (∀ j, ‖v.coord j z - t j‖₊ < 1) → ‖aeval t F‖₊ = 1 → z ∈ T := by
  obtain ⟨I, f, p, s⟩ := mem_biInf_principal.1 h
  refine ⟨(∏ F ∈ f.toFinset, F) * ∏ j, X j, .mul (by simpa [Primitive, prod_eq_zero_iff] using p) (by simp [Primitive, prod_eq_zero_iff]),
    fun z o t b k e => s (Set.mem_iInter₂.2 fun F i => ?_)⟩
  have {F} (d) : ‖aeval (v.coord · z) F‖₊ = 1 := have e := unit_of_dvd (F := F) b e d
    (nn_eq_of_lt (by rw [e, ← nnnorm_neg, neg_sub]; exact (aeval_near b k F).2)).trans e
  refine ⟨o, fun j => by simpa using this ((dvd_prod_of_mem X (mem_univ j)).mul_left _), ?_⟩
  simp [this ((dvd_prod_of_mem (fun F => F) (f.mem_toFinset.2 i)).mul_right _)]

theorem nnnorm_eq_one {a : ValuationIntegers} : ‖ι₀ a‖₊ = 1 ↔ residue _ a ≠ 0 := by
  rw [residue_ne_zero_iff_isUnit, isUnit_iff_dvd_one, ValuationIntegers.dvd_iff, map_one, norm_one, (ValuationIntegers.norm_le a).ge_iff_eq, ← NNReal.coe_inj]; rfl

theorem exists_units {κ : Type} [Fintype κ] (P : κ → MvPolynomial α ValuationIntegers) (h : ∀ j, ∃ x, eval₂ (residue _) x (P j) ≠ 0) :
    ∃ x : α → ValuationIntegers, ∀ j, ‖eval₂ ι₀ (ι₀ ∘ x) (P j)‖₊ = 1 := by
  have : ∏ j, (P j).map (residue _) ≠ 0 := prod_ne_zero_iff.2 fun j _ e => (h j).elim fun x n => n (by simpa using congr(eval x $e))
  obtain ⟨x, n⟩ := not_forall.1 (mt MvPolynomial.funext this)
  obtain ⟨x, rfl⟩ := residue_surjective.comp_left x
  exact ⟨x, fun j => by rw [← eval₂_comp, nnnorm_eq_one, eval₂_comp]; exact fun e => n (by simpa using prod_eq_zero (mem_univ j) e)⟩

def values {R : Type} [CommRing R] (p : patterns m) (x : Colour m → R) : Colour m → R
  | none => x (last p)
  | some j => sym (colours p j.1) x j.2

omit [SteinbergRankThree.Datum] in
theorem map_values {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) (p : patterns m) (x j) :
    f (values p x j) = values p (fun i => f (x i)) j := by cases j; exacts [rfl, map_sym ..]

omit [SteinbergRankThree.Datum] in
theorem values_surjective {E : Type} [Field E] [IsAlgClosed E] (p : patterns m) : Function.Surjective (values (R := E) p) := fun t => by
  classical
  have (k : Fin 2) : ∃ x : Colour m → E, ∀ i, sym (colours p k) x i = t (some (k, i)) := by
    have d := Polynomial.degree_sum_fin_lt fun i : Fin m => t (some (k, i.rev))
    have o := Polynomial.monic_X_pow_add d
    have n := Polynomial.natDegree_add_eq_left_of_degree_lt (d.trans_eq (Polynomial.degree_X_pow (R := E) m).symm)
    generalize q : (Polynomial.X : Polynomial E) ^ m + _ = P at o n
    let e : colours p k ≃ P.roots := Fintype.equivOfCardEq (by simp [card_colours, IsAlgClosed.card_roots_eq_natDegree, n])
    refine ⟨Function.extend Subtype.val (fun i => e i) 0, fun i => ?_⟩
    simp only [sym, ← prod_coe_sort (colours ..), Subtype.val_injective.extend_apply]
    rw [e.prod_comp fun a => Polynomial.X - Polynomial.C (a : E), Finset.prod, Multiset.map_univ P.roots (Polynomial.X - Polynomial.C ·),
      ← (IsAlgClosed.splits P).eq_prod_roots_of_monic o, ← q, show m - i.succ = i.rev from rfl]
    simp [-Fin.val_rev, i.rev.2.ne, Fin.val_inj]
  choose x h using this
  refine ⟨fun i => (p.1 i).elim (t none) (x · i), _root_.funext fun | none => by simp [values] | some j => .trans ?_ (h j.1 j.2)⟩
  exact congrArg (Polynomial.coeff · _) (prod_congr rfl fun i k => by simp [(mem_filter.1 k).2])

end Grids

namespace Grid.Node
variable {X : Grid v V} (u : X.Node)

def value : Colour m → ℂ_[ℓ]
  | none => place u.1 u.spot
  | some j => (u.coeff j).theta

theorem value_le : ∀ j, ‖u.value j‖₊ ≤ 1
  | none => (nnnorm_place ..).trans_le (div_le_one_of_le₀ (X.spot_le _ u.1.2 _) zero_le)
  | some j => (Roots.leg_unity_eq _).ge.trans (leg_constant (u.coeff_mem j) Roots.unity_ne)

theorem near_value (h : z ∈ u.class) : ∀ j, ‖(v.over u.1).coord j z - u.value j‖₊ < 1
  | none => place_near (c := u.1) (max_eq_right_iff.1 (size_base_eq_powNeg_depth h)) (base_lt h)
  | some (k, i) => by
    have l := (Finset.sup_lt_iff (s := univ) one_pos).2 fun i _ => h.2 i
    obtain ⟨e, p⟩ := u.of_dist (k := k) h.1 l fun i _ => le_sup (f := (u.dist · z)) (mem_univ i)
    exact coord_near v h.1 (u.coeff_mem _) e ((p i).trans_lt (mul_lt_of_lt_one_left (metric_pos v h.1 k) l))

end Grid.Node

theorem Grids.exists_values (V : Finset Rim) {F} (f : Primitive F) (b : ℕ) : ∃ x : Colour m × Fin b → ℂ_[ℓ], (∀ a, ‖x a‖₊ ≤ 1) ∧
    (Pairwise fun a a' => ‖x a - x a'‖₊ = 1) ∧ (∀ c ∈ V, ∀ c' ∈ V, ∀ a, ¬‖x a - place c c'.centre‖₊ < 1) ∧
    ∀ p (a : Colour m → Fin b), ‖aeval (values p fun i => x (i, a i)) F‖₊ = 1 := by
  classical
  let A := Colour m × Fin b
  choose! w W using fun c : ℂ_[ℓ] => ValuationIntegers.exists_eq (c := c)
  have E {R : Type} [CommRing R] [Algebra ℤ R] (φ : ValuationIntegers →+* R) (x : A → R) (q : patterns m) (a : Colour m → Fin b) :
      eval₂ φ x (aeval (values q fun i => (X (i, a i) : MvPolynomial A ValuationIntegers)) F) = aeval (values q fun i => x (i, a i)) F := by
    rw [← coe_eval₂Hom, map_aeval, aeval_eq_eval₂Hom]; simp only [map_values, eval₂Hom_X']; congr 2; exact Subsingleton.elim ..
  obtain ⟨x, k⟩ := exists_units (α := A) (κ := {a : A × A // a.1 ≠ a.2} ⊕ (A × V × V) ⊕ patterns m × (Colour m → Fin b))
    (Sum.elim (fun a => X a.1.1 - X a.1.2) (Sum.elim (fun a => X a.1 - C (w (place a.2.1 a.2.2.1.centre))) fun a => aeval (values a.1 fun i => X (i, a.2 i)) F)) fun
    | .inl a => ⟨Pi.single a.1.2 1, by simp [a.2]⟩
    | .inr (.inl a) => ⟨fun _ => residue _ (w (place a.2.1 a.2.2.1.centre)) + 1, by simp⟩
    | .inr (.inr a) => by
      have : CharP (ResidueField ValuationIntegers) ℓ := (CharP.charP_iff_prime_eq_zero Curve.prime).2 (not_not.1 (nnnorm_eq_one.not.1 (by simp [Curve.nnnorm_ell', (powNeg_lt_one_iff.2 one_pos).ne])))
      obtain ⟨t, n⟩ := not_forall.1 (mt MvPolynomial.funext ((map_injective _ (ZMod.castHom (dvd_refl ℓ) (ResidueField ValuationIntegers)).injective).ne f))
      obtain ⟨x, rfl⟩ := values_surjective a.1 t
      refine ⟨(x ·.1), (E ..).trans_ne ?_⟩
      rw [MvPolynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), eval_map] at n; simpa using! n
  refine ⟨ι₀ ∘ x, fun _ => ValuationIntegers.norm_le _, fun a a' n => by simpa using k (.inl ⟨(a, a'), n⟩), fun c i c' j a l => l.ne ?_,
    fun p a => by rw [← E ι₀]; exact k (.inr (.inr (p, a)))⟩
  simpa [W _ ((nn_le_iff l.le).1 (ValuationIntegers.norm_le _))] using k (.inr (.inl (a, ⟨c, i⟩, ⟨c', j⟩)))

theorem Grid.exists_generic (v : Vertex m) (h : (V : Set Rim).Pairwise Rim.Apart) {F : MvPolynomial (Colour m) ℤ} (f : Primitive F) {b : ℕ} (p : 0 < b) :
    ∃ X : Grid v V, X.count = b ∧ ∀ u : X.Node, u.spot ≠ 0 ∧ ‖aeval u.value F‖₊ = 1 := by
  classical
  obtain ⟨x, one, far, off, k⟩ := exists_values (insert ⟨0, 1, one_pos⟩ V) f b
  choose r R using fun a => untilt_surjective (x a)
  choose s S using fun c a => exists_place c (one a)
  have le (a) : ‖r a‖₊ ≤ 1 := by rw [← nnnorm_untilt, R]; exact one a
  have mem (c a) : ‖s c a - c.centre‖₊ ≤ pw c.depth := by rw [← div_le_one (negPower_pos _), ← nnnorm_place, S]; exact one a
  replace off {c c'} (i : c ∈ V) (j : c' ∈ insert ⟨0, 1, one_pos⟩ V) (a) : ¬‖s c a - c'.centre‖₊ < pw c.depth := fun l =>
    off c (mem_insert_of_mem i) c' j a (by simpa only [S] using place_near (mem c a) l)
  have out {c c'} (i : c ∈ V) (j : c' ∈ V) := off i (mem_insert_of_mem j)
  refine ⟨⟨b, p, fun _ => r, s, fun _ => le, fun _ a a' n => (nn_sub_le (le a) (le a')).eq_of_not_lt fun l => ?_, fun c _ => mem c, fun c i c' j a a' l => ?_⟩, rfl,
    fun u => ⟨fun (e : s _ _ = 0) => off u.1.2 (mem_insert_self ..) _ (by rw [e]; simp), ?_⟩⟩
  · exact (((Roots.untilt_sub_le (le a) (le a') le_sup_left).2 le_sup_right).trans_lt (max_lt (by simp) l)).ne (by rw [R, R, far n])
  · obtain rfl : c = c' := by_contra fun n => by
      obtain d | d | d := lt_trichotomy c.depth c'.depth
      · replace d : pw c'.depth < pw c.depth := by simpa
        exact out i j a (by simpa using nn_add_lt l ((mem c' a').trans_lt d))
      · have := nn_sub_le (nn_add_le l.le ((mem c' a').trans_eq (by rw [d]))) (mem c a)
        rw [sub_add_sub_cancel, sub_sub_sub_cancel_left] at this; exact (h i j n d).not_ge this
      · replace d : pw c.depth < pw c'.depth := by simpa
        exact out j i a' (by simpa using nn_sub_lt ((mem c a).trans_lt d) (l.trans d))
    exact ⟨rfl, by_contra fun n => (place_near (mem c a) l).ne (by rw [S, S, far n])⟩
  · refine .trans (congrArg (‖aeval · F‖₊) (_root_.funext ?_)) (k u.2.1 u.2.2)
    rintro (_ | j); exacts [S .., (map_sym ..).trans (congrArg (sym _ · _) (_root_.funext fun _ => (theta_teich _).trans (R _)))]

end SteinbergForms.Leaf
