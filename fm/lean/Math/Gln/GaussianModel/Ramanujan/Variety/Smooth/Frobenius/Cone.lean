import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.HomogeneousDualBasis
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Localisation
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.RegularPBasis

noncomputable section
namespace RamanujanBound.Variety.Frob
open Finset
variable {k : Type} [CommRing k] {X : Variety k} {Q : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

section Residues
variable (γ : Module.Basis κ ℤ X.G)

theorem repr_digits (β : κ → ℕ) (j : κ) : γ.repr (∑ i, β i • γ i) j = β j := by
  classical simp [Finsupp.single_apply]

theorem digits_unique {β β' : κ → Fin Q} {g : X.G} (h : Q • g + ∑ i, (β i : ℕ) • γ i = ∑ i, (β' i : ℕ) • γ i) : β = β' := by
  ext j
  have := congrArg (fun g => (γ.repr g j : ZMod Q)) h
  simp only [map_add, Finsupp.add_apply, repr_digits] at this
  simpa [Nat.mod_eq_of_lt] using congrArg ZMod.val this

theorem exists_digits [NeZero Q] (l : X.G) : ∃ (β : κ → Fin Q) (g : X.G), Q • g + ∑ i, (β i : ℕ) • γ i = l := by
  refine ⟨fun j => (Int.divModEquiv Q (γ.repr l j)).2, γ.equivFun.symm fun j => (Int.divModEquiv Q (γ.repr l j)).1, γ.ext_elem fun j => ?_⟩
  rw [map_add, Finsupp.add_apply, repr_digits, map_nsmul, Finsupp.smul_apply, ← γ.equivFun_apply, LinearEquiv.apply_symm_apply, nsmul_eq_mul']
  exact (Int.divModEquiv Q).symm_apply_apply _

end Residues

variable (x : X.Point)

local notation "germ" => algebraMap X.A x.Ring

theorem isUnit {a : X.A} (h : a ∉ x.ideal) : IsUnit (germ a) := IsLocalization.map_units (M := x.ideal.primeCompl) x.Ring ⟨a, h⟩

theorem exists_ratio {g : X.G} {a b : X.A} (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) (n : b ∉ x.ideal) : ∃ z : x.Local, z * germ b = germ a :=
  have e := IsLocalization.mk'_spec (M := x.ideal.primeCompl) x.Ring a ⟨b, n⟩
  ⟨⟨_, g, a, ha, b, hb, isUnit x n, e⟩, e⟩

variable [X.Projective]

theorem exists_units (g : X.G) : ∃ a b : X.Form, a.val ∉ x.ideal ∧ b.val ∉ x.ideal ∧ a.deg = g + b.deg := by
  obtain ⟨h, P⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, ⟨a, ha, na⟩, b, hb, nb⟩ := ((P.ample x g).and (P.ample x 0)).exists
  exact ⟨⟨_, a, ha⟩, ⟨_, b, hb⟩, na, nb, by simp⟩

theorem isFrobBasis_cone [AddPow X.A Q] [AddPow x.Ring Q] {v : ι → x.Local} (hv : IsFrobBasis Q v) {e : ι → X.A} {σ : X.G} {w : x.Ring}
    (he : ∀ i, e i ∈ X.deg (Q • σ)) (hw : IsUnit w) (ev : ∀ i, germ (e i) = w ^ Q * v i) {t : κ → X.A} {δ : κ → X.G}
    (ht : ∀ j, t j ∈ X.deg (δ j)) (nt : ∀ j, t j ∉ x.ideal) (ex : ∀ l, ∃ j g, Q • g + δ j = l) (un : ∀ j j' g, Q • g + δ j = δ j' → j = j') :
    IsFrobBasis Q fun i : ι × κ => germ (e i.1 * t i.2) := by
  classical
  have pos := AddPow.ne_zero X.A (Q := Q)
  refine isFrobBasis_localization x.ideal.primeCompl (fun c zero ⟨i₀, j⟩ => ?_) fun a => ?_
  · rw [← X.O.sum_proj (c _), map_sum]
    refine sum_eq_zero fun g _ => ?_
    have H := proj_frobComb (Q := Q) (fun i : ι × κ => X.mul_mem (he i.1) (ht i.2) rfl) (Q • g + (Q • σ + δ j)) c
    rw [zero, map_zero, Fintype.sum_prod_type_right, Fintype.sum_eq_single j fun j' n => sum_eq_zero fun i _ => by
      rw [rootProj_of_ne fun g' h => n (un j' j (g' - g) (by rw [smul_sub, h]; abel)), zero_pow pos, zero_mul]] at H
    simp only [add_sub_cancel_right, rootProj_of_eq rfl] at H
    obtain ⟨a, b, na, nb, d⟩ := exists_units x g
    choose z hz using fun i => exists_ratio x (X.mul_mem (X.O.proj_mem g (c (i, j))) b.mem d.symm) a.mem na
    have : z = 0 := hv.1 <| Subtype.ext <| (((hw.mul (isUnit x na)).pow Q).mul (isUnit x (nt j))).mul_left_cancel <| by
      have := congrArg (germ b.val ^ Q * germ ·) H.symm
      simp only [map_sum, map_mul, map_pow, ev, mul_sum] at this
      push_cast
      rw [mul_sum]
      convert this using 1
      · refine sum_congr rfl fun i _ => ?_
        linear_combination congrArg (· ^ Q * w ^ Q * v i * germ (t j)) ((hz i).trans (map_mul ..))
      · simp [pos]
    exact (isUnit x nb).mul_left_eq_zero.1 (by simpa [this] using (hz i₀).symm)
  · refine X.O.induction (P := fun a => ∃ c, frobComb Q (fun i : ι × κ => germ (e i.1 * t i.2)) c = germ a) (fun l f m => ?_) ?_ a
    · obtain ⟨j, g, rfl⟩ := ex l
      obtain ⟨a, b, na, nb, d⟩ := exists_units x g
      obtain ⟨z, hz⟩ := exists_ratio x (X.mul_mem (X.pow_mem b.mem Q) m (by rw [d]; module)) (X.mul_mem (X.pow_mem a.mem Q) (ht j) rfl)
        (x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem Q) na) (nt j))
      obtain ⟨c, rfl⟩ := hv.2 z
      obtain ⟨u, hu⟩ := (hw.mul (isUnit x nb)).exists_left_inv
      refine ⟨fun i => if i.2 = j then u * germ a.val * c i.1 else 0, ?_⟩
      trans (u * w) ^ Q * germ (b.val ^ Q * f)
      · rw [← hz, frobComb_apply, Fintype.sum_prod_type]
        push_cast
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun i _ => by simp [pos, ev]; ring
      · rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, mul_assoc, hu, one_pow, one_mul]
    · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharDvd k p]

instance (L : Type) [CommRing L] [Algebra X.A L] [Algebra k L] [IsScalarTower k X.A L] : CharDvd (X.ratios L) p := .map p (algebraMap k _)
instance [FFinite k p] : FFinite x.Local p := .of_essFiniteType k _ p

theorem exists_ratios {d : ℕ} {v : Fin d → x.Local} (hv : IsPBasis p v) :
    ∃ (r : ℕ) (γ : Module.Basis (Fin r) ℤ X.G) (u s : Fin d ⊕ Fin r → X.Form),
    (∀ i, (s i).val ∉ x.ideal) ∧ (∀ i, (u i).deg = Sum.elim (fun _ => 0) γ i + (s i).deg) ∧
      IsFrobBasis p fun α => germ (ratioMonomial (Q := p) (fun i => (u i).val) (fun i => (s i).val) α) := by
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨r, γ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := X.G)
  choose g u hu s hs unit e using fun i => (v i).2
  choose a b na nb ab using fun j => exists_units x (γ j)
  refine ⟨r, γ, Sum.elim (fun i => ⟨_, _, hu i⟩) a, Sum.elim (fun i => ⟨_, _, hs i⟩) b,
    Sum.rec (fun i => (IsLocalization.AtPrime.isUnit_to_map_iff x.Ring x.ideal _).1 (unit i)) nb, by simp [ab], ?_⟩
  refine (isFrobBasis_cone x hv (e := ratioMonomial u s) (σ := ∑ i, g i) (w := ∏ i, germ (s i)) (fun α => ?_) (by simp [unit]) (fun α => ?_)
    (ratioMonomial_mem (Q := p) ab) (fun β => ?_) (fun l => ?_) fun β β' g H => ?_).reindex (.sumArrowEquivProdArrow ..) (by simp [ratioMonomial])
  · simpa using ratioMonomial_mem (u := fun i => ⟨_, _, hu i⟩) (s := fun i => ⟨_, _, hs i⟩) (γ := 0) (by simp) α
  · rw [map_ratioMonomial, ← x.Local.val_apply, map_smallMonomial, ← ratioMonomial_mul]
    simp [Pi.mul_def, e]
  · exact x.ideal.primeCompl.prod_mem fun j _ => Submonoid.mul_mem _ (Submonoid.pow_mem _ (na j) _) (Submonoid.pow_mem _ (nb j) _)
  · obtain ⟨β, g, rfl⟩ := exists_digits (Q := p) γ l
    exact ⟨β, g - ∑ i, (b i).deg, by module⟩
  · exact digits_unique γ (g := g) (by rwa [add_left_comm, add_right_inj] at H)

theorem exists_forms {d : ℕ} {v : Fin d → x.Local} (hv : IsPBasis p v) :
    ∃ v : Fin (d + Module.finrank ℤ X.G) → X.Form, IsPBasis p fun i => germ (v i).val := by
  obtain ⟨r, γ, u, s, ns, -, basis⟩ := exists_ratios x p hv
  rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]
  choose t ht using fun i => (isUnit x (ns i)).exists_left_inv
  refine ⟨(fun i => u i * s i ^ (p - 1)) ∘ finSumFinEquiv.symm, (basis.mul_pow (u := fun α => ∏ i, t i * germ (s i).val ^ (α i : ℕ))
    (fun α => IsUnit.prod_univ_iff.2 fun i => (IsUnit.of_mul_eq_one _ (ht i)).mul ((isUnit x (ns i)).pow _)) fun _ => rfl).reindex
      (finSumFinEquiv.symm.arrowCongr (.refl _)) fun α => ?_⟩
  rw [smallMonomial, ← finSumFinEquiv.prod_comp, ratioMonomial, map_prod, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Equiv.arrowCongr_apply, Function.comp, Equiv.symm_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Form.val_mul, Form.val_pow, map_mul, map_pow]
  obtain ⟨a, l⟩ := α (finSumFinEquiv i)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [Fin.val_mk, Nat.add_sub_cancel, show a + b + 1 - a = b + 1 by omega]
  trans (t i * germ (s i).val) ^ (a + b + 1) * (germ (u i).val * germ (s i).val ^ (a + b)) ^ a
  · ring
  · rw [ht, one_pow, one_mul]

end RamanujanBound.Variety.Frob
