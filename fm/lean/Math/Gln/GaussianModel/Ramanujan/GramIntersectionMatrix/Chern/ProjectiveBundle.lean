import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Points.ProjectivityCriteria
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

namespace RamanujanBound.Chern
open Function CategoryTheory Variety
open MvPolynomial (eval₂Hom)
variable {k : Type} [CommRing k] {X : Variety k} {ι : Type}

theorem exists_variables (d : ι → X.G) : ∃ (P : Variety k) (π : Map P X) (w : P.G →+ ℤ) (δ : P.G) (t : ι → P.Form), π.Linear ∧ w δ = 1 ∧
    Injective π.deg ∧ Exact π.deg w ∧ (∀ i, (t i).deg = δ - π.deg (d i)) ∧ Bijective (eval₂Hom π.ring fun i => (t i).val) := by
  let X' := X.regrade (AddMonoidHom.inl X.G ℤ)
  let v (i : ι) : X.G × ℤ := (0, 1) - (d i, 0)
  refine ⟨X'.poly v, (X.regradeMap _).comp (X'.polyMap v), AddMonoidHom.snd X.G ℤ, ((0, 1) : X.G × ℤ), X'.polyVar v, ⟨fun _ => rfl⟩, rfl,
    fun _ _ h => congrArg Prod.fst h, Exact.inl_snd (R := ℤ) (M := X.G) (N := ℤ), fun _ => rfl, ?_⟩
  convert bijective_id (α := MvPolynomial ι X.A)
  exact funext MvPolynomial.eval₂_eta

theorem surjOn_line {E : X.Mod} {g : X.G} (v : E ⟶ X.O.twist g) (h : ∀ x : X.Point, ∃ m, v m ∉ x.ideal) : X.SurjOn .univ v.hom :=
  surjOn_iff.2 fun x _ b => let ⟨m, n⟩ := h x; ⟨_, n, b • m, by simp [mul_comm]⟩

theorem exists_space (E : X.Mod) [Module.Finite X.A E] {x : X.Point} (φ : E →ₗ[X.A] X.A) {m : E} (hm : φ m ∉ x.ideal) :
    ∃ (Y : Variety k) (f : Map Y X) (w : Y.G →+ ℤ) (n : ℕ) (t : Fin n → Y.Form) (δ : Y.G) (v : f.pull E ⟶ Y.O.twist δ), f.Linear ∧ f.RelProj w t ∧
      Surjective (eval₂Hom f.ring fun i => (t i).val) ∧ Y.SurjOn .univ v.hom ∧ ∃ y, f.pt y = x := by
  obtain ⟨n, d, u, su⟩ := E.exists_finite_free
  obtain ⟨P, π, w, δ, t, _, wδ, inj, ex, td, bij⟩ := exists_variables d
  let L : X.free d →ₛₗ[π.ring] P.A := ∑ i, (LinearMap.toSpanSingleton P.A P.A (t i).val).comp (π.ring.toSemilinearMap.comp (Finsupp.lapply i))
  have hL (z) : L z = ∑ i, π.ring (z i) * (t i).val := by simp [L]
  have Ld {g z} (h : z ∈ (X.free d).deg g) : L z ∈ P.deg (π.deg g + δ) :=
    hL z ▸ sum_mem fun i _ => P.mul_mem (π.map_mem (Mod.mem_free.1 h i)) (t i).mem (by rw [td, map_add]; abel)
  have L1 (i) : L (.single i 1) = (t i).val := by simp [hL, Finsupp.single_apply]
  clear_value L
  let J : Ideal P.A := .span (L '' {z | u z = 0 ∧ ∃ g, z ∈ (X.free d).deg g})
  have : P.Homog J := P.homog_span (by rintro _ ⟨z, ⟨-, g, h⟩, rfl⟩; exact ⟨_, Ld h⟩)
  have hJ : u.hom.ker ≤ Submodule.comap L J := (X.free d).le_of_homog fun g z h e => Ideal.subset_span ⟨z, ⟨e, g, h⟩, rfl⟩
  obtain ⟨θ, θπ, θt⟩ : ∃ θ : P.A →+* X.A, (∀ a, θ (π.ring a) = a) ∧ ∀ i, θ (t i).val = φ (u (.single i 1)) := by
    have e := (RingEquiv.ofBijective _ bij).symm_apply_apply
    refine ⟨(MvPolynomial.eval fun i => φ (u (.single i 1))).comp (RingEquiv.ofBijective _ bij).symm.toRingHom, fun a => ?_, fun i => ?_⟩
    · simpa using congrArg (MvPolynomial.eval fun i => φ (u (.single i 1))) (e (.C a))
    · simpa using congrArg (MvPolynomial.eval fun i => φ (u (.single i 1))) (e (.X i))
  have θL (z) : θ (L z) = φ (u z) := by
    simp only [hL, map_sum, map_mul, θπ, θt]
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, Finsupp.smul_single_one, Finsupp.univ_sum_single]
  let θ' := Ideal.Quotient.lift J θ fun _ h => (Ideal.span_le (I := RingHom.ker θ)).2 (by rintro _ ⟨z, ⟨e, -⟩, rfl⟩; simp [θL, e]) h
  let q := π.comp (P.cutMap J)
  let I := X.irr.map q.ring * .span (.range fun i => ((P.cutMap J).form (t i)).val)
  let Y := (P.cut J).withIrr I ((X.irr_fg.map _).mul (Submodule.fg_span (Set.finite_range _)))
  let f : Map Y X := ⟨q.ring, π.deg, q.map_mem, Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical)⟩
  let s (i) : Y.Form := ⟨(t i).deg, Ideal.Quotient.mk J (t i).val, (P.cutMap J).map_mem (t i).mem⟩
  have onto : Surjective (eval₂Hom f.ring fun i => (s i).val) := by
    convert (Ideal.Quotient.mk_surjective (I := J)).comp bij.2
    exact funext fun a => (MvPolynomial.map_eval₂Hom _ _ (Ideal.Quotient.mk J) a).symm
  have H : f.RelProj w s := ⟨inj, ex, fun z => ⟨z • δ, show w (z • δ) = z by simp [wδ]⟩,
    fun i => show w (t i).deg = 1 by simp [td, wδ, ex.apply_apply_eq_zero], .of_surjective _ onto, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : E →ₛₗ[f.ring] Y.A, ∀ z, V (u z) = Ideal.Quotient.mk J (L z) := by
    let V := (u.hom.ker.mapQ J L hJ).comp (u.hom.quotKerEquivOfSurjective su).symm.toLinearMap
    exact ⟨⟨V.toAddHom, fun a m => (V.map_smulₛₗ a m).trans (Algebra.smul_def ..)⟩, fun z => show V (u z) = _ by simp [V]⟩
  refine ⟨Y, f, w, n, s, δ, f.pullDesc E _ V fun g m h => ?_, ⟨Map.Linear.commutes (f := q)⟩, H, onto, ?_, .of (X := Y) (x.ideal.comap θ') ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Mod.exists_preimage u h (su m)
    exact ⟨_, Ld hz, (hV z).symm⟩
  · refine surjOn_line _ fun y => ?_
    obtain ⟨i, hi⟩ := H.exists_notMem y
    refine ⟨f.toPull E (u (.single i 1)), ?_⟩
    convert hi
    exact (f.descLin_toPull V _).trans ((hV _).trans (congrArg _ (L1 i)))
  · obtain ⟨a, ha, na⟩ := Set.not_subset.1 x.relevant
    obtain ⟨z, rfl⟩ := su m
    refine fun le => hm ?_
    simp only [← θL, hL, map_sum, map_mul]
    refine sum_mem fun i _ => x.ideal.mul_mem_left _ ((x.isPrime.mem_or_mem ?_).resolve_left na)
    rw [← θπ a, ← map_mul]
    exact le (Ideal.mul_mem_mul (Ideal.mem_map_of_mem q.ring ha) (Ideal.subset_span ⟨i, rfl⟩))
  · have (h) (a : X.Form) : a.val ∈ (f.pt (.of (x.ideal.comap θ') h)).ideal ↔ a.val ∈ x.ideal :=
      (f.mem_pt a.mem).trans <| (mem_core (f.map_mem a.mem)).trans (iff_of_eq (congrArg (· ∈ x.ideal) (θπ a.val)))
    exact Point.ext (le_antisymm (le_of_forms fun a => (this _ a).1) (le_of_forms fun a => (this _ a).2))

end RamanujanBound.Chern
