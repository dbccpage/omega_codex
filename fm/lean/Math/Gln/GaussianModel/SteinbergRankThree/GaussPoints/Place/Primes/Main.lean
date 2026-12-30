import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.ValuedField
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Main
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Cover.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.Ordinary
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedEulerFactors

namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Primes Primes.Seq
open RankTwoForms.ValuedField (red)
open GaussianFoundations.Ideles (pnorm primeClass)
open Maass.Reduction (aut incl_aut)
open Maass.Reduction.Primes (IsOver)

theorem Primes.isPacking_emb {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {F : SubField Ω} {ι : Type} [Finite ι] {Φ : Ω.Sub (ι ⊕ Unit)} (e : PartialFieldEmb F Ω')
    (c : F Φ) (p : IsPacking Φ) : IsPacking (e Φ) := by
  refine ⟨⟨e (packBase Φ), ?_⟩, ?_, ?_, ?_⟩
  · simpa [c, F.packBase c] using congrArg (e ·) p.packs.map_fst
  · simpa [c] using congrArg (e ·) p.target
  · simpa (disch := in_class) using congrArg (e ·) p.functional
  · simpa (disch := in_class) using congrArg (e ·) p.injective

variable [Datum] {K L : Lin} [Tensor K] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K}

open GaussianFoundations.Ideles in
theorem Place.v_eq (x : Gauss.Place W σ) {w u} (m : u ∈ U E 1) (h : (x.θ, primeClass w * u) ∈ (W.artin embE).rel) : x.v = w := by
  let j := x.s.val.comp (algebraMap E Scal)
  have n : x.v ≠ lam := fun e => by have := x.isAt 1; rw [e] at this; simp at this
  have place : padicPlace j = x.v := (padicPlace_eq_iff j).2 fun a => by
    rw [RingHom.comp_apply, x.isAt, ← Away.fin_apply n, Away.fin_algebraMap, ← norm_int_lt_iff]
  obtain ⟨u, m, rfl⟩ := m
  have e := (ideleClass_eq_iff_of_arch (y := primeIdele w * u) (by rw [arch_padicIdele, Units.val_mul, map_mul, arch_primeIdele, arch_eq_one_iff.2 m.1, one_mul])).1
    ((W.artin embE).unique (x.𝒟.artin (j := j) x.selects ⟨_, x.θ_mem⟩) h)
  by_contra n
  replace e := congr(‖ev w ($e).1‖)
  rw [ev_padicIdele_ne j (place ▸ Ne.symm n), Units.val_mul, map_mul, norm_mul, norm_ev_primeIdele, ← fin_eq_ev, (m.2 w).1] at e
  simp [(one_lt_pnorm w).ne'] at e

variable [World L] [Sheaves L] [Places L] [Integers.Large L] [CharZero (Maass.Adic.Scalars L)] {Θ : Integers.Theta L} {N : Cover Θ Z}
  (e : SitedFieldEmbedding K L) (mem : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), N.field (e X)) (packings : ((constants L).preimage e).HasPackings)
  (act : ∀ {ι : Type} [Finite ι] (z) (X : K.Sub ι), e (σ z X) = N.act z (e X)) (loc : W.IsLocal N)
include mem packings act loc

theorem Primes.exists_place {p : ℕ} [hp : Fact p.Prime] {v θ} (k : IsFrob N p v θ)
    (sel : ∀ {H} (𝒟 : W.Local p H), ∃ (w : Ideles.Place E) (s : Split ℚ_[p]), pnorm w = p ∧ s.IsAt w ∧ s.Integral ∧ 𝒟.Selects s) :
    ∃ x : Place W σ, x.p = p ∧ x.θ ∈ N.act.periods v ∧
      ∃ y : Maass.Legs.CoverPoint N x.L.Res, IsOver y x.p ∧ ∀ X : K.Sub Unit, y (e X) = red (x.old X) := by
  have pos : (0 : ℝ) < p := mod_cast hp.1.pos
  obtain ⟨Ω, _, ξ, h⟩ := exists_shallow (N := N) k.regular
  obtain ⟨𝒟⟩ := loc h.point p (Decomposition.hasLength (h.isOver k) hp.1)
  obtain ⟨w, s, -, isAt, integral, selects⟩ := sel 𝒟
  obtain ⟨θ, eq⟩ := 𝒟.surjective (.mk0 p (mod_cast hp.1.ne_zero))
  have exp : Z.exp θ = p := by simpa [eq, eq_comm] using 𝒟.norm_val θ
  obtain ⟨M, _, _, old, frob, h', scales, law⟩ := exists_valued k.regular k.scale pos
    (fun f => k.multiplies f (h.period θ.2) (by rw [← exp, Flow.exp, Real.log_exp])) k.finite
  let i := e.codRestrict N.field mem
  have comm {ι : Type} [Finite ι] (z) (X : K.Sub ι) : i (σ z X) = aut N z (i X) := N.field.incl.eq_iff.1 (by simp [i, act])
  refine ⟨{ p, v := w, s, isAt, integral, θ, ϖ := 𝒟.val θ, exp_θ := exp, norm_ϖ := by simp [eq], mem := selects.pair_mem θ
            H := _, 𝒟, selects, θ_mem := θ.2, val_θ := rfl, ϖ_eq := by simp [eq], L := M, old := old.comp i, frob
            frob_add := fun i j => (law j).1 i, frob_scales := scales, frob_compat_base := fun j X => by simpa [comm] using (law j).2 (i X)
            red_H := fun m X => (congrArg (red.after old ·) (comm _ X)).trans (h.congr h' (h.aut_eq m _))
            packings := fun ι _ _ => ?_ }, rfl, h.period θ.2, h'.point, h'.isOver k, fun _ => rfl⟩
  obtain ⟨Φ, pack, n⟩ := packings ι
  exact ⟨Φ, pack, isPacking_emb h'.point.constEmb n (pack.hom e.toHom)⟩

theorem exhausts {div} (h : (W.artin embE).IsTrue N div) : Frobenius.Exhausts N div (map Place.toPrime (sound W σ)) := by
  refine ⟨tendsto_map' (tendsto_comap.mono_left inf_le_left), fun {s t} m n => ?_⟩
  have : comap (·.p) atTop ⊓ 𝓟 {x : Place W σ | ∃ y : Maass.Legs.CoverPoint N x.L.Res, IsOver y x.p ∧ ∀ X : K.Sub Unit, y (e X) = red (x.old X)} ≤ sound W σ := by
    refine le_inf inf_le_left (le_iInf₂ fun X Y => le_iInf₂ fun ε pos => le_principal_iff.2 (mem_inf_principal.2 ?_))
    filter_upwards [(Maass.Reduction.Primes.eventually_orbit N (X := e X) (Y := e Y) (mem X) (mem Y) pos).comap _] with x l ⟨y, o, k⟩ z
    simpa only [← act, k, e.excess_hom_eq] using l x.prime.1 y o z
  have large := (eventually_comap.1 (mem_inf_principal.1 (this m))).and Weil.eventually_selects
  rw [← Nat.cofinite_eq_atTop] at large
  suffices ∀ᶠ w : Ideles.Place E in cofinite, (pnorm w).Prime → ∃ x ∈ s, ∃ y ∈ t, x.v = w ∧ Maass.Legs.Selects Θ.primes div y.1 y.2 w ∧ x.θ ∈ N.act.periods y.2 from
    (Subtype.val_injective.tendsto_cofinite.eventually this).mono fun w h => h w.2
  rw [← Maass.Legs.eventually_primesAbove]
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually large,
    h.factors.exists_selects ((likely_isFrob N).and ((h.frobenius one_ne_zero).and n))] with p ⟨m, sel⟩ ex w above prime
  have norm : pnorm w = p := by
    obtain ⟨f, -, -, e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.1 above)
    rw [e] at prime ⊢; rw [prime.eq_one_of_pow, pow_one]
  obtain ⟨v, -, selects, ⟨θ, k⟩, artin, n⟩ := ex w above ∅ (by simp)
  have := Fact.mk p.2
  obtain ⟨x, eq, period, good⟩ := exists_place e mem packings act loc k fun 𝒟 => sel 𝒟 ⟨w, norm⟩
  obtain ⟨u, unit, rel⟩ := artin w selects _ period (by rw [norm, ← eq, ← x.exp_θ, Flow.exp, Real.log_exp])
  exact ⟨_, m x eq good, _, n, x.v_eq unit rel, selects, period⟩

end SteinbergRankThree.Gauss
