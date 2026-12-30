import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Main
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace LanglandsGroupTheory.Motivic
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields Filter Topology GaussianFoundations.Places GaussianFoundations.Integers Set

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L]

theorem exists_cover (Θ : Integers.Theta L) (S : Splitting L) (e : ∀ p, S.div p = Θ.primes.div p)
    (codes : ∀ n, ∀ g ≠ 1, ∃ A, IsFieldCode (S.part n) A ∧ A 0 g ≠ A 0 1) : ∃ N : Cover Θ (.prod GalQ), ∀ n, ∀ U ∈ 𝓝 (1 : GalQ),
      ∀ᶠ x in likely Θ.primes, ∃ σ, (∃ 𝔭, IsFrob x.1 𝔭 (GalQ.res (layer n) σ) ∧ 0 < order (S.part n 𝔭) x.2) ∧ Motives.IsFrobenius x.1 σ ∧
        ∀ u ∈ N.act.periods x.2, (Flow.prod GalQ).pos u = Real.log x.1 → σ⁻¹ * Flow.snd GalQ u ∈ U := by
  obtain ⟨D, T, h₁, h₂, h₃, h₄⟩ := Θ
  obtain rfl : S.toPrimeDivisors = D := (PrimeDivisors.mk.injEq ..).mpr (funext e)
  set Θ : Integers.Theta L := ⟨_, T, h₁, h₂, h₃, h₄⟩
  obtain ⟨θ, s⟩ := S.exists_selects
  choose A a ne using fun j : Σ n, {g : Gal(layer n/ℚ) // g ≠ 1} => codes j.1 _ j.2.2
  obtain ⟨Z, N, f, pos, near⟩ := exists_hom (Θ := Θ) s.full (fun j => s.isCode (a j)) (fun g p h => Flow.prod_ext p <| AlgEquiv.ext fun x => by
    obtain ⟨n, m⟩ := exists_mem_layer x
    exact (GalQ.res_eq_one (layer n)).1 (by_contra fun k => ne ⟨n, _, k⟩ (by simpa [Splitting.inflate, p] using h ⟨n, _, k⟩)) ⟨x, m⟩)
    fun j => (s.sharp (a j)).tendsto
  replace near {U} (h : U ∈ 𝓝 1) := near _ ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) h)
  have onto := surjective_of_frobenius f pos fun U h => (exists_of_likely (N.exists_period.and (near h))).mono
    fun p ⟨v, ⟨u, m, l⟩, k⟩ => ⟨_, u, s.isFrobenius (p, v), by simpa using k u m l⟩
  obtain ⟨M, field, act⟩ := N.exists_quotient ⟨f, onto, pos, map_real f pos⟩
  obtain ⟨X, m, -, inj⟩ := M.exists_primitive
  refine ⟨M, fun n U h => ?_⟩
  obtain ⟨V, v, mul⟩ := exists_nhds_one_split h
  obtain ⟨u, per⟩ := Filter.skolem.1 N.exists_period
  filter_upwards [likely_order_pos, likely_of_ae (Q := fun x => ∃ 𝔭, IsFrob x.1 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (θ.cls x))) ∧
    order (S.div x.1) x.2 ≤ order (S.part n 𝔭) x.2) (s.above n),
    per, near v, M.asymptotic m inj le_rfl (θ := fun x => f (u x)) (tendsto_const_nhds.congr' (per.mono fun x h => by
    have e : M.act (f (u x)⁻¹) X = _ := act (u x)⁻¹ m
    rw [map_inv] at e
    simp [e, (field.1 m).1, ← N.act.val_mul h.1 (field.1 m).1 (u x)⁻¹])) ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) v)] with x o ⟨𝔭, frob, le⟩ p k l
  exact ⟨_, ⟨𝔭, frob, o.trans_le le⟩, s.isFrobenius x,
    fun w a b => by simpa [mul_assoc] using mul _ (k _ p.1 p.2) _ (l w a (by rw [pos, p.2, b]))⟩

end LanglandsGroupTheory.Motivic
