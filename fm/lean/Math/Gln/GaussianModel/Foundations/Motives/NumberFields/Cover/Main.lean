import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Kronecker
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.FrobeniusClasses
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Tower
import Gln.GaussianModel.Foundations.Motives.NumberFields.Statement

noncomputable section
namespace GaussianFoundations.Motives.Fields
open Filter Topology Places Integers Set
variable {Z : Flow} (f : Z →ₜ* Flow.prod GalQ) (pos : ∀ u, (Flow.prod GalQ).pos (f u) = Z.pos u)

include pos in
theorem map_real (t) : f (Z.real t) = (Flow.prod GalQ).real t := Flow.prod_ext (by simp [pos]) <| by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => Flow.snd GalQ (f (Z.real t))) (by fun_prop) t 0

include pos in
theorem surjective_of_frobenius (h : ∀ U ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∃ σ u, IsFrobenius p σ ∧ σ⁻¹ * Flow.snd GalQ (f u) ∈ U) :
    Function.Surjective f := fun z => by
  let H := Z.ker.map ((Flow.snd GalQ).comp f).toMonoidHom
  suffices Flow.snd GalQ z ∈ H by
    obtain ⟨u, k, e⟩ := this
    exact ⟨Z.real (Flow.pos _ z) * u, Flow.prod_ext (by simpa [pos] using k) (by simpa [map_real f pos] using e)⟩
  have c : IsClosed (H : Set GalQ) := (Z.isCompact_ker.image (map_continuous ((Flow.snd GalQ).comp f))).isClosed
  by_contra n
  obtain ⟨U, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (c.isOpen_compl.preimage (f := fun σ => Flow.snd GalQ z * σ⁻¹) (by fun_prop)) (by simpa)
  have o := U.isOpen.mem_nhds U.one_mem
  have top := eq_top_of_frobenius (H := H ⊔ U.toSubgroup) (mem_of_superset o fun _ => Subgroup.mem_sup_right) <|
    eventually_primes_iff.1 <| (h _ o).mono fun p ⟨σ, u, F, m⟩ => ⟨σ, by
      have k : Flow.snd GalQ (f u) ∈ H := ⟨_, Z.pos_phase u, by simp [Z.phase_apply, map_real f pos]⟩
      simpa using Subgroup.mul_mem_sup k (U.toSubgroup.inv_mem m), F⟩
  obtain ⟨a, k, b, m, e⟩ := Subgroup.mem_sup_of_normal_right.1 (top.ge (Subgroup.mem_top (Flow.snd GalQ z)))
  exact s m (by simpa [← e])

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L]

theorem exists_cover (Θ : Integers.Theta L) (S : Splitting L) (e : ∀ p, S.div p = Θ.primes.div p)
    (codes : ∀ n, ∀ g ≠ 1, ∃ A, IsFieldCode (S.part n) A ∧ A 0 g ≠ A 0 1) : ∃ N : Cover Θ (.prod GalQ), TrueFrobenius N := by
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
  refine ⟨M, fun U h => ?_⟩
  obtain ⟨V, v, mul⟩ := exists_nhds_one_split h
  obtain ⟨u, per⟩ := Filter.skolem.1 N.exists_period
  filter_upwards [per, near v, M.asymptotic m inj le_rfl (θ := fun x => f (u x)) (tendsto_const_nhds.congr' (per.mono fun x h => by
    have e : M.act (f (u x)⁻¹) X = _ := act (u x)⁻¹ m
    rw [map_inv] at e
    simp [e, (field.1 m).1, ← N.act.val_mul h.1 (field.1 m).1 (u x)⁻¹])) ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) v)] with x p k l
  exact ⟨_, s.isFrobenius x, fun w a b => by simpa [mul_assoc] using mul _ (k _ p.1 p.2) _ (l w a (by rw [pos, p.2, b]))⟩

end GaussianFoundations.Motives.Fields
