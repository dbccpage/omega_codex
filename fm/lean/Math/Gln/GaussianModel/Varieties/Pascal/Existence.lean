import Gln.GaussianModel.Varieties.Pascal.Defs
import Gln.GaussianModel.Varieties.Pascal.Liouville
import Gln.GaussianModel.AllRanks.AmbientModel.Existence
import Gln.GaussianModel.AllRanks.Code.Hard
import Gln.GaussianModel.RankTwo.Square.Kernels.Existence
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Moduli.Integers.TripodFamilies

noncomputable section

namespace GaussianVarieties
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Pascal

theorem nonempty_ground : Nonempty Ground := by
  obtain ⟨L₀, _, ⟨A₀⟩⟩ := Grand.exists_arith
  obtain ⟨L, _, _, R, swaps, -⟩ := RankTwoForms.exists_realisation A₀.Θ.cover Set.countable_empty
  let A := Grand.Arith.map R.ext
  obtain ⟨Ω, closure⟩ := (theorem2 A.Θ).embeds
  have ⟨G, _, _, _, _, _, ⟨E⟩⟩ := closure.1
  obtain ⟨β, theta, flow, -⟩ := (theorem4 A.Θ).automorphisms E closure
  obtain ⟨j, map⟩ : ∃ j : Op (constants L).lin →+* Op L, ∀ y, (j y).graph = (constants L).incl y.graph := ⟨Op.mapHom _, Op.graph_map _⟩
  have (x : Qbar) : ∃ y, ∀ u, j y u = num A.W (fun _ => x) (fun _ => u) () := by
    obtain ⟨Γ, e⟩ := (constants L).exists_incl (Lin.Map.mor_zero_iff.1 ((anyFrame A.W (.N _)).mor_act (entries_smul (.const x))))
    obtain ⟨y, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨(constants L).incl.eq_iff.1 (by rw [Hom.map_map, e]; simp), (constants L).incl.eq_iff.1 (by rw [Hom.map_comap, e]; simp)⟩
    exact ⟨y, fun u => (Op.rel_graph (v := fun _ => u)).1 (by rw [map, e]; exact Lin.Map.rel_graph.2 rfl)⟩
  choose f h using this
  have graph x : (num A.W fun _ => x).graph = (constants L).incl (f x).graph := by rw [← map]; exact Lin.Sub.rel_ext (by simp [h, funext_iff, Unique.forall_iff])
  have inj {a b} (e : ∀ u, j a u = j b u) : a = b := Op.graph_inj.1 ((constants L).incl.eq_iff.1 (by rw [← map, ← map, DFunLike.ext _ _ e]))
  exact ⟨{
    L, Θ := A.Θ, Kbar := Ω, isClosure := closure, G, galExt := E, flow := β, flow_theta := theta, flow_spec := flow _ _
    scalars := .mk' ⟨⟨f, inj (by simp [h, num_one])⟩, fun x y => inj (by simp [h, num_mul (.const x) (.const y)])⟩ fun x y => inj (by simp [h, num_add (.const x) (.const y)])
    smul_scalars g x := Op.graph_inj.1 ((Op.graph_smul g).trans (On.fixed ((constants L).incl.on_iff.1 (graph x ▸ (anyFrame ..).on_scalar (.const x))) (by simp)))
    τ := A.τ, dvd := A.dvd, matrices := A.W, primes_eq := A.primes_eq, hard := inferInstance
    scalars_eq 𝔉 x := (congrArg _ (𝔉.scalar_eq _ (.const x))).trans (graph x)
    exists_curve := ⟨⟨R.base, swaps, ((R.base.hasZeros (Join.weilBound ℚ).zeta).out (Motives.GaloisCurveConstruction.arithmetic (Motives.GaloisCurveConstruction.toBase R))).binomial⟩, fun _ => rfl⟩ }⟩

end GaussianVarieties
