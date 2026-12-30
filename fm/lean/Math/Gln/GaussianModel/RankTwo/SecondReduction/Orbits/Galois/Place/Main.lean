import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.ElementaryDivisors
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.RankPreservation
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations Maass Planes Filter ValuedField Jensen Lin.Sub
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers)

variable {τ : Scale} {Q : Width τ} {L K : Lin} {κ κ' : Type} [Finite κ] [Finite κ']

section
variable [Ranked L] [Ranked K]

def Carries (φ : Spec L K) (𝒜 : Acts Q Adm L) (ℬ : Acts Q Adm K) : Prop := ∀ ⦃a⦄, Entries Adm a → (ℬ.act a).graph = φ (𝒜.act a).graph

namespace Carries
variable {φ : Spec L K} {𝒜 : Acts Q Adm L} {ℬ : Acts Q Adm K} (h : Carries φ 𝒜 ℬ) {ι ι' ι'' : τ → Type} {μ : Type} [Finite μ] [∀ i, Fintype (ι i)]
  [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' μ) {a : ∀ i, Matrix (ι' i) (ι i) Qbar}
include h

theorem op (k : Entries Adm a) : φ (𝒜.op A B a).graph = (ℬ.op A B a).graph := spec_op (fun e => (h e).symm) A B k

theorem oper [Q.Linear] {T} (k : IsOper Adm T) : φ (𝒜.oper κ κ' T).graph = (ℬ.oper κ κ' T).graph := h.op _ _ k.block

theorem coarser {Q' n} {𝒜' : Acts Q' Adm L} {ℬ'} (k : Carries φ 𝒜' ℬ') (c : 𝒜.Coarser 𝒜' n) : ℬ.Coarser ℬ' n := by
  refine ⟨c.width, fun a e => Lin.Map.graph_injective ?_⟩
  rw [h e, c.act_eq a e, k (e.of_entries (c.width.mono fun i w u v => ?_))]
  rw [Matrix.of_apply]; split
  exacts [.inr ⟨⟨_, Nat.div_lt_of_lt_mul (u.2.trans_eq w)⟩, ⟨_, Nat.div_lt_of_lt_mul (v.2.trans_eq w)⟩, rfl⟩, .inl rfl]

theorem range_le (k : Entries Adm a) : (ℬ.op A B a).range ≤ φ (𝒜.op A B a).range := by
  simp only [Lin.Map.range, Lin.Map.image, relImage_top, ← h.op A B k]; exact Lax.map_le ..

variable [𝒜.Faithful] [ℬ.Faithful]

theorem range (k : Entries Adm a) : φ (𝒜.op A B a).range = (ℬ.op A B a).range := .symm <| eq_of_le_of_rk_le (h.range_le A B k)
  ((φ.rk_eq _).trans (tendsto_nhds_unique (Acts.Faithful.ratio_rank A B k) (Acts.Faithful.ratio_rank A B k))).le

theorem range_inf_ker {b} (k : Entries Adm a) (l : Entries Adm b) :
    φ ((𝒜.op A B a).range ⊓ (𝒜.op B C b).ker) = (ℬ.op A B a).range ⊓ (ℬ.op B C b).ker := by
  refine eq_of_le_of_rk_le (le_inf ((φ.mono inf_le_left).trans_eq (h.range A B k)) ((φ.mono inf_le_right).trans fun x m => ?_)) ?_
  · simpa using! (reduces_iff_graph.2 (h.op B C l)).mapsTo (fun x h => Lin.Map.mem_preimage.1 h) x m
  have x := (𝒜.op B C b).rk_exact (𝒜.op A B a).range
  have y := (ℬ.op B C b).rk_exact (ℬ.op A B a).range
  have r := congrArg rk (h.range A B k)
  have s := congrArg rk (h.range A C (l.mul k B.poly))
  simp only [Lin.Map.range, ← Acts.op_comp _ A B C l k, Lin.Map.image_comp, φ.rk_eq] at *
  linarith

variable [Q.Linear]

theorem polys (v) : φ (𝒜.polys κ v) = ℬ.polys κ v := h.range _ _ (IsOper.jet .zero _).block

theorem kernel (v c ε) : φ (𝒜.kernel κ v c ε) = ℬ.kernel κ v c ε := h.range_inf_ker _ _ _ (IsOper.jet .zero _).block (IsOper.jet (.adm c) _).block

theorem multiples {m t} (k : IsMonic Adm Q m t) (v) : φ (𝒜.multiples κ v m) = ℬ.multiples κ v m :=
  h.range_inf_ker _ _ _ (IsOper.jet .zero _).block k.rem.block

end Carries
end

variable [World L] [Sheaves L] [Places L] {W : AllFields τ L} {p : RayPrime} {v : L.Place}

theorem exists_isPlace [HasCopies L] (o : 0 < ord (power W p 1) v) : ∃ (K : Lin) (_ : Tensor K) (_ : ValuedField K) (x : GaussianFoundations.Galois.Point L K),
    IsPlace W p v x ∧ ∀ s, scalarGraph s = x (Adic.Scalars.val ((Numbers.power W p one_pos).toFun s)).graph := by
  obtain ⟨A, s, -⟩ := ValuedLimit.exists_of_places (hyperfilter ℕ) (fun _ => L) (θ := fun _ => 1) (fun _ => Numbers.power W p one_pos) (fun _ => v)
    (.of_forall fun _ => ⟨o, one_pos⟩)
  refine ⟨A.K, _, inferInstance, A.point.comp (udiag _ L).toPoint, fun _ _ _ _ θ f X z => tendsto_nhds_unique (A.tendsto_test f (fun _ => X) z) (by simp), ?_⟩
  simpa only [mul_one] using! s

namespace IsPlace
variable [Tensor K] [ValuedField K] {x : GaussianFoundations.Galois.Point L K} (h : IsPlace W p v x) (o : 0 < ord (power W p 1) v)
include h

theorem valuedExt (V : ValuedExt K) : IsPlace W p v (V.emb.toPoint.comp x) := fun _ _ _ _ _ f X z => (V.test_eq f _ z).trans (h f X z)

theorem exists_acts (Φ : Frame W Q) : ∃ 𝒜 : Acts Q Adm K, 𝒜.Faithful ∧ Carries x.toSpec Φ.toActs 𝒜 ∧ IsAdic 𝒜 p (placeAbs o) Φ.sites := by
  obtain ⟨𝒜, e⟩ := exists_acts_spec (φ := x.toSpec) Φ.toActs fun _ => h.map_fst_graph o Φ
  have c : Carries x.toSpec Φ.toActs 𝒜 := fun _ k => (e k).symm
  have a : IsAdic 𝒜 p (placeAbs o) Φ.sites :=
    ⟨placeAbs_ultra o, placeAbs_prime o, fun k => e k ▸ x.on (Φ.on_act k), fun k l => act_eq_relImage (𝒜.act _) _ ▸ h.act_ball o Φ k l (e k)⟩
  refine ⟨𝒜, .mk fun A B _ k => ?_, c, a⟩
  have r := Acts.Faithful.ratio_rank (𝒜 := Φ.toActs) A B k
  rwa [← (le_rk_range a p.2 A B k r).antisymm ((rk_mono (c.range_le A B k)).trans_eq (x.rk_eq _))]

theorem exists_polys (Φ : Frame W (.N τ)) :
    ∃ P : Leaf.Polys τ K, P.sites = Φ.sites ∧ Carries x.toSpec Φ.toActs P.toActs ∧ IsAdic P.toActs p (placeAbs o) P.sites := by
  obtain ⟨𝒜, _, c, a⟩ := h.exists_acts o Φ
  refine ⟨{ toActs := 𝒜, sites := Φ.sites, countable := Φ.finite.countable, «on» := a.on, twice := ?_ }, rfl, c, a⟩
  obtain ⟨g, d⟩ := Site.exists_disjoint Φ.finite.countable Φ.finite.countable
  obtain ⟨G, s, -, m⟩ := Points.Far.exists_tens Φ (Φ.move g) (Finset.disjoint_coe.1 (show Disjoint Φ.sites (Φ.move g).sites by simpa))
  obtain ⟨ℬ, -, e, b⟩ := h.exists_acts o G
  have k {a b} (p : Entries Adm a) (q : Entries Adm b) : (ℬ.act (Leaf.kron a b)).graph = x (Φ.act a * (Φ.move g).act b).graph :=
    m p q ▸ e ((p.kronecker q fun _ _ => Adm.mul).submatrix ..)
  refine ⟨g, ℬ, d, fun _ k => by simpa [s] using b.on k, fun a l => ⟨Lin.Map.graph_injective ?_, Lin.Map.graph_injective ?_⟩⟩
  · rw [k l .one, Acts.act_one, mul_one, c l]
  · rw [k .one l, Acts.act_one, one_mul, ← Hom.map_graph, c l]; exact (congrArg (x ·) (Hom.map_graph ..).symm).trans (x.map_perm g _)

end IsPlace
end RankTwoForms.Integers.Orbits.Galois
