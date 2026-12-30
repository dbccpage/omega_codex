import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.ArtinFrobeniusLifts
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.InnerBranches
import Gln.GaussianModel.SteinbergForms.Crossing.FrobeniusWeilCoefficient
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Defs
import Gln.GaussianModel.SteinbergForms.Adic.Prime
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticesCocompact
import Gln.GaussianModel.SteinbergForms.Legs.Points.DenseNeighbours
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.GroundFieldCounts

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Sheets SteinbergForms.Local
open GaussianFoundations.Ideles (pnorm)
variable [Datum]

theorem eventually_splitPrime : ∀ᶠ v : Ideles.Place F in cofinite, ∀ (p : ℕ) [Fact p.Prime], pnorm v = p → ∃ P : SplitPrime D p, P.place = v ∧ P.full.Integral := by
  filter_upwards [eventually_split_padic D ∅] with v h p _ e
  obtain ⟨s, a, i⟩ := h p e
  let P : SplitPrime D p := ⟨v, s.val.comp (algebraMap F FullAdeleRing), fun x => (a _).trans (congrArg norm (Away.fin_algebraMap (h := Finset.notMem_empty v) ..)), s.mat.comp (Alg.of FullAdeleRing),
    fun x => .trans (congrArg s.mat (Alg.of_algebraMap ..)) (s.mat_algebraMap _)⟩
  have : ⇑P.full.single = s.single := P.denseRange_mat.equalizer P.full.continuous_single s.continuous_single (funext fun d => by
    refine .trans ?_ (s.single_mat _).symm
    rw [Function.comp, ← P.split_of (Finset.notMem_empty _), Split.single_mat, (P.isAt_split _).idem_eq, a.idem_eq])
  exact ⟨P, rfl, fun N m => this ▸ i N m⟩

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} (T : Legs.Tower C.N) (q : Quot C)

section
variable [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱 : Ultrafilter ℕ}

theorem offset_eq (c : Local.Choice) (j : ℕ) : offset c.𝔭 j = c.adele (stretch 0 SteinbergRankThree.Datum.ℓ) ^ j := by
  rw [offset, ← inv_pow, ← map_inv]; congr 1
  refine congrArg c.𝔭.full.gl (inv_eq_iff_eq_inv.2 (Units.ext ?_))
  rw [← map_inv, Local.val_contra, inv_inv, val_stretch _ (by simp), Matrix.diagonal_transpose]
  exact congrArg Matrix.diagonal (funext fun i => by by_cases h : i = 0 <;> simp [h])

structure AtPrime (𝔊 : GroundField S 𝒱) where
  free : (𝒱 : Filter ℕ) ≤ atTop
  dvd (n : ℕ+) : ∀ᶠ t in S.𝒯, n ∣ S.e t
  c : Local.Choice
  under : c.Under 𝔊
  torus : ∃ x : CM.Special, x.Splits c.𝔭
  j : SitedFieldEmbedding T.K₁ 𝔊.K
  trivialValuation : IsTrivialValuationOn (j.comp T.first.const)
  first {ι : Type} [Finite ι] {X : O.L.Sub ι} : C.N.field X → j (T.first.old X) = 𝔊.leg C.N X
  z : C.Z
  artin : (z⁻¹, offset c.𝔭 1) ∈ C.pairs
  splits : 𝔊.Splits q.N (q.f z)
  closed : 𝔊.Closed q.N C.N (q.f z)
  sheet : Sheet q.N (𝔊.leg q.N) (q.f z) (hyperfilter ℕ)
  lines : sheet.FromLines

variable {T q} in
theorem AtPrime.artin_conj {𝔊 : GroundField S 𝒱} (G : AtPrime T q 𝔊) {γ} (h : γ ∈ weil C) (j : ℕ) : (((γ * G.z * γ⁻¹) ^ j)⁻¹, offset G.c.𝔭 j) ∈ C.pairs := by
  obtain ⟨c, r⟩ := (SteinbergRankThree.Artin.mem_group _).1 h
  have : ((γ * G.z * γ⁻¹)⁻¹, offset G.c.𝔭 1) ∈ C.pairs := by simpa [C.mem_pairs, mul_assoc] using mul_mem (mul_mem r (C.mem_pairs.1 G.artin)) (inv_mem r)
  simpa only [offset, Prod.pow_mk, inv_pow, pow_one] using pow_mem this j

end

theorem exists_atPrime {Λ : LanglandsGroupTheory.Labels C.N F} (true : Λ.IsTrue (RayClassTheory.primeDiv O.W CM.baseFieldEmbedding₂)) (sees : q.Sees Λ) :
    ∀ᶠ 𝔭 in cofinite, ∀ [SteinbergRankThree.Datum], SteinbergRankThree.Datum.ℓ = pnorm 𝔭 → ∃ S : O.Stretch, ∃ᶠ 𝔊 in generalGround S (hyperfilter ℕ),
      ∃ G : AtPrime T q 𝔊, G.c.𝔭.place = 𝔭 ∧ ∃ u, Λ.IsFrob 𝔭 u ∧ q.f u = q.f G.z := by
  obtain ⟨Q, a, artin⟩ := q.exists_artin CM.baseFieldEmbedding₂
  obtain ⟨Q', b, frob⟩ := sees.exists_isFrob true
  obtain ⟨N, torus⟩ := CM.exists_splits
  have large := tendsto_pnorm (F := F)
  have all := (exists_splits q.N q.lie CM.baseFieldEmbedding₂ (a.and b)).and frob
  replace all := (eventually_comap.1 (all.filter_mono Nat.Primes.coe_nat_injective.comap_cofinite_eq.le)).filter_mono Nat.cofinite_eq_atTop.ge
  filter_upwards [artin, eventually_splitPrime, large.eventually all, large.eventually Local.eventually_large, large.eventually_gt_atTop N] with 𝔭 artin split all big lt _ e
  obtain ⟨h, frob⟩ := all ⟨SteinbergRankThree.Datum.ℓ, Fact.out⟩ e
  obtain ⟨P, rfl, int⟩ := split _ e.symm
  rw [← e] at big
  obtain ⟨c, rfl⟩ := exists_choice P int (big Fact.out)
  obtain ⟨x, torus⟩ := torus {c.𝔭.place} (by simpa [lt] using e ▸ Fact.out)
  specialize torus _ c.𝔭 (by simp)
  obtain ⟨S, dvd, h⟩ := h rfl T.absolute (σ := c.num.comp CM.baseFieldEmbedding₂) (𝔭 := c.𝔭.place) ⟨by nth_rw 2 [e]; exact Ideal.absNorm_mem _, fun a l => by
    rw [RingHom.comp_apply, c.num_embF, norm_algebraMap', c.𝔭.norm_emb] at l; exact (NumberField.FinitePlace.norm_embedding c.𝔭.place a).ge.trans l⟩
  refine ⟨S, fun ⟨s, count, no⟩ => ?_⟩
  obtain ⟨𝔊, 𝓒, φ, mem, splits, keeps, num⟩ := h Nat.hyperfilter_le_atTop count
  obtain ⟨𝔊', ⟨g⟩, closed⟩ := splits.exists_closed q.restricts
  obtain ⟨y, det, norm⟩ := Legs.Hecke.exists_idele_reducedNorm_norm_eq_det (c.𝔭.isAt_split (Finset.notMem_empty _)) (step SteinbergRankThree.Datum.ℓ)
  obtain ⟨z, rfl, rel⟩ := artin ⟨_, Fact.out⟩ e.symm φ (closure_mono (fun _ => .imp fun _ => .imp_left And.left) mem) y
    (by simp [norm, step, RamanujanBound.Statement.heckeMatrix, apply_ite Units.val])
  obtain ⟨j, const, old⟩ := (splits.along g).exists_emb T.first (𝓒.along g)
  exact no 𝔊' (g.keepsRanks keeps) ⟨⟨Nat.hyperfilter_le_atTop, dvd, { c with num := 𝔊'.deep.num, num_embF a := g.num_eq ▸ congr($num a).trans (c.num_embF a) },
    ⟨rfl, Local.Choice.hasDirection_of_splits torus⟩, ⟨x, torus⟩, j, const ▸ (𝓒.along g).trivialValuation, old _ _, z,
    by simpa [C.mem_pairs, offset, CM.det, det] using inv_mem rel, splits.along g, closed, _, (splits.larger g _).choose_spec⟩, rfl,
    frob _ e.symm _ (closure_mono (fun _ => .imp fun _ => .imp_left And.right) mem)⟩

theorem nearFrobenius {R : ∀ ⦃p⦄ [Fact p.Prime], SplitPrime D p → C.Z → Prop} {Λ : LanglandsGroupTheory.Labels C.N F} (true : Λ.IsTrue (RayClassTheory.primeDiv O.W CM.baseFieldEmbedding₂))
    (sees : q.Sees Λ) (h : ∀ γ ∈ weil C, C.Z.pos γ = 0 → ∀ᶠ p in atTop, ∀ [SteinbergRankThree.Datum],
    SteinbergRankThree.Datum.ℓ = p → ∀ S : O.Stretch, ∀ᶠ 𝔊 in generalGround S (hyperfilter ℕ), ∀ G : AtPrime T q 𝔊, R G.c.𝔭 (γ * G.z * γ⁻¹)) : NearFrobenius C Λ q.f.1.1.ker R := by
  intro Γ
  have large := tendsto_pnorm (F := F)
  filter_upwards [exists_atPrime T q true sees, large.eventually (Γ.eventually_all.2 fun γ _ => h (C.Z.phase γ)
    (by rw [C.Z.phase_apply]; simpa [Subgroup.mul_mem_cancel_left, Subgroup.mul_mem_cancel_right] using C.real_mem_group _ _) (by simp))] with 𝔭 a b one
  have := Fact.mk one
  obtain ⟨_, e⟩ := exists_datum (pnorm 𝔭)
  obtain ⟨S, a⟩ := a e
  obtain ⟨𝔊, ⟨G, pl, u, fr, eq⟩, b⟩ := (a.and_eventually (Γ.eventually_all.2 fun γ m => b γ m e S)).exists
  refine ⟨_, _, G.c.𝔭, G.z, u, pl, G.c.integral, fr, show q.f.1 _ = 1 by rw [map_mul, map_inv]; exact mul_inv_eq_one.2 eq.symm, fun γ m => ?_⟩
  simpa only [phase_conj, Subgroup.coe_inv] using b γ m G

end SteinbergForms.Crossing.Fibres
