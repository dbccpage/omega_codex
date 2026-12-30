import Gln.GaussianModel.SteinbergForms.Legs.Points.DenseNeighbours
import Gln.GaussianModel.SteinbergForms.Legs.Points.RationalDirections
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximation.Strong

noncomputable section
namespace SteinbergForms.Legs
open NumberField GaussianFoundations GaussianFoundations.Motives CM Filter Topology
open GaussianFoundations.Ideles (pnorm primeClass)

variable [Datum] {U : Set (Full D)ˣ} {ι : Type} [Finite ι] {P : ι → Prime} {Q : ι → (Full D)ˣ → Prop}

def Leads (U : Set (Full D)ˣ) (P : Prime) (g : (Full D)ˣ) (B : GL (Fin n) Qbar) (g' : (Full D)ˣ) (B' : GL (Fin n) Qbar) : Prop :=
  ∃ k δ, ∃ u ∈ U, Neighbour P B k (B' * glQ δ⁻¹) ∧ k * g * u = Alg.unitOf FullAdeleRing δ * g'

def Prime.Splits (P : Prime) (B : GL (Fin n) Qbar) : Prop :=
  ∃ σ, P.IsFrob σ ∧ (∀ x, σ (Abelian.embeddingQbar place x) = Abelian.embeddingQbar place x) ∧ ∀ j, σ (B.1 0 j) = B.1 0 j

def Prime.Serves (P : Prime) (g : (Full D)ˣ) (Q : (Full D)ˣ → Prop) : Prop :=
  ∃ a ∈ NormOneGroup.level D ∅ 1, ∀ᶠ x in 𝓝 (Addr.fin (P.under baseFieldEmbedding₂) (Finset.notMem_empty _) (g * a.1 * g⁻¹).1), ∀ γ : Gamma D, Alg.of _ γ.1.1 = x → Q (Alg.unitOf FullAdeleRing γ.1 * g)

theorem exists_leads (h : U ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : Ideles.Class F), ∀ g B, ∀ᶠ P in Prime.large, pnorm (P.under baseFieldEmbedding₂) = P.p →
    ∀ g', det g / det g' / primeClass (P.under baseFieldEmbedding₂) ∈ V → ∃ B', Leads U P g B g' B' :=
  (Hecke.exists_neighbour h).imp fun _ h => ⟨h.1, fun g B => (h.2 g B).mono fun _ h d g' m =>
    let ⟨k, δ, u, m, nb, e⟩ := h d g' m
    ⟨B * glQ δ, k, δ, u, m, by rwa [map_inv, mul_inv_cancel_right], e⟩⟩

theorem exists_serves (h : U ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : Ideles.Class F), ∀ g B B', ∀ᶠ P in Prime.large, P.Splits B → P.Splits B' →
    ∀ g', det g / det g' / primeClass (P.under baseFieldEmbedding₂) ∈ V → P.Serves g' (Leads U P g B · B') := by
  refine (Hecke.exists_neighbour h).imp fun _ h => ⟨h.1, fun g B B' => ?_⟩
  filter_upwards [h.2 g B, Hecke.eventually_congruent B B'] with P h line ⟨σ, f, m, b⟩ ⟨σ', f', _, b'⟩ g' mem
  obtain ⟨k, δ, u, mem, nb, e⟩ := h (f.pnorm_eq _ fun _ => m _) g' mem
  refine (line σ σ' f f' m b b' g' δ⁻¹).imp fun a h => ⟨h.1, h.2.mono fun x h γ z => ⟨k, δ * γ.1⁻¹, u, mem, { nb with near := ?_ }, by simp [e, mul_assoc]⟩⟩
  rw [mul_inv_rev, inv_inv]
  exact h _ z

theorem Hecke.exists_patch (i : Function.Injective fun j => (P j).p) (x : ι → NormOneGroup D FullAdeleRing) : ∃ y : NormOneGroup D FullAdeleRing, realMat y.1.1 = 1 ∧
    (∀ j h, Addr.fin ((P j).under baseFieldEmbedding₂) h y.1.1 = Addr.fin _ h (x j).1.1) ∧ ∀ v h, (¬∃ j, (P j).under baseFieldEmbedding₂ = v) → Addr.fin v h y.1.1 = 1 := by
  have inj : Function.Injective fun j => (P j).under baseFieldEmbedding₂ := fun a b e => i <| Subtype.ext <| by_contra fun z =>
    Ideal.IsPrime.notMem_of_isCoprime_of_mem (I := ((P b).under baseFieldEmbedding₂).asIdeal) ((Nat.coprime_primes (P a).p.2 (P b).p.2).2 z).cast
      (by rw [← show (P a).under baseFieldEmbedding₂ = (P b).under baseFieldEmbedding₂ from e]; simpa using (P a).mem) (by simpa using (P b).mem)
  obtain ⟨y, r, f⟩ := Addr.exists_fin_eq (1 : Full D) (fun v h => Addr.fin v h (Function.extend (fun j => (P j).under baseFieldEmbedding₂) x 1 v).1.1) <| by
    filter_upwards [Addr.eventually_integral (1 : Full D), (Set.finite_range fun j => (P j).under baseFieldEmbedding₂).eventually_cofinite_notMem] with v a b
    rwa [Function.extend_apply' _ _ _ b]
  replace r : realMat y = 1 := by simpa only [← realAddr_realMat, realMat_realAddr, map_one] using congrArg realMat r
  have e : reducedNorm₂ y = 1 := Scal.ext_real (B := D) (fun w => by rw [← Split.det_mat, show (realSplit D ∅ w).mat y = 1 from congrFun r w]; simp)
    fun v h => by rw [← Addr.reducedNorm_finiteComponent, f]; simp
  exact ⟨⟨(isUnit_reducedNorm₂.1 (e ▸ isUnit_one)).unit, mem_G.2 e⟩, r, fun j h => (f _ h).trans (by rw [inj.extend_apply]),
    fun v h z => (f v h).trans (by rw [Function.extend_apply' _ _ _ z]; exact map_one _)⟩

theorem exists_of_serves {g : ι → (Full D)ˣ} (i : Function.Injective fun j => (P j).p) (h : ∀ j, (P j).Serves (g j) (Q j)) :
    ∃ γ : Gamma D, ∀ j, Q j (Alg.unitOf FullAdeleRing γ.1 * g j) := by
  choose a _ h using h
  obtain ⟨y, -, e, -⟩ := Hecke.exists_patch i fun j => G.conj (g j) (a j)
  have (v : Ideles.Place F) : ∀ᶠ x in 𝓝 (Addr.fin v (Finset.notMem_empty _) y.1.1), ∀ j, (P j).under baseFieldEmbedding₂ = v → ∀ γ : Gamma D, Alg.of _ γ.1.1 = x → Q j (Alg.unitOf FullAdeleRing γ.1 * g j) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (by rintro rfl; rw [e]; exact h j)
  choose ε pos near using fun v => (Metric.nhds_basis_ball.comap _).eventually_iff.1 (Alg.coords.toHomeomorph.isInducing.nhds_eq_comap (Addr.fin v _ y.1.1) ▸ this v)
  refine (Γ.exists_near (Set.finite_range fun j => (P j).under baseFieldEmbedding₂) y pos).imp fun γ l j => near _ (mem_ball_iff_norm.2 ?_) j rfl γ rfl
  simpa only [map_sub, Addr.fin_addr, ContinuousLinearEquiv.coe_toHomeomorph] using l _ ⟨j, rfl⟩ (Finset.notMem_empty _)

theorem exists_sl_of_serves {K : Type} [NontriviallyNormedField K] (s : Split D FullAdeleRing K) (h : U ∈ 𝓝 1) : ∃ S ∈ Prime.large, ∀ {ι : Type} [Finite ι] {P : ι → Prime}
    {Q : ι → (Full D)ˣ → Prop} {g}, (Function.Injective fun j => (P j).p) → (∀ j, P j ∈ S ∧ (P j).Serves g (Q j)) → ∃ a, ∃ u ∈ U, ∀ j, Q j (g * (s.sl a).1 * u) := by
  obtain ⟨N, o, level⟩ := exists_level_subset (interior_mem_nhds.2 h)
  have apart : ∀ᶠ v in cofinite, s.val (Scal.single ∅ v 1) = 0 := Set.Subsingleton.finite fun v a w b => by_contra fun z => mul_ne_zero a b <| by
    rw [← map_mul, ← map_zero s.val]
    exact congrArg _ (Scal.ext (by simp) fun u h => by obtain rfl | e := eq_or_ne u v <;> simp [Scal.fin_single_ne, *])
  refine ⟨_, (Prime.tendsto_under baseFieldEmbedding₂).eventually (apart.and (Ideles.eventually_norm_nat F o)), fun {ι} _ P Q g i h => ?_⟩
  choose large a mem h using h
  obtain ⟨y, real, e, one⟩ := Hecke.exists_patch i a
  have inv {v h} {y a : NormOneGroup D FullAdeleRing} (e : Addr.fin v h y.1.1 = Addr.fin v h a.1.1) : Addr.fin v h y.1⁻¹.1 = Addr.fin v h a.1⁻¹.1 :=
    Units.inv_unique (u₁ := Units.map (Addr.fin v h).toMonoidHom y.1) (u₂ := Units.map (Addr.fin v h).toMonoidHom a.1) e
  have small {y : Full D} (r : realMat y = 1) (e : ∀ j, ∃ a, a - 1 ∈ Adelic.lattice D ∅ 1 ∧ ∀ h, Addr.fin ((P j).under baseFieldEmbedding₂) h y = Addr.fin _ h a)
      (one : ∀ v h, (¬∃ j, (P j).under baseFieldEmbedding₂ = v) → Addr.fin v h y = 1) : y - 1 ∈ Adelic.lattice D ∅ N := by
    refine ⟨realMat_eq_zero.1 (by simp [r]), Addr.mem_multiples_iff_fin.2 fun v h => ?_⟩
    obtain ⟨j, rfl⟩ | z := em (∃ j, (P j).under baseFieldEmbedding₂ = v)
    · obtain ⟨a, m, e⟩ := e j
      simpa only [(large j).2, map_sub, e, Nat.cast_one, norm_one] using Addr.mem_multiples_iff_fin.1 m.2 _ h
    · rw [map_sub, one v h z, map_one, sub_self, map_zero, norm_zero]; exact norm_nonneg _
  have inside : y.1 ∈ interior U := level ⟨small real (fun j => ⟨_, (mem j).1, e j⟩) one,
    small (by simpa only [map_mul, real, mul_one, map_one] using congrArg realMat y.1.inv_mul) (fun j => ⟨_, (mem j).2, fun h => inv (e j h)⟩)
      fun v h z => (inv (a := 1) ((one v h z).trans (map_one _).symm)).trans (map_one _)⟩
  obtain ⟨⟨γ, b⟩, u, near⟩ := (s.directFactor.denseRange (NormOneGroup.of FullAdeleRing)).mem_nhds (x := G.conj g y) <|
    (ContinuousAt.eventually_mem (f := fun x : NormOneGroup D FullAdeleRing => g⁻¹ * x.1 * g) (by fun_prop) (s := U) (by simpa [mul_assoc] using mem_interior_iff_mem_nhds.1 inside)).and <|
    eventually_all.2 fun j => (Continuous.tendsto' (f := fun x : NormOneGroup D FullAdeleRing => Addr.fin ((P j).under baseFieldEmbedding₂) (Finset.notMem_empty _) x.1.1) (by fun_prop) _ _
      (by simp only [G.val_conj, Units.val_mul, map_mul, e])).eventually (h j)
  have conj (g) (b) : (s.sl (s.slAt (G.conj g (s.sl b)))).1 = g * s.gl b.toGL * g⁻¹ := by
    rw [s.conj_gl]; exact congrArg s.gl (Units.ext (show s.mat (g * s.gl b.toGL * g⁻¹).1 = _ by rw [s.conj_gl, s.mat_gl]))
  refine ⟨s.slAt (G.conj (g⁻¹ * Alg.unitOf FullAdeleRing γ.1) (s.sl b⁻¹)), _, u, fun j => ?_⟩
  convert near j γ ?_ using 1
  · rw [conj]; simp [Split.directFactor, mul_assoc]
  show _ = Addr.fin _ _ (Alg.of FullAdeleRing γ.1.1 * (s.gl b.toGL).1)
  have : Away.fin ((P j).under baseFieldEmbedding₂) (Finset.notMem_empty _) s.idem = 0 := by
    simpa using congrArg (Away.fin ((P j).under baseFieldEmbedding₂) (Finset.notMem_empty _)) (s.val_eq_zero.1 (large j).1)
  rw [s.val_gl, ← s.idem_smul_single, map_mul, map_add, Addr.fin_smul, this, zero_smul, add_zero, map_one, mul_one, Addr.fin_addr]

end SteinbergForms.Legs
