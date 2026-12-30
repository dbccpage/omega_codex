import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.UniformTwist
import Gln.GaussianModel.SteinbergForms.Crossing.FrobeniusWeilCoefficient
import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.FrobeniusDensity

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Ideles Filter Topology Matrix Crossing Actual
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {U : Wide} {H : Classes U C} {𝓘 : Pool U} {e : LeafGroup → ℝ} {Λ : LanglandsGroupTheory.Labels C.N F}

theorem frequently_prime (Λ : LanglandsGroupTheory.Labels C.N F) : ∃ᶠ v : Place F in cofinite, (pnorm v).Prime := fun h => zero_ne_one <|
  have c (a : ℂ) : IsCoefficient fun _ : Λ.group => a := ⟨continuous_const, 1, 1, fun _ _ => a, by simp⟩
  eq_of_frobenius (c 0) (c 1) (h.mono fun _ => Not.elim) 1

variable (U) in
theorem exists_lift (g : weil C) : ∃ u : pairs U C, u.1.1 = g.1 := by
  obtain ⟨c, m⟩ := (SteinbergRankThree.Artin.mem_group _).1 g.2
  obtain ⟨h, l, rfl⟩ := U.onto c
  exact ⟨⟨(g, h), m, l⟩, rfl⟩

variable (C 𝓘) in
theorem Pool.exists_level : ∃ N ≠ 0, ∃ i : levelPairs C N →* pairs U C, Continuous i ∧ (∀ s, (i s).1 = s.1) ∧ ∀ s (x : 𝓘.I), toGroup (i s) • x = x :=
  have ⟨N, pos, le, level⟩ := exists_steady (U := U) 𝓘.isForm
  have sub : levelPairs C N ≤ pairs U C := fun _ h => ⟨h.1, le h.2⟩
  ⟨N, pos, Subgroup.inclusion sub, continuous_inclusion sub, fun _ => rfl, fun s x => 𝓘.ext (funext fun g => (𝓘.φ_smul ..).trans (level x g _ s.2.2)) (𝓘.a_smul ..)⟩

variable (Λ e) in
def Vectors.Traces (V : Vectors H 𝓘) : Prop := ∀ x y, ∃ θ, Interpolates Λ θ (𝓘.a y · * 𝓘.gram e x y) ∧ ∀ {g : Λ.group} {u : pairs U C}, u.1.1 = g.1⁻¹ → V.val x y u = θ g

variable (H) in
theorem exists_traces (seen : 𝓘.Seen e) (eq : Λ.group = weil C) : ∃ V ∈ 𝓝 (1 : C.Z), ∀ K : Subgroup C.Z, K.Normal → ↑K ⊆ V →
    ∀ good : ∀ ⦃p⦄ [Fact p.Prime] ⦃P : SplitPrime D p⦄ ⦃z⦄, FarClasses H 𝓘 e P z → Prop, (∀ b, NearFrobenius C Λ K fun p _ P z => b < p ∧ ∃ A : FarClasses H 𝓘 e P z, good A) →
    (∀ {p p'} [Fact p.Prime] [Fact p'.Prime] {P : SplitPrime D p} {P' : SplitPrime D p'} {z z'} {A : FarClasses H 𝓘 e P z} {B : FarClasses H 𝓘 e P' z'},
      good A → good B → p ≠ p' → A.Agree (B.far · 0)) → ∃ V : Vectors H 𝓘, V.Traces e Λ := by
  obtain ⟨N, pos, i, cont, val, level⟩ := 𝓘.exists_level C
  have o := isOpenMap_toWeil C pos
  obtain ⟨V, nhd, k⟩ := exists_coefficient (q := toWeil C N) (Continuous.subtype_mk continuous_subtype_val.fst _) o
    (finiteIndex_of_isOpen (C.W.artin CM.baseFieldEmbedding₂).isOpen_group o.isOpen_range) (ρ := H.ρ.comp i) (H.continuous.comp cont)
  obtain ⟨V, nhd, sub⟩ := (mem_nhds_subtype ..).1 nhd
  refine ⟨_, inter_mem nhd ((C.W.artin CM.baseFieldEmbedding₂).isOpen_group.mem_nhds (one_mem _)), fun K normal small good h agree => ?_⟩
  obtain ⟨_, q, _, _, _, _, -, -, -, -, m⟩ := ((frequently_prime Λ).mp (h 0 {1})).exists
  obtain ⟨-, B, b⟩ := m 1 (by simp)
  obtain ⟨_, _, _, _, _, _, -, -, -, -, m⟩ := ((frequently_prime Λ).mp (h q {1})).exists
  obtain ⟨lt, A, a⟩ := m 1 (by simp)
  obtain ⟨V, frob⟩ := FarClasses.exists_vectors seen (agree a b lt.ne')
  refine ⟨V, fun x y => ?_⟩
  obtain ⟨ψ, c, inv, value⟩ := k (pure ()) (fun g b => ∃ u : pairs U C, u.1.1 = g.1 ∧ V.val x y u = b) <| by
    rintro g _ ⟨u, e, -⟩
    refine ⟨fun _ => V.Z ((toGroup u)⁻¹ • y), fun _ => V.l x ∘ₗ mulVecLin (H.ρ u), ?_⟩
    rintro s _ ⟨v, f, rfl⟩
    refine ⟨fun s m => (V.fixed _ (by rw [val]; exact congrArg Subtype.val m)).trans (by rw [level]), Eq.trans ?_ (V.val_eq (u := u * i s) (by simp [e, f, val]))⟩
    rw [Vectors.val, map_mul toGroup, _root_.mul_inv_rev, mul_smul, ← map_inv toGroup (i s), ← map_inv i, level]; simp
  obtain ⟨Γ, span⟩ := c.inv.exists_finset
  refine ⟨_, ⟨c.inv.comp ⟨Subgroup.inclusion eq.le, continuous_inclusion eq.le⟩, ?_⟩, fun {g u} e => (value _ _ ⟨u, e, rfl⟩).symm⟩
  filter_upwards [h q Γ, eventually_all.2 fun x => (𝓘.isForm x).trace.and (seen.isForm x).trace] with 𝔭 h trace one
  obtain ⟨p, _, P, z, u, rfl, int, is, m, cross⟩ := h one
  refine ⟨u, is, fun g => span (Subgroup.inclusion eq.le u) _ (fun γ l => ?_) (Subgroup.inclusion eq.le g)⟩
  rw [← inv (K.subgroupOf _) (fun _ m => sub (small m).1) _ (γ * ⟨_, (small m).2⟩ * γ⁻¹)⁻¹ (inv_mem (normal.conj_mem _ m γ))]
  obtain ⟨big, A, a⟩ := cross γ l
  obtain ⟨v, e⟩ := exists_lift U ⟨_, (SteinbergRankThree.Artin.mem_group _).2 ⟨_, A.artin⟩⟩
  exact value _ _ ⟨v, e.trans (by simp [mul_assoc]), frob (agree a b big.ne') (fun x => ⟨(trace x).1 p P rfl int, (trace x).2 p P rfl int⟩) x y e⟩

end SteinbergForms.Definite.Far
