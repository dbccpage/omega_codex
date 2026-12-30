import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.HammingFactors
import Gln.GaussianModel.RankTwo.Multipliers.Jets.MovingSubspacesLeak
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.KernelPerturbation
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Defs

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset SubsystemClass

variable {K L : Ground} {M : Lin} [Tensor M] [Complete M] [IsRich M] {g : ℕ → Perm Site} {S T V : Set Site} {Y D C N A R : (Fun K.k).Sub Unit} {Λ θ : ℝ} {m q r s : ℕ}

theorem leak_share_projection_complement_le {O : Origin₃ K} {B : Ball} {G Z : (Fun K.k).Sub Unit} {c : ℝ} (v : V.Countable) (kg : K.S.V.const G) (kc : K.S.V.const C) (fz : K.S.V.field Z) (fd : K.S.V.field D)
    (e : G ⊓ Z = ⊥) (i : Indep G D) (j : Indep Z D)
    (z : Centre K L) (h : ∀ {M : Lin} [Tensor M] [Complete M] [IsRich M] (ψ : Spot L.S.V.const L.S.V.field M), Disjoint ψ.sites V →
      (∀ X : SubsystemClass _, X.Over L.S.V.const L.S.V.field → ψ.share X = (O.spot z B m).share X) →
      exc (ψ.base (Fun.map z.emb C)) (ψ.base (Fun.const _ (z.value Z)) ⊔ ψ (Fun.map z.emb D)) ≤ c) :
    exc G D * (O.spot z B m).share (z.freeze (subsystemClassMk (G ⊓ (C ⊔ Z)) G D)) ≤ c := by
  obtain ⟨U, u, og, oc, oz, od⟩ := Site.exists_large ((eventually_on G).and ((eventually_on C).and ((eventually_on Z).and (eventually_on D))))
  obtain ⟨ψ, off, -, same⟩ := (O.spot z B m).exists_copy (v.union u)
  rw [Set.disjoint_union_right] at off
  refine le_trans ?_ (h ψ off.1 same)
  obtain p | p := (exc_nonneg G D).eq_or_lt
  · simp [← p]
  have f : K.S.V.field (G ⊓ (C ⊔ Z)) := Class.inf _ (K.S.V.le kg) (Class.sup _ (K.S.V.le kc) fz)
  have cg : L.S.V.const (Fun.map z.emb G) := z.const_value kg ▸ const_mem L _
  have ov : (subsystemClassMk (Fun.const _ (z.value (G ⊓ (C ⊔ Z)))) (Fun.map z.emb G) (Fun.map z.emb D)).Over L.S.V.const L.S.V.field := over_subsystemClassMk.2 ⟨const_mem L _,
    z.const_value kg ▸ (Fun.const _).mono (z.value.mono f (K.S.V.le kg) inf_le_left), cg, field_map _ fd, by simpa using p⟩
  have og' := (Fun.map z.emb).on (On.compl og off.2)
  have od' := (Fun.map z.emb).on (On.compl od off.2)
  obtain ⟨W, a, b⟩ := Indep.exists_common (X := ![G, Z]) (Y := fun _ : Unit => D) (by simp [Fin.forall_fin_two, i, j])
  rw [z.freeze_subsystemClassMk f, ← same _ ov, ψ.share_subsys ov (SitedFieldEmbedding.on _ (z.value.on f (On.compl (Class.inf _ og (Class.sup _ oc oz)) off.2))) og' od', Emb.excess_hom_eq,
    mul_div_cancel₀ _ p.ne', ψ.map_inf_of_indep (L.S.V.le cg) (field_map _ fd) og' od' (On.indep_compl (SitedFieldEmbedding.on _ (a 0)) (SitedFieldEmbedding.on _ (b ()))), ψ.const cg og',
    ← z.const_value kg, ← z.const_value kc, z.value.map_inf (K.S.V.le kg) (Class.sup _ (K.S.V.le kc) fz), z.value.map_sup (K.S.V.le kc) fz]
  let σ := ψ.base.after (Fun.const L.k) fun _ _ => const_mem L
  have on {X : (Fun K.k).Sub Unit} (f : K.S.V.field X) (w : On W X) (u : On U X) : On (W ∩ U) (σ (z.value X)) := σ.on (z.value.on f (On.inter w u))
  have ker := kernel_inf_sup (on (K.S.V.le kg) (a 0) og) (on fz (a 1) oz) (Class.top _)
    (On.mono (ψ.on (field_map z.toHom fd) od' (SitedFieldEmbedding.on _ (b ()))) (by have := off.2; grind))
  rw [inf_top_eq, ← Hom.map_inf, ← z.value.map_inf (K.S.V.le kg) fz, e] at ker
  change exc (σ (z.value G ⊓ (z.value C ⊔ z.value Z))) (σ (z.value G) ⊓ _) ≤ exc (σ (z.value C)) (σ (z.value Z) ⊔ _)
  simp at ker
  rw [← ker, Hom.map_inf, Hom.map_sup, Hulls.excess_inf_right_of_le₂ inf_le_left]
  exact (excess_mono₃ inf_le_right le_rfl).trans ((excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 (le_sup_left (a := σ (z.value Z))), add_zero]))

end RankTwoForms.Binomial
