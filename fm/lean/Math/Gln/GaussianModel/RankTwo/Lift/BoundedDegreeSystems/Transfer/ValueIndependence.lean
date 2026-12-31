import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Set Lift

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N N' : Amb K P} {M X : K.Mod Unit} {v : Weight P} {θ : ℝ}

theorem len_le_add_kernel (l : X ≤ M) (b : M ≲ ball 0) (t : 0 ≤ θ) (A B : K.Sub Unit) :
    len X (twist θ M ⊔ sub A) ≤ len X (twist θ M ⊔ sub B) + θ * exc B A := by
  have i : X ⊓ (twist θ M ⊔ sub B) ≤ sub B ⊓ M ⊔ twist θ M := by rw [sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (twist_le M t)]; order
  have := len_triangle X (X ⊓ (twist θ M ⊔ sub B)) (twist θ M ⊔ sub A)
  rw [len_inf] at this
  grw [this, len_mono_left i _, len_sup_of_le le_sup_left,
    len_le_of_sub_le (Y := sub B ⊓ M) t (le_sup_of_le_left ((twist θ).mono inf_le_right)) le_sup_right, inf_le_left (a := sub B), span_sub]

theorem share_congr (n : N.Valid) (s : N'.source = N.source) (r : N'.rank = N.rank) {f : P → ℝ} (b : Bdd f) (d : ∀ z, dist (N.kernel z) (N'.kernel z) ≤ f z)
    (e : v f = 0) (l : X ≤ N.source) (t : 0 ≤ θ) : N'.share v θ X = N.share v θ X := by
  have h (A B : P → K.Sub Unit) (d : ∀ z, dist (B z) (A z) ≤ f z) :
      v.lenShare (vanish N.source A fun _ => θ) X ≤ v.lenShare (vanish N.source B fun _ => θ) X := by
    refine (v.mono (g := fun z => len X (vanish N.source B (fun _ => θ) z) + θ * f z) (fun z => ?_) (bdd_len X _)
      ((bdd_len X _).add (by fun_prop))).trans (by simp [e, Weight.lenShare])
    grw [← d, ← excess_le_dist₂]; exact len_le_add_kernel l n.integral.within t ..
  rw [Amb.share, s, r, le_antisymm (h _ _ d) (h _ _ fun z => dist_comm (N.kernel z) _ ▸ d z), Amb.share]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {N N' : Space ℋ.K ℋ.Q.P}

theorem Huge.Models.congr {𝒰 u V κ a A H ε X} (h : ℋ.Models 𝒰 u V κ a A H ε N.toSample₂) (n : N.Valid) (n' : N'.Valid) (r : ℋ.Reduces u X N.toSample₂)
    (r' : ℋ.Reduces u X N'.toSample₂) : ℋ.Models 𝒰 u V κ a A H ε N'.toSample₂ := by
  obtain ⟨C, F, B, b, rfl, e⟩ := r
  obtain ⟨B', b', e'⟩ := Huge.reduces_iff.1 r'
  have := b.hasLim; have := b'.hasLim; have := ℋ.Q.w.nonempty
  obtain ⟨T, cT, oC, oB⟩ := exists_common_sites (ℋ.emb u C) B
  obtain ⟨T', cT', oB'⟩ := b'.hasLim.out
  have rank {B} [HasLim B] {N : Space ℋ.K ℋ.Q.P} (n : N.Valid) (e : sampledSystem₂ (ℋ.emb u C) B = N.toSample₂) (z) : exc (ℋ.emb u C) (B z) = N.rank := by
    simpa [← e] using congrFun n.rank_toSample z
  have : N'.rank = N.rank := (Huge.Holds.rank_eq ⟨n', r'.isLattice⟩).trans (Huge.Holds.rank_eq ⟨n, e ▸ (b.reduces C).isLattice⟩).symm
  let M : Space ℋ.K ℋ.Q.P := ⟨T ∪ T', ℋ.emb u C, B, N.rank⟩
  let M' : Space ℋ.K ℋ.Q.P := { M with kernel := B' }
  have m : M.Valid := ⟨cT.union cT', On.inl oC, fun z => On.inl (oB z), (rank n e :), n.rank_pos⟩
  have m' : M'.Valid := ⟨cT.union cT', On.inl oC, fun z => On.inr (oB' z), fun z => (rank n' e' z).trans this, n.rank_pos⟩
  have null {v} (i : v ∈ ℋ.means) : (v fun z => dist (B z) (B' z)) = 0 := ((ℋ.generic_of_mem i u).mean_dist (b.of_mem i) (b'.of_mem i)).trans (dist_self _)
  have page (U) : (ℋ.Q.w.restrict U fun z => dist (B z) (B' z)) = 0 := le_antisymm
    (by rw [Weight.restrict_apply]; exact (ℋ.Q.w.mono (indicator_le_self' fun _ _ => dist_nonneg)).trans (null Huge.w_mem).le)
    (Weight.nonneg _ fun _ => dist_nonneg)
  have s {v X θ} := share_congr (N' := M'.amb) (v := v) (X := X) (θ := θ) m.amb rfl rfl (Bdd.dist B B') fun _ => le_rfl
  rw [← e']; change ℋ.Models _ _ _ _ _ _ _ _ M'.toSample₂
  refine ⟨m'.hulls_iff.2 ⟨fun i k t l w => ?_, fun u i k t => ?_⟩, m'.maximum_iff.2 fun U u t i X l => ?_, ?_⟩
  · rw [s (null Huge.w_mem) l t.1, s (null Huge.γ_mem) l i.1]; exact (h.hulls M m e).lower i k t l w
  · obtain ⟨I, l, w, x⟩ := (h.hulls M m e).upper u i k t
    exact ⟨I, l, w, by rw [s (page _) l t.1, s (null Huge.γ_mem) l i.1]; exact x⟩
  · rw [s (page _) l i.1, s (null Huge.γ_mem) l (mul_nonneg (Weight.prob_nonneg ..) i.1)]; exact h.maximum M m e U u t i X l
  intro L W l w o p q
  obtain ⟨Z, z, d, -, f⟩ := Space.exists_off (congrFun w.rank_toSample) w.rank_pos m.countable
  refine (m'.matches_iff z d).2 (fun k X J i c lx x o lj y => ?_) L W l w o p f.symm
  rw [share_congr (N' := M'.amb * Z.amb) (m.amb.mul z.amb d) rfl rfl (Bdd.dist B B') 
    (fun z => (dist_sup_sup (B z) (Z.kernel z) (B' z) (Z.kernel z)).trans (by simp)) (null Huge.γ_mem) lj i.1]
  exact h.matched M Z m z d e (f.trans q) i c lx x o lj y

end RankTwoForms.Heights
