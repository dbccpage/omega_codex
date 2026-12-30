import Gln.GaussianModel.MaassForms.Congruence.Smoothing.ConstantAutomorphisms
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
noncomputable section
namespace Maass.Congruence.Smoothing
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Function Filter Topology Equiv

variable {ι κ : Type} [Finite ι] [Finite κ] {R R' S A : Set Site}

theorem exists_room (c : R.Countable) (c' : R'.Countable) (d : Disjoint R R') :
    ∃ U : Set Site, U.Countable ∧ Disjoint U R' ∧ ∀ A : Set Site, A.Countable → ∃ g : Perm Site, (∀ s ∈ R, g s = s) ∧ g '' A ⊆ U := by
  have e := Set.Infinite.natEmbedding (R ∪ R')ᶜ fun f => Set.not_countable_univ (Set.union_compl_self _ ▸ (c.union c').union f.countable)
  refine ⟨R ∪ .range (e · |>.1), c.union (Set.countable_range _), d.union_left (Set.disjoint_left.2 fun _ ⟨n, h⟩ m => (e n).2 (.inr (h ▸ m :))), fun A a => ?_⟩
  have a := a.mono (Set.sdiff_subset (t := R))
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 a
  obtain ⟨h, k⟩ := Site.exists_extend a ((Subtype.val_injective.comp e.injective).comp_injOn i)
  obtain ⟨g, x, y⟩ := Site.exists_glue₂ c a 1 h Set.disjoint_sdiff_right
    (Set.disjoint_right.2 fun _ ⟨s, m, q⟩ r => (e (f s)).2 (.inl (by simpa [← q, k s m] using r)))
  refine ⟨g, x, Set.image_subset_iff.2 fun s m => ?_⟩
  by_cases r : s ∈ R
  exacts [.inl ((x s r).symm ▸ r), .inr ⟨f s, ((y s ⟨m, r⟩).trans (k s ⟨m, r⟩)).symm⟩]

theorem exists_hasLim {I : Type} {l : Filter I} [Unbounded l] {Ω : I → Lin} [∀ i, Sited (Ω i)] (c : R.Countable) {p : ℝ → ∀ i, (Ω i).Sub ι → Prop}
    (h : ∀ δ > 0, ∀ᶠ i in l, ∃ Z, p δ i Z) (mono : ∀ {ε δ i Z}, 0 < ε → ε ≤ δ → p ε i Z → p δ i Z)
    (copy : ∀ {δ i Z} (g : Perm Site), (∀ s ∈ R, g s = s) → p δ i Z → p δ i (perm g Z)) : ∃ Z, HasLim Z ∧ ∀ δ > 0, ∀ᶠ i in l, p δ i (Z i) := by
  obtain ⟨U, u, -, room⟩ := exists_room c Set.countable_empty (by simp)
  obtain ⟨Z, z⟩ := exists_diagonal_pos h mono
  choose A a o using fun i => exists_on (Z i)
  choose g fix sub using fun i => room _ (a i)
  exact ⟨fun i => perm (g i) (Z i), .of_on u fun i => On.mono (On.image (o i) _) (sub i), fun δ d => (z δ d).mono fun i => copy _ (fix i)⟩

variable {Ω Ω' : Lin} {Θ : Ω.Sub (Unit ⊕ κ)} {X : Ω.Sub ι} {U Q : Ω.Sub Unit} {P : Class Ω} {n : ℕ}

variable (ι) in
def spread (Θ : Ω.Sub (Unit ⊕ κ)) : Ω.Sub (ι ⊕ ι × κ) := (Θ.right ι).reindex ((prodSumDistrib ι Unit κ).trans (.sumCongr (.prodPUnit ι) (.refl _)))

def lower (Θ : Ω.Sub (Unit ⊕ κ)) (X : Ω.Sub ι) : Ω.Sub ι := (spread ι Θ).relPreimage (X.left κ)

theorem rel_spread {x y} : (spread ι Θ).Rel x y ↔ ∀ i, Θ.Rel (fun _ => x i) fun a => y (i, a) := by
  simp only [spread, Lin.Sub.Rel, mem_reindex, mem_right]
  exact forall_congr' fun i => iff_of_eq (congrArg _ (funext (by rintro (a | a) <;> rfl)))

theorem map_lower (φ : Hom Ω Ω') (Θ : Ω.Sub (Unit ⊕ κ)) (X : Ω.Sub ι) : φ (lower Θ X) = lower (φ Θ) (φ X) := by simp [lower, spread]

theorem pHom_turn (φ : PHom P Ω') {Θ} (h : P Θ) (x : P X) : φ (turn Θ X) = turn (φ Θ) (φ X) := by
  have m (f : ι → Mat ((ι × Unit) ⊕ ι) _) (i) : P (Lin.Sub.comap (f i) Θ) := P.comap h
  have y : P ((X.left Unit).comap (.fst : Mat (_ ⊕ ι) _)) := P.comap (P.left x)
  rw [turn, pack, packAlong, φ.map_map _ (P.inf (P.inter (m _)) y), φ.map_inf (P.inter (m _)) y, φ.map_inter (m _), φ.map_comap _ (P.left x), φ.map_left x]
  simp only [φ.map_comap _ h]; rfl

theorem spread_mem (h : P Θ) : P (spread ι Θ) := P.reindex (P.right h)

theorem lower_mem (h : P Θ) (x : P X) : P (lower Θ X) := P.relPreimage (spread_mem h) (P.left x)

theorem exists_spread {V} (h : GraphIso Θ ⊥ ⊤ ⊥ V) : ∃ f : Ω.Map ι (ι × κ), f.graph = spread ι Θ :=
  ⟨((Lin.Map.ofGraph Θ h.source h.slack).right ι).comp (.ofMat (.pull Prod.fst)), rel_ext fun x y => by
    conv_rhs => rw [← Lin.Map.graph_ofGraph Θ h.source h.slack]
    simp [rel_spread, funext_iff, -Lin.Map.graph_ofGraph]⟩

variable [Tensor Ω]

theorem exists_cancel_of {Θ} (o : On S U) (q : On Sᶜ Q) (h : GraphIso Θ ⊥ (⊤ : Ω.Sub Unit) ⊥ ((U ⊓ Q).pow (Fin n))) (c : A.Countable) (a : On A Θ) (a' : On A Q) :
    ∃ c : Cancel S ⊥ U, c.new = A \ S ∧ (∀ P : Class Ω, P Θ → P Q → c.In P) ∧ ∀ X : Ω.Sub ι, c.down X = lower Θ X := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : Ω.Map _ _, ψ.graph = Θ := ⟨_, Lin.Map.graph_ofGraph Θ h.source h.slack⟩
  refine ⟨⟨n, ψ, Q, A \ S, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, bot_le, Class.bot _, o, On.inter a' q, On.mono a (by simp), ?_, ?_⟩,
    rfl, fun _ => And.intro, fun X => ?_⟩
  · ext x; simpa using (h.mem_kernel (x := x)).symm
  · rw [pow_bot, sup_bot_eq, bot_sup_eq]; ext; simp [h.mem_target, -mem_pow]
  · ext y; simp only [Cancel.mem_down, pow_bot, sup_bot_eq, lower, mem_relPreimage, rel_spread, Lin.Map.rel_graph, mem_left]
    exact ⟨fun h => ⟨fun p => ψ (fun _ => y p.1) p.2, h, fun _ => rfl⟩, fun ⟨z, h, e⟩ => by simpa only [e]⟩

theorem exists_cancel_in [Complete Ω] {F : SubField Ω} (r : F.Rich) (u : F U) (c : S.Countable) (o : On S U) (l : 1 ≤ n * rk U)
    (room : ∀ A : Set Site, A.Countable → ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ g '' A ⊆ R) :
    ∃ (c : Cancel S ⊥ U) (Θ : Ω.Sub (Unit ⊕ Fin n)), c.new ⊆ R ∧ c.In F.toClass ∧ F Θ ∧ On R Θ ∧ ∀ X : Ω.Sub ι, c.down X = lower Θ X := by
  obtain ⟨Q, q, f, rQ⟩ := r.ample.exists_rk c (t := (n * rk U)⁻¹) (by positivity) (inv_le_one_of_one_le₀ l)
  obtain ⟨Θ, t, h⟩ := r.exists_graphIso (E := (⊤ : Ω.Sub Unit)) (F := (U ⊓ Q).pow (Fin n)) F.bot F.top F.bot (by in_class) bot_le bot_le
    (by rw [rk_pow, (On.indep_compl o f).rk_inf, rQ, Nat.card_fin, ← mul_assoc, mul_inv_cancel₀ (by linarith)]; simp)
  obtain ⟨A, a, x, y⟩ := Site.exists_large ((eventually_on Θ).and (eventually_on Q))
  obtain ⟨g, fix, sub⟩ := room A a
  have h := h.hom (perm g : Emb Ω Ω).toHom
  simp only [Lax.map_bot, Lax.map_top, Lax.map_pow, Hom.map_inf, On.fixed o fix] at h
  obtain ⟨d, new, m, e⟩ := exists_cancel_of (ι := ι) o (by simpa only [g.image_compl, Site.image_of_fix fix] using On.image f g) h (a.image g)
    (On.image x g) (On.image y g)
  exact ⟨d, _, new ▸ Set.sdiff_subset.trans sub, m _ (F.perm_mem g t) (F.perm_mem g q), F.perm_mem g t, On.mono (On.image x g) sub, e⟩

end Maass.Congruence.Smoothing
