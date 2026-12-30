import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.HiddenBits
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.AdditionalOperators

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Motives.Split GaussianFoundations.TestsBoundedBy Filter Equiv
variable {L K : Lin} [World L] {F : Type} [Field F] [NumberField F]

theorem exists_link_hom (T : Link L K) {R : Type} [Ring R] (c : R →+* Placement → End L) (h : ∀ a, ∃ f, T.To (c a) f) :
    ∃ ρ : R →+* End K, ∀ a, T.To (c a) (ρ a) := by
  choose f t using h
  have sub a b : f (a - b) = f a - f b := T.eq (t _) (T.sub (t a) (t b)) (by simp)
  exact ⟨.mk' ⟨⟨f, T.eq (t 1) T.one (by simp)⟩, fun a b => T.eq (t _) (T.mul (t a) (t b)) (by simp)⟩ (AddMonoidHom.ofMapSub f sub).map_add, t⟩

def blocks : ℕ × Site ≃ Site := (Cardinal.eq.1 (by
  rw [← Cardinal.mul_def]; exact Cardinal.mul_eq_right (by simp) (Cardinal.mk_le_aleph0.trans (by simp)) (Cardinal.mk_ne_zero _))).some

def onBlocks (S : Set ℕ) : Set (End L) := {a | On {s | (blocks.symm s).1 ∈ S} a.graph}

def block (n : ℕ) : Site ↪ Site := ⟨fun t => blocks (n, t), fun _ => by simp⟩

def copyAt (s : Site) : End L →+* Placement → End L := RingHom.pi fun p => (move (block (p s))).onEnd Unit

theorem lies_copyAt {s} {I : Finset Site} (m : s ∈ I) (a : End L) : Lies onBlocks I (copyAt s a) := by
  refine ⟨.of_forall fun p => ?_, fun h => by simp [copyAt, h s m]⟩
  have := on_move (block (p s)) a.graph
  rw [Hom.map_graph] at this
  exact On.mono this (Set.range_subset_iff.2 fun t => ⟨s, m, congr($(blocks.symm_apply_apply (p s, t)).1).symm⟩)

theorem size_copyAt {a : End L} {D} (h : Size a D) (s p) : Size (copyAt s a p) D := size_move _ h

section
variable [Ranked K] [Degrees K] (H : Hidden L K) {I J : Finset Site} {a b : Placement → End L} {f g : End K}

theorem hidden_comm (d : Disjoint I J) (l : Lies onBlocks I a) (m : Lies onBlocks J b) (t : H.To a f) (u : H.To b g) : Commute f g := by
  refine H.eq (H.mul t u) (H.mul u t) ?_
  filter_upwards [l.mem, m.mem, eventually_injOn (I ∪ J)] with p x y i
  exact commute_of_indep (On.indep x y (((Finset.disjoint_coe.2 d).image i (by simp) (by simp)).preimage fun s => (blocks.symm s).1))

theorem hidden_size {D} (t : H.To a f) (s : ∀ p, Size (a p) D) : Size f (H.div D) :=
  let ⟨_, u, s⟩ := H.exists_to s; H.eq u t (by simp) ▸ s

end

theorem exists_transfer_bits (M : LargeMatrices F L) {C} (Q : ∀ T : Finset Site, Cube L T C) : ∃ (L' : Lin) (_ : World L'),
    (Neutral : Class L').HasSwaps ∧ Nonempty (GaussianFoundations.Statement.BitPermutationGraphs L') ∧ Nonempty (Transfer (onBlocks (L := L)) ∅ L') := by
  obtain ⟨K, _, _, _, H, B, ign, ignθ⟩ := exists_hidden_bits Q
  obtain ⟨act, graph⟩ := exists_ofEnd M.act M.mem_graph
  have size {a : Large F} {D} (h : SizeLe a.1 D) : Size (act a) (Finsupp.linearCombination ℝ M.div D) :=
    size_iff.2 (graph a ▸ ⟨M.bdl_graph a, (M.deg_graph h).ge⟩)
  choose mat tm using fun s => exists_link_hom H.toLink ((copyAt s).comp act) fun a =>
    (H.exists_to (size_copyAt (size (exists_size a).choose_spec) s)).imp fun _ => And.left
  let W : FirstWorld F K := {
    div := H.div ∘ M.div
    div_nonneg v := inf_eq_left.1 (by simpa [M.div_nonneg] using (H.div_inf 0 (M.div v)).symm)
    divisorDegree_div v := (H.divisorDegree_div _).trans (M.divisorDegree_div v)
    div_inf h := by simp only [Function.comp_apply, ← H.div_inf, M.div_inf h, map_zero]
    mat s := toEnd.comp (mat s)
    mat_congr s a b h := congrArg toEnd (H.eq (tm s a) (tm s b) (by
      simp [show act a = act b from Lin.Map.graph_injective (by ext; simp only [graph, M.mem_graph, M.act_congr h])]))
    mat_morphism s a D h := Finsupp.apply_linearCombination ℝ H.div M.div D ▸ mor_toEnd (hidden_size H (tm s a) (size_copyAt (size h) s))
    mat_mat a b h := (hidden_comm H (by simpa) (lies_copyAt (Finset.mem_singleton_self _) _) (lies_copyAt (Finset.mem_singleton_self _) _) (tm _ a) (tm _ b)).map toEnd
    index σ := toEnd (H.θ σ)
    index_one := congrArg toEnd H.θ_one
    index_mul h _ := congrArg toEnd (H.θ_mul _ h)
    index_morphism _ := mor_toEnd (H.size_θ _)
    index_mat {_ σ} s a _ := congrArg toEnd (H.conj (σ := σ) (tm s a) (tm (σ s) a))
    gate γ := toEnd (B.gate γ)
    gate_one := congrArg toEnd B.gate_one
    gate_mul h h' := congrArg toEnd (B.gate_mul h h')
    isMorphismGate _ := mor_toEnd (B.size_gate_zero _)
    commuteGateMatrix s a _ := ((ign (tm s a)).gate _).map toEnd
    commuteGateIndex _ _ := ((ignθ _).gate _).map toEnd
    q := B.q, neutral_q := B.neutral, integrable_q := B.integrable, gate_q := B.gateApplyMem, move_q := B.move_q
    pair_q := ⟨1, one_pos, by simp [B.pair]⟩
    mat_q s a := (ign (tm s a)).q
    index_q ξ t _ := (ignθ _).q ξ t }
  have conj (σ : finitary) {a f g} (t : H.To a f) (u : H.To (fun p => a (p ∘ σ.1)) g) : SemiconjBy (W.θ σ).1 (toEnd f) (toEnd g) :=
    (SemiconjBy.mul_left (H.conj t u) ((ign t).gate _)).map toEnd
  let X : First.Extra W := {
    gen I x := ∃ f a D, Lies onBlocks I a ∧ (∀ p, Size (a p) D) ∧ H.To a f ∧ toEnd f = x
    mono le := fun ⟨f, a, D, l, r⟩ => ⟨f, a, D, ⟨l.mem.mono fun p m => On.mono m fun _ m => Set.image_mono le m, fun h => l.fixed fun s m => h s (le m)⟩, r⟩
    comm d := by rintro ⟨f, a, -, l, -, t, rfl⟩ ⟨g, b, -, m, -, u, rfl⟩; exact (hidden_comm H d l m t u).map toEnd
    old d := by
      rintro ⟨f, a, D, l, s, t, rfl⟩ h
      cases h with
      | mat b m => exact (hidden_comm H d l (lies_copyAt m _) t (tm _ b)).map toEnd
      | @index σ k =>
        obtain ⟨g, u, -⟩ := H.exists_to fun p => s (p ∘ σ)
        exact congrArg toEnd (H.conj t (H.eq u t (l.fixed fun s m => k s (Finset.disjoint_left.1 d m)) ▸ u)).symm
      | gate => exact ((ign t).gate _).symm.map toEnd
      | proj r => exact W.mul_proj r (isGraph_toEnd f) ((ign t).q _) ((ign t).q _)
    mor := fun ⟨_, _, _, _, s, t, e⟩ => ⟨_, e ▸ mor_toEnd (hidden_size H t s)⟩
    conj σ := fun ⟨_, _, D, l, s, t, e⟩ => let ⟨g, u, _⟩ := H.exists_to fun p => s (p ∘ σ.1)
      ⟨_, ⟨g, _, D, l.comp σ.1, fun p => s _, u, rfl⟩, e ▸ conj σ t u⟩ }
  obtain ⟨L', w, d, ρ, ⟨swaps, bits, -⟩, o, mor, perm⟩ := X.exists_model_with_further_operators
  exact ⟨L', w, swaps, ⟨bits⟩, ⟨{
    To a g := ∃ f, ∃ m : toEnd f ∈ X.germ.ring, H.To a f ∧ ρ ⟨_, m⟩ = g
    one := ⟨1, one_mem _, H.one, ρ.map_one⟩
    mul := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f * g, mul_mem m n, H.mul t u, e ▸ k ▸ ρ.map_mul ⟨_, m⟩ ⟨_, n⟩⟩
    sub := fun ⟨f, m, t, e⟩ ⟨g, n, u, k⟩ => ⟨f - g, sub_mem m n, H.sub t u, e ▸ k ▸ ρ.map_sub ⟨_, m⟩ ⟨_, n⟩⟩
    eq := by rintro a b _ _ ⟨f, m, t, rfl⟩ ⟨g, n, u, rfl⟩ e; cases H.eq t u e; rfl
    div := d.div ∘ₗ H.div
    div_inf := by simp [H.div_inf, d.div_inf]
    divisorDegree_div := by simp [H.divisorDegree_div, d.divisorDegree_div]
    exists_to {I _ _} l s := let ⟨f, t, z⟩ := H.exists_to s
      have m : toEnd f ∈ X.germ.gen I := .inr ⟨f, _, _, l, s, t, rfl⟩
      ⟨_, ⟨f, X.germ.gen_mem m, t, rfl⟩, o _ _ m, mor _ _ (mor_toEnd z)⟩
    swap s t := by rintro ⟨f, m, x, rfl⟩ ⟨g, n, y, rfl⟩; exact perm s t _ _ (conj _ x y)
    test := False.elim }⟩⟩

end Maass.HardSubspace₂.Charges
