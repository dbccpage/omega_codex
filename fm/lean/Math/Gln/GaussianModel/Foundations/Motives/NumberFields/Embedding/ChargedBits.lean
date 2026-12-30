import Gln.GaussianModel.Foundations.Assembly.GatesAndCharges
import Gln.GaussianModel.Foundations.Theta.Marks.Bits

noncomputable section
namespace GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Equiv Finsupp Lin.Sub Statement TestsBoundedBy
variable {L : Lin} [World L] {C : ℝ}

theorem mem_of_indep {ι : Type} [Finite ι] {G : Graph L} {a} {X : L.Sub ι} (g : IsGraph G a) (h : Indep G X) {x} (m : x ∈ X) : (fun i => a (x i)) ∈ X := by
  obtain ⟨y, k, e⟩ := (map_tens h .fst).le (show (fun p => x p.2) ∈ _ from mem_tens.2 ⟨by simp [g.map_fst], fun _ => m⟩)
  convert (mem_tens.1 k).2 (.inr ()) using 2 with i
  rw [← (g _).1 ((mem_tens.1 k).1 i)]
  simpa using congr(a ($e ((), i))).symm

variable (L) in
structure Raw extends Steps L where
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  graph : Perm (Site → Bool) → Graph L
  isGraph (γ) : IsGraph (graph γ) (gate γ)
  const_graph {I : Finset Site} {γ} : IsGate ↑I γ → On I (graph γ) ∧ Neutral (graph γ)
  perm_graph {I : Finset Site} {γ δ} (g : Perm Site) : IsGate ↑I γ → (∀ x, δ x ∘ g = γ (x ∘ g)) → perm g (graph γ) = graph δ
  perm_Y (g : Perm Site) (ξ t) : perm g (Y ξ t) = Y (ξ.equivMapDomain g) t
  graph_gate_sends_self {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → Sends (graph γ) (Y ξ t) (Y ξ t)
  move_Y {I : Finset Site} {g : Perm Site} (ξ t) : (∀ s ∉ I, g s = s) → Sends (graph (bits g)) (Y ξ t) (Y (ξ.equivMapDomain g) t)

theorem Raw.exists_bits (S : Raw L) : ∃ (B : BitPermutationGraphs L) (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ) := by
  obtain ⟨v, p, pair⟩ := S.exists_pair
  have move (g : Perm Site) (ξ : Site →₀ ℝ) : (√v)⁻¹ • ξ.equivMapDomain g = ((√v)⁻¹ • ξ).equivMapDomain g := by ext; rfl
  have maps {I : Finset Site} {γ ξ η} (h : IsGate ↑I γ) (k : ∀ t, Sends (S.graph γ) (S.Y ξ t) (S.Y η t))
      (r : ∀ t, rk (S.Y η t) ≤ rk (S.Y ξ t)) t : ∀ x ∈ S.flag ξ t, (fun i => S.gate γ (x i)) ∈ S.flag η t :=
    have h' := isGate_inv h
    let u : Auto L := ⟨⟨_, _, S.isGraph γ, (S.const_graph h).2⟩, ⟨_, _, S.isGraph γ⁻¹, (S.const_graph h').2⟩,
      Subtype.ext (by simp [← S.gate_mul h h', S.gate_one]), Subtype.ext (by simp [← S.gate_mul h' h, S.gate_one])⟩
    u.emb_le.1 (S.emb_flag _ (fun t => u.emb_eq ((S.isGraph γ).sends.1 (k t)) (r t)) t).le
  exact ⟨{ S with
    mem_graph := S.isGraph
    gatePreservesOfSupportedCompl h o _ := mem_of_indep (S.isGraph _) ⟨_, (S.const_graph h).1, o⟩
    q ξ := S.flag ((√v)⁻¹ • ξ)
    const_q ξ t := ⟨On.mono (S.on_flag _ t) (Finset.coe_subset.2 support_smul), S.neutral_flag _ t⟩
    perm_q g ξ := S.emb_flag _ fun t => by rw [move, S.perm_Y]
    q_add ξ η := by rw [smul_add, S.additive]
    mean_q _ := S.mean_flag _
    pair_q ξ η := by
      rw [pair, sum_smul_index (by simp), mul_sum]
      exact sum_congr fun s _ => by have := Real.sqrt_pos.2 p; simp only [Finsupp.smul_apply, smul_eq_mul]; field_simp; rw [Real.sq_sqrt p.le]
    gate_q t h k := maps h (S.graph_gate_sends_self · h fun a i b j => by simp [k a i b j]) (fun _ => le_rfl) t
    move_q {I g γ} ξ t h k := by
      obtain rfl : bits g = γ := Equiv.ext fun x => (g.comp_symm_eq _ _).2 (k x).symm
      rw [move]
      exact maps (isGate_bits h) (S.move_Y _ · h) (fun t => by simp [← S.perm_Y]) t }, S.exists_hasKurtosisBound.imp fun _ h _ => h _⟩

def Raw.ofAction {K : Type} [Field K] [NumberField K] {Γ : Rules} (ρ : Action Γ L) (O : Operators K Γ) (S : Steps L)
    (e : S.Y = fun ξ t => ρ.fixed (O.e ξ t)) : Raw L where
  toSteps := S
  gate γ := ρ.op (O.gate γ)
  gate_one := by simp [O.gate_one]
  gate_mul h h' := by simp [O.gate_mul h h']
  graph γ := ρ.graph (O.gate γ)
  isGraph _ := ρ.isGraph _
  const_graph h := ⟨ρ.on_graph (O.const_gate h).1, ρ.neutral (O.const_gate h)⟩
  perm_graph := ρ.perm_graph O
  perm_Y := by rw [e]; exact ρ.perm_fixed O
  graph_gate_sends_self t h k := by rw [e]; exact (ρ.isGraph _).sends.2 (ρ.maps_fixed (O.gateAbsorption t h k))
  move_Y {I _} _ t h := by rw [e]; exact (ρ.isGraph _).sends.2 (ρ.maps_fixed (O.move_e t ⟨I, h⟩ (by simp)))

theorem exists_chargedBits_fourthMomentBound [h : FirstChargedBitModelsExist] (K : Type) [Field K] [NumberField K] :
    ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L), (Neutral : Class L).HasSwaps ∧ ∃ (B : BitPermutationGraphs L) (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ) := by
  obtain ⟨_, _, _, _, ⟨W⟩⟩ := h.out K
  obtain ⟨Γ, O, A, good, err, lt⟩ := exists_operators W
  obtain ⟨L, _, ρ, c, sum, le⟩ := exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, e⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  exact ⟨L, ‹_›, ρ.large O, ρ.hasSwaps O _ fun _ => id, (Raw.ofAction ρ O S e).exists_bits⟩

theorem sends_bits (B : BitPermutationGraphs L) {I : Finset Site} {g : Perm Site} (ξ t) (h : ∀ s ∉ I, g s = s) :
    ∀ x ∈ B.q ξ t, (fun i => B.gate (bits g) (x i)) ∈ B.q (ξ.equivMapDomain g) t := B.move_q ξ t h fun x => by ext; simp

theorem hasCharges (B : BitPermutationGraphs L) (kurt : ∀ ξ, HasKurtosisBound C (B.q ξ)) : Theta.Marks.HasCharges L C := fun β _ site inj => by
  classical
  obtain ⟨w, w₁, w₀⟩ := exists_wide inj
  obtain ⟨f, f₁, f₀⟩ : ∃ f : (β → ℝ) → Site →₀ ℝ, (∀ ξ b, f ξ (site b) = ξ b) ∧ ∀ ξ, ∀ s ∉ Set.range site, f ξ s = 0 :=
    ⟨fun ξ => mapDomain site (equivFunOnFinite.symm ξ), fun _ => mapDomain_apply_of_injective inj _, fun _ => mapDomain_of_notMem_range _⟩
  have wide {I γ} (h : IsGate I γ) : IsGate ↑(site '' I).toFinset (w γ) := by
    rw [Set.coe_toFinset]
    refine ⟨fun x s m => ?_, fun x y e => Set.forall_mem_image.2 fun b m => by rw [w₁, w₁]; exact h.reads _ _ (fun a m => e _ ⟨a, m, rfl⟩) b m⟩
    obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [(w₁ ..).trans (h.writes _ _ fun i => m ⟨b, i, rfl⟩), w₀ _ _ _ n]
  have all γ := wide (I := .univ) (γ := γ) ⟨by simp, fun x y e b _ => by rw [show x = y from funext (e · trivial)]⟩
  let u : Perm (β → Bool) →* Auto L := MonoidHom.toHomUnits ⟨⟨fun γ => ⟨B.gate (w γ), _, B.mem_graph _, (B.const_graph (all γ)).2⟩,
    Subtype.ext (by simp [B.gate_one])⟩, fun γ δ => Subtype.ext (by simp [B.gate_mul (all γ) (all δ)])⟩
  have dot ξ η : (B.q (f ξ)).pair (B.q (f η)) = ∑ b, ξ b * η b := by
    rw [B.pair_q, sum_of_support_subset _ (s := Finset.univ.image site) (fun s m => by simpa using not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m)) _ (by simp),
      Finset.sum_image inj.injOn]
    simp only [f₁]
  exact ⟨{
    gate γ := (u γ).emb
    gate_one X := by rw [u.map_one, Auto.emb_one]
    gate_mul γ δ X := by rw [map_mul, Auto.emb_mul]
    isBundle_gate γ _ := (u γ).isBundle_emb
    height_gate γ _ h := by simpa using (u γ).deg_emb 0 h
    gate_fix h o := Auto.emb_eq _ (B.gatePreservesOfSupportedCompl (wide h) (by rwa [Set.coe_toFinset])) le_rfl
    on_gate h l := Auto.class_emb _ ⟨_, B.mem_graph _, On.mono (B.const_graph (wide h)).1 (by rwa [Set.coe_toFinset])⟩
    q ξ := B.q (f ξ)
    on_q ξ t := On.mono (B.const_q _ t).1 fun s m => by
      obtain ⟨b, rfl⟩ := not_imp_comm.1 (f₀ ξ s) (mem_support_iff.1 m); exact ⟨b, fun z => by simp [f₁, z] at m, rfl⟩
    isBundle_family _ t := (B.const_q _ t).2.1
    ht_q _ t := (B.const_q _ t).2.2
    mean_q _ := B.mean_q _
    pair_q := dot
    integrable_q _ := (kurt _).1
    fourth_q ξ := (kurt _).2.trans_eq (by rw [← Flag.pair_self, dot]; simp only [sq])
    gate_q t h k := Auto.emb_eq _ (B.gate_q t (wide h) (by simpa only [Set.mem_toFinset, Set.forall_mem_image, f₁])) le_rfl
    move_q {γ} σ ξ t h := by
      obtain ⟨τ, a, b⟩ : ∃ τ : Perm Site, (∀ b, τ (site b) = site (σ b)) ∧ ∀ s ∉ Set.range site, τ s = s :=
        ⟨σ.viaEmbedding ⟨site, inj⟩, σ.viaEmbedding_apply ⟨site, inj⟩, σ.viaEmbedding_apply_of_notMem ⟨site, inj⟩⟩
      have e : bits τ.symm = w γ := by
        ext x s; show x (τ s) = _; obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, w₁, h], by simp [b s n, w₀ _ _ s n]]
      have e' : f (ξ ∘ σ) = (f ξ).equivMapDomain τ.symm := by
        ext s; obtain ⟨b, rfl⟩ | n := em (s ∈ Set.range site); exacts [by simp [a, f₁], by simp [b s n, f₀ _ s n]]
      have := sends_bits B (I := (Set.range site).toFinset) (g := τ.symm) (f ξ) t fun s m => τ.symm_apply_eq.2 (b s (by simpa using m)).symm
      rw [e] at this; rw [e']
      exact Auto.emb_eq _ this (by simp [← B.perm_q]) }⟩

end GaussianFoundations.Motives.Fields.NumberFieldEmbedding
