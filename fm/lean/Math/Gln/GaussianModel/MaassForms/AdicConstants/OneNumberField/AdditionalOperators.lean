import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.ChargedBits
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Conditioning

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv Filter Finsupp
open GaussianFoundations.Motives.Split (End Size DivHom size_iff exists_ofEnd)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [Ranked L] [Complete L] [Degrees L]

structure Extra (W : FirstWorld K L) where
  gen : Finset Site → AddMonoid.End L.M → Prop
  mono {I J a} : I ⊆ J → gen I a → gen J a
  comm {I J a b} : Disjoint I J → gen I a → gen J b → Commute a b
  old {I J a b} : Disjoint I J → gen I a → W.Gen J b → Commute a b
  mor {I a} : gen I a → ∃ D, IsMorphism a D
  conj {I a} (σ : finitary) : gen I a → ∃ b, gen (I.image σ.1) b ∧ SemiconjBy (W.θ σ).1 a b

namespace Extra
variable {W : FirstWorld K L} (X : Extra W)

def germ : Germ L where
  gen I := {a | W.Gen I a ∨ X.gen I a}
  mono _ _ l _ := Or.imp (W.germ.mono l ·) (X.mono l)
  comm d := by rintro (a | a) (b | b); exacts [W.gen_comm d a b, (X.old d.symm b a).symm, X.old d a b, X.comm d a b]
  mor h := h.elim W.germ.mor X.mor
  θ := W.germ.θ
  θ_mem h := Subring.closure_mono (fun _ => Or.inl) (W.germ.θ_mem h)
  conj σ h := h.elim (fun h => (W.germ.conj σ h).imp fun _ => .imp_left .inl) fun h => (X.conj σ h).imp fun _ => .imp_left .inr

theorem exists_operators : ∃ (t w : _) (_ : Operators K (X.germ.rules t w)) (A : Approx (X.germ.rules t w)), A.Good ∧ Err A.L 0 ∧ ∑' k, A.fine k < 1 := by
  obtain ⟨a, b, t, p, ne⟩ := exists_apart_charges W
  obtain ⟨m, sum⟩ := (integrable_iff (W.linear.1.add_neg (single a 1))).1 (W.integrable_q a)
  obtain ⟨c, q, lt⟩ := exists_pos_mul_lt ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 ne)) m
  lift c to NNReal using q.le
  have gen (ξ : Site →₀ ℝ) t : W.proj ξ t ∈ X.germ.gen ξ.support := .inl (FirstWorld.Gen.proj t (by simp))
  let e ξ t : X.germ.ring := ⟨_, X.germ.gen_mem (gen ξ t)⟩
  obtain ⟨g, hg⟩ : ∃ g : _ → X.germ.ring, ∀ {I : Finset Site} {γ}, IsGate ↑I γ → (g γ).1 = W.gate γ := by
    classical
    exact ⟨fun γ => if h : W.gate γ ∈ X.germ.ring then ⟨_, h⟩ else 0, fun h => by simp [X.germ.gen_mem (Or.inl (FirstWorld.Gen.gate h))]⟩
  obtain ⟨A, err, mor, ker⟩ := X.germ.exists_approx
    (fun | 0 => 1 - e (single a 1 + -single b 1) t | k + 1 => 1 - e (single a 1) (-√√k) * e (-single a 1) (-√√k)) fun | 0 => 1 | _ + 1 => c
  have fix {ξ t x} (m : x ∈ W.q ξ t) : W.proj ξ t (x ()) = x () := (W.proj_eq ξ t).2 ⟨m, by simp⟩
  have l₀ : A.fine 0 ≤ 1 - rk (W.q (single a 1 + -single b 1) t) :=
    (one_mul _).trans_le (sub_le_sub_left (ker (1 - e _ t) _ fun x m => sub_eq_zero.2 (fix m).symm) 1)
  have l (k : ℕ) : A.fine (k + 1) ≤ c * (rk (⊤ : L.Sub Unit) - rk (W.q (single a 1) (-√√k) ⊓ W.q (-single a 1) (-√√k))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub (by simp) (ker _ _ fun x m => sub_eq_zero.2 ((congrArg _ (fix m.2)).trans (fix m.1)).symm)) c.2
  have s := (sum.mul_left (c : ℝ)).summable.of_nonneg_of_le (fun _ => A.fine_nonneg _) l
  refine ⟨_, _, ?_, A, ⟨mor, (summable_nat_add_iff 1).1 s⟩, err, by rw [tsum_eq_zero_add' s]; linarith [hasSum_le l s.hasSum (sum.mul_left _)]⟩
  have one : IsGate ↑(∅ : Finset Site) (1 : Perm (Site → Bool)) := ⟨by simp, by simp⟩
  exact {
    div := W.div, div_nonneg := W.div_nonneg, degree_div := W.divisorDegree_div, div_inf := W.div_inf, site := a, gate := g, e
    mat := (W.mat a).codRestrict X.germ.ring fun x => X.germ.gen_mem (Or.inl (FirstWorld.Gen.mat x (Finset.mem_singleton_self a)))
    on_mat x := Subring.subset_closure (Or.inl (FirstWorld.Gen.mat x (Finset.mem_singleton_self a)))
    mat_congr h := Subtype.ext (W.mat_congr a h)
    mor_mat := W.mat_morphism a
    const_swap s t := ⟨X.germ.θ_mem (swap_fix s t), mor_zero.2 (X.germ.θ _).1.2⟩
    swap_swap s t := Subtype.ext (congrArg (·.1.1) (map_mul_eq_one X.germ.θ (a := ⟨swap s t, _, swap_fix s t⟩) (b := ⟨swap s t, _, swap_fix s t⟩)
      (Subtype.ext (swap_mul_self s t))))
    gate_one := Subtype.ext ((hg one).trans W.gate_one)
    gate_mul h h' := Subtype.ext ((hg (isGate_mul h h')).trans ((W.gate_mul h h').trans congr($(hg h) * $(hg h')).symm))
    const_gate h := ⟨Subring.subset_closure (.inl (hg h ▸ FirstWorld.Gen.gate h)), show Mor _ _ from hg h ▸ W.isMorphismGate h⟩
    const_e ξ t := ⟨Subring.subset_closure (gen ξ t), mor_zero.2 (W.proj_ends ξ t)⟩
    comm ξ η s t := Subtype.ext (W.mul_proj t (W.proj_ends ξ s).choose_spec.1 (W.proj_q _ _ · _) (W.proj_q _ _ · _))
    anti ξ s t l := Subtype.ext (W.proj_mul _ _ fun u => (W.q ξ).antitone l (W.proj_mem ξ t u))
    inf ξ η s t := Subtype.ext (W.proj_mul _ _ fun u => W.linear.1 ξ η ▸ Flag.inf_le_add (W.q ξ) (W.q η) le_rfl
      ⟨W.proj_mem ξ s _, W.proj_q ξ η t s _ (W.proj_mem η t u)⟩)
    zero {t} p := Subtype.ext (AddMonoidHom.ext fun u => show W.proj 0 t u = 0 by
      simpa [W.linear.1.zero, Flag.zero_apply, p.not_ge, funext_iff] using W.proj_mem 0 t u)
    sup ξ t := Subtype.ext (W.proj_mul _ _ fun u => (W.q (-ξ)).above_le _ ((W.proj_eq ξ t (u := u)).1 rfl).2)
    smul ξ t c p := have k : W.q (c • ξ) t = W.q ξ (t / c) := by rw [W.linear.2 c p.le, Flag.smul_apply _ p]
      ⟨Subtype.ext (W.proj_mul _ _ fun u => k.ge (W.proj_mem _ _ u)), Subtype.ext (W.proj_mul _ _ fun u => k.le (W.proj_mem _ _ u))⟩
    gateAbsorption t h k := Subtype.ext (W.proj_mul _ _ fun u => by rw [Subring.coe_mul, hg h]; exact W.gate_q t h k _ (W.proj_mem _ t u))
    move_e {σ ξ η} t h k := Subtype.ext (W.proj_mul _ _ fun u => by
      rw [Subring.coe_mul, hg (isGate_bits h.choose_spec)]
      exact W.move_q t (inv_mem h).choose_spec (fun _ => rfl) (by simp [← k]) _ (W.proj_mem ξ t u))
    swap_e a b ξ t := Subtype.ext (W.proj_mul _ _ fun u => W.index_q _ t (swap_fix a b) _
      (W.move_q (γ := bits (swap a b)) t (swap_fix a b) (fun _ => rfl) (fun _ => rfl) _ (W.proj_mem ξ t u)))
    swapConjGate {I γ} a b h := Subtype.ext <| by
      have k := isGate_conj_bits h (swap a b); rw [← Finset.coe_image, map_inv] at k
      have s : IsGate ↑({a, b} : Finset Site) (bits (swap a b)) := isGate_bits (swap_fix a b)
      show SemiconjBy (W.index (swap a b) * W.gate (bits (swap a b))) (g γ).1 (g _).1
      rw [hg h, hg k]
      exact .mul_left (W.commute_gate_index k ⟨_, swap_fix a b⟩).symm (by rw [SemiconjBy, ← W.gate_map_mul s h, ← W.gate_map_mul k s]; simp)
    first := ⟨rfl, a, b, t, p, rfl⟩
    later := ⟨c, q, fun _ => ⟨rfl, rfl⟩⟩ }

theorem exists_model_with_further_operators : ∃ (L' : Lin) (_ : World L') (d : DivHom L L') (ρ : X.germ.ring →+* End L'),
    ((Neutral : Class L').HasSwaps ∧ ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L') (C : ℝ), ∀ ξ, HasKurtosisBound C (B.q ξ)) ∧
      (∀ I a, a.1 ∈ X.germ.gen I → On I (ρ a).graph) ∧ (∀ a D, IsMorphism a.1 D → Size (ρ a) (d.div D)) ∧
        ∀ s t a b, SemiconjBy (W.θ ⟨swap s t, _, swap_fix s t⟩).1 a.1 b.1 → perm (swap s t) (ρ a).graph = (ρ b).graph := by
  obtain ⟨_, _, O, A, good, err, lt⟩ := X.exists_operators
  obtain ⟨L', w, ρ, c, sum, le⟩ := TestsBoundedBy.exists_tensorDegreeStructure_hasSum_le A good err O.hasUnits
  obtain ⟨S, k⟩ := ρ.exists_steps O sum (le.trans_lt lt)
  obtain ⟨f, e⟩ := exists_ofEnd ρ.op ρ.isGraph
  refine ⟨L', w, ⟨ρ.div, ρ.div_inf, ρ.divisorDegree_div⟩, f, ⟨ρ.hasSwaps O _ fun _ => id, (Motives.Fields.NumberFieldEmbedding.Raw.ofAction ρ O S k).exists_bits⟩,
    fun I a m => e a ▸ ρ.on_graph (Subring.subset_closure m), fun a D m => size_iff.2 (e a ▸ ⟨ρ.bdl_graph a, (ρ.deg_graph m).ge⟩), fun s t a b h => ?_⟩
  let u := ρ.auto (O.const_swap s t) (O.const_swap s t) (O.swap_swap s t) (O.swap_swap s t)
  rw [← u.emb_eq ((ρ.isGraph _).sends.1 (ρ.swaps s t _)) (by simp)]
  refine u.emb_eq (fun x m => ?_) (by simp)
  rw [e, ρ.isGraph] at m ⊢; rw [← m]
  exact congr($(show ρ.op (Rules.swap _ s t) * ρ.op a = ρ.op b * ρ.op _ from by
    rw [← ρ.op.map_mul, ← ρ.op.map_mul]; exact congrArg ρ.op (Subtype.ext h)) _).symm

end Extra
end Maass.First
