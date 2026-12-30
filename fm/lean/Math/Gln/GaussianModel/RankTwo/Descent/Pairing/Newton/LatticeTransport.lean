import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.NearFormulaCuts
import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddedSubsystems
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.IsomorphismInvariance

namespace RankTwoForms.Descent.Newton
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points Sys
open GaussianFoundations.Laurent (Op)
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K]

theorem exists_inside {k : SubField Ω} {X : Sys Ω} {N A δ} {R : Set Site} (h : Embeds k δ X (sys N A)) (r : k.Rich) (x : X.Over k ⊤) (c : R.Countable)
    (n : On Rᶜ N) (a : On Rᶜ A) (pos : 0 < exc N A) (thin : 2 * exc N A ≤ X.rank) (small : δ ≤ 1 / 4) :
    ∃ (C 𝒜 : _) (P : Sys Ω), k C ∧ On Rᶜ C ∧ On Rᶜ 𝒜 ∧ C ≤ N ∧ (∀ F, P.Over k F) ∧ Turns k (X * P) (sys C 𝒜) ∧ Covers k (4 * δ) X (sys C A) ∧
      dist (C ⊓ 𝒜) (C ⊓ A) ≤ δ * exc N A ∧ |exc C A - exc N A| ≤ δ * exc N A := by
  obtain ⟨M, B, rfl, ⟨emb⟩⟩ := h.exists_left c n a
  obtain ⟨m, -, p⟩ := over_sys.1 x
  obtain ⟨⟨Q, _, Θ, packing, ⟨q, -, t⟩, ⟨q0, -⟩, ⟨i, i', -⟩, ⟨oM, oB, oQ, -, -, -, oΘ⟩, le, near, gen⟩, rfl⟩ :=
    emb.exists_top r c (by linarith) p (by simpa using thin)
  obtain ⟨_, ⟨θ, rfl⟩, rfl⟩ := Op.exists_unit packing
  let φ := Op.turnEmb θ⁻¹.isUnit
  have back (Y : Ω.Sub Unit) : φ (turn θ.1.graph Y) = Y := by ext; simp [φ, Op.mem_turn_graph, ← Op.mul_apply]
  have symm : θ⁻¹.1.graph = θ.1.graph.relSymm := by
    ext v
    rw [mem_iff_rel, mem_iff_rel, rel_relSymm, Op.rel_graph, Op.rel_graph]
    constructor <;> intro e <;> rw [← e, ← Op.mul_apply] <;> simp
  have mem (P : Class Ω) {Y : Ω.Sub Unit} (t : P θ.1.graph) (y : P Y) : P (φ Y) :=
    Class.pack _ (Class.packAlong _ (symm ▸ Class.relSymm _ t)) (Class.left _ y)
  rw [← φ.le_iff, back, inf_top_eq] at le
  rw [← φ.dist_eq, φ.map_inf _ B, φ.map_inf (M ⊓ Q), back] at near
  rw [← φ.excess_hom_eq, φ.map_sup, back, back, inf_top_eq, sup_comm, exc_sup_eq_sub_of_le le] at gen
  simp only [rk_top, Nat.card_unique, Nat.cast_one, mul_one] at near gen
  have spec (F) : (sys Q ⊥).Over k F := over_const q (by rintro rfl; simp at q0)
  have turns : Turns k (sys M B * sys Q ⊥) (sys (φ (M ⊓ Q)) (φ B)) := by
    obtain ⟨⟨T, _, _⟩, T', _, _⟩ := And.intro i i'
    exact ⟨_, _, _, symm ▸ Class.relSymm _ t, Op.isPacking_graph.2 θ⁻¹.isUnit,
      by rw [sys_mul (S := T ∪ T') (by sites) (by sites) (by sites) (by sites), sup_bot_eq], rfl⟩
  have const : k (φ (M ⊓ Q)) := mem _ t (Class.inf _ m q)
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (dist_nonneg.trans near) pos
  have lo : exc N A ≤ 2 * exc (φ (M ⊓ Q)) (φ B) := by
    have := (le_of_abs_le (abs_rk_sub_le ..)).trans near
    linear_combination 2 * (this + gen - excess_eq_rank_sub_rank_inf₂ (φ (M ⊓ Q)) (φ B) + excess_eq_rank_sub_rank_inf₂ (φ (M ⊓ Q)) A) + 4 * exc N A * small
  have near' : dist (φ (M ⊓ Q) ⊓ A) (φ (M ⊓ Q) ⊓ φ B) ≤ 2 * δ * exc (φ (M ⊓ Q)) (φ B) := by rw [dist_comm]; linear_combination near + δ * lo
  refine ⟨_, _, _, const, mem _ oΘ (Class.inf _ oM oQ), mem _ oΘ oB, le, spec, turns, fun Z z Λ l => ?_, near, ?_⟩
  · grw [(incl_sys (k := k) le_rfl near' (by simpa using dist_nonneg.trans near')).covers (F := ⊤) (F' := ⊤) r
      (over_sys.2 ⟨const, trivial, by nlinarith⟩) (over_sys.2 ⟨const, trivial, by linarith⟩) Z z Λ l,
      (turns.mul_right Z).hull_le l, mul_right_comm, hull_mul_const r (source_mem_mul x.source z.source) (spec _) l]
    linarith
  · rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (excess_mono₃ le le_rfl))]

theorem iso_turn {P : Type} {Θ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (N : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A]
    [HasLim fun z => Θ.relImage (A z)] : (sampledSystem₂ N A).Iso (sampledSystem₂ (Θ.relImage N) fun z => Θ.relImage (A z)) := by
  have r := Image.isPacking_iff_iso.1 p
  have e (X) : (N.comap .fst ⊓ Θ).relImage X = Θ.relImage N ⊓ Θ.relImage X := by
    rw [← r.relImage_inf bot_le, relImage, relImage, Lin.Sub.comap_inf, inf_left_comm, inf_assoc]
  have r' : GraphIso (N.comap .fst ⊓ Θ) ⊥ N ⊥ (Θ.relImage N) :=
    ⟨le_antisymm (map_le_iff.2 inf_le_left) fun x m => let ⟨y, p, q⟩ := mem_map.1 (r.source.ge (le_top (a := N) m)); mem_map.2 ⟨y, ⟨mem_comap.2 (q ▸ m), p⟩, q⟩,
      le_bot_iff.1 (r.kernel ▸ by gcongr; simp), rfl, le_bot_iff.1 (r.slack ▸ by gcongr; simp)⟩
  exact Samp.iso_iff.2 ⟨_, _, r', by simp only [e, sampled_inf_kernel]⟩

variable [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f} {X Z : Sys (Fun K)} {a u u' v v' ε : ℝ}
  {U : Set Lattices.Lat} {p : ℝ × ℝ}

theorem lattice_turns {L} (h : Q.IsLattice Q.w X L) (t : Turns (Fun.const K).range X Z) : Q.IsLattice Q.w Z L := by
  obtain ⟨_, ⟨N, A, B, _, v, rfl, rfl⟩, i⟩ := h
  obtain ⟨_, ⟨Θ, -, rfl⟩, p, rfl⟩ := turns_sys_iff.1 t
  have : HasLim fun z => Θ.relImage (B z) := by unfold relImage; infer_instance
  refine ⟨_, ?_, (iso_turn (SubField.isPacking_of_emb _ p) N B).symm.trans i⟩
  simpa [Image.turn_eq_relImage p] using Sample.evaluates_sys (v.image (Q.values_const _ Θ)) (Θ.relImage N)

theorem Splits.turns (h : Splits Q U a p u u' v v' ε X) (t : Turns (Fun.const K).range X Z) : Splits Q U a p u u' v v' ε Z := by
  obtain ⟨L, G, l, h⟩ := h
  exact ⟨L, G, lattice_turns l t, by rwa [← (lattice_turns l t).mean_rank Q.generic, l.mean_rank Q.generic]⟩

end RankTwoForms.Descent.Newton
