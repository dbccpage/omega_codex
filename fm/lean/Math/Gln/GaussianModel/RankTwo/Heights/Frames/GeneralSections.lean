import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Set

theorem exists_section {K : Lin} [Tensor K] [ValuedField K] {P : Type} (v : Weight P) (Y : K.Sub Unit) (A : P → K.Sub Unit) [v.IsMeanExchangeable fun z => Y ⊓ A z]
    {U T : Set Site} {r ε : ℝ} (c : U.Countable) (t : T.Countable) (d : Disjoint U T) (y : On U Y) (a : ∀ z, On U (A z)) (lo : ∀ z, exc Y (A z) ≤ r)
    (p : 0 ≤ r) (hi : r ≤ rk Y) (e : 0 < ε) :
    ∃ G ≤ Y, On Tᶜ G ∧ rk G = r ∧ ∀ H ≥ 0, (v fun z => len (lat Y) (lat G ⊔ vanish (lat Y) A (fun _ => H) z)) ≤ H * ε := by
  have := HasLim.of_on c a
  obtain ⟨l, h⟩ := exists_isGeneral (N := red Y) c t d (red.on y) p (by simpa)
  have := h.neBot
  obtain ⟨G, ⟨le, rfl, o⟩, k⟩ := (h.mem.and (h.generates v (fun z => red (Y ⊓ A z)) (fun z => red.on (Class.inf _ y (a z))) e)).exists
  obtain ⟨G, i, o', rfl⟩ : ∃ G' ≤ Y, On Tᶜ G' ∧ red G' = G := by
    obtain ⟨V, s, n, o⟩ := On.exists_countable o
    obtain ⟨G', -, i, rfl⟩ := exists_red_between (bot_le (a := Y)) (by simp) le
    obtain ⟨g, _, f, -, -, _, _⟩ := exists_perm_fresh (c.union n) t G'
    exact ⟨perm g G', On.fixed (On.inl y) f ▸ (perm g).mono i, On.mono ‹_› (by sites), by simpa using On.fixed (On.inr o) f⟩
  refine ⟨G, i, o', by simp, fun H q => le_trans ?_ (mul_le_mul_of_nonneg_left k.le q)⟩
  rw [← v.const_mul]
  refine v.mono (fun z => ?_) (bdd_len _ _)
  have s : lat G ⊔ lat (Y ⊓ A z) ≤ lat Y := sup_le (by gcongr) (by gcongr; simp)
  have h₁ := mul_rk_fib_le (lat G ⊔ lat (Y ⊓ A z)) q
  have h₂ := len_eq_of_le_left s (ball H)
  have h₃ : len (lat Y) (lat G ⊔ vanish (lat Y) A (fun _ => H) z) ≤ len (lat Y) (lat G ⊔ lat (Y ⊓ A z) ⊔ ball H) := by
    rw [← len_inf' _ (_ ⊔ ball H), sup_inf_assoc_of_le _ s]
    refine len_mono_right _ (sup_le (sup_le_sup_left (le_sup_of_le_right (inf_le_left.trans (sub.mono inf_le_right))) _)
      (le_sup_of_le_right (le_sup_of_le_left ?_)))
    rw [twist_lat]; exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
  have h₄ : exc (red Y) (red (Y ⊓ A z)) = exc Y (A z) := by rw [excess_eq_rank_sub_rank_inf₂, inf_of_le_right (red.mono inf_le_left), excess_eq_rank_sub_rank_inf₂]; simp
  rw [fib_sup inf_le_right, fib_lat, fib_lat] at h₁
  rw [len_lat_ball _ q] at h₂
  rw [h₄, min_eq_right (lo z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) q)
  rw [excess_eq_rank_sub_rank_inf₂, exc, red.rk_eq]; linarith

namespace Huge
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {u : MainLog} {ε : ℝ}
  {X : Sys (Fun E)} {v : Weight ℋ.Q.P} {T : Set Site} {N : Space ℋ.K ℋ.Q.P}

theorem Values.old {ι : Type} [Finite ι] {A : (Fun E).Sub ι} {B} (b : ℋ.Values u A B) (a : (surface S j).field A) (h : v ∈ ℋ.means) : v.IsMeanExchangeable B := by
  have := b.hasLim
  refine .of_turn fun g ε e => ?_
  obtain ⟨_, k, -, -, d⟩ := (surface S j).swaps g ∅ countable_empty (by simp) a ε e
  rw [surface_const] at k
  obtain ⟨Θ, -, rfl⟩ := k
  have t : ℋ.Values u (turn (Fun.const E Θ) A) fun z => turn (ℋ.emb u Θ) (B z) := by
    simpa [turn, pack] using ((Values.const (packAlong ι Θ)).inf ((b.left Unit).comap .fst)).map .snd
  exact ⟨_, ((generic_of_mem h u).mean_dist (t.of_mem h) ((b.perm g).of_mem h)).trans_lt ((Emb.dist_eq ..).trans_lt d)⟩

variable (n : ℋ.Holds u X N) (x : X.Over (surface S j).const (surface S j).field) (h : v ∈ ℋ.means)
include n x h

theorem Holds.old {Y} (i : Y ≤ N.source) : v.IsMeanExchangeable fun z => Y ⊓ N.kernel z := by
  have := n.valid.hasLim
  obtain ⟨_, ⟨C, A, B, b, rfl, rfl⟩, k⟩ := n.lattice
  have := b.hasLim; have := b.old (Sys.over_sys.1 x).2.1 h
  obtain ⟨_, Φ, -, e⟩ := Samp.iso_iff.1 k
  have : (sampledSystem₂ N.source N.kernel).HasMeanExchangeableKernel v := by rw [← Space.toSample₂, ← e]; infer_instance
  exact Samp.sampled_old_iff_old_inf.1 (Samp.isSub_sampled_of_le i).old

theorem Holds.exists_section {Y} (i : Y ≤ N.source) (r : N.rank ≤ rk Y) (t : T.Countable) (d : Disjoint T N.sites) (y : On Tᶜ Y) (e : 0 < ε) :
    ∃ G ≤ Y, On Tᶜ G ∧ rk G = N.rank ∧ ∀ H ≥ 0, ∀ m, (∀ z, m z ∈ Icc 0 H) → N.share v m (lat Y) ≤ N.share v m (lat G) + H * ε := by
  obtain ⟨U, s, c, y⟩ := On.exists_countable y
  have := n.old x h i; have p := n.valid.rank_pos
  obtain ⟨G, l, o, k, q⟩ := Heights.exists_section v Y N.kernel (c.union n.valid.countable) t (by sites) (On.inl y) (fun z => On.inr (n.valid.kernel_on z))
    (fun z => n.valid.rank_eq z ▸ by gcongr) p.le r (mul_pos e p)
  refine ⟨G, l, o, k, fun H z m w => ?_⟩
  have := Bdd.of_mem w
  have l : lat G ≤ lat Y := by gcongr
  have i : lat Y ≤ N.lat := inf_le_inf_right _ (sub.mono i)
  have := (v.lenShare_mono (B := fun z => N.vanish m z ⊔ lat G) (C := fun z => lat G ⊔ vanish (lat Y) N.kernel (fun _ => H) z) (X := lat Y)
    (fun z => sup_le le_sup_right (le_sup_of_le_left (vanish_mono i (fun _ => le_rfl) fun z => (w z).2))) le_rfl).trans (q H z)
  rw [n.valid.lenShare_quot v l m] at this
  exact le_of_mul_le_mul_left (by linarith) p

end RankTwoForms.Heights.Huge
