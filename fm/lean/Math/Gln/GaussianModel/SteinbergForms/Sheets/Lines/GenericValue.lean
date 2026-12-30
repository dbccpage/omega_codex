import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GenericProblemType
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ε δ : ℝ} {α : Type} [Fintype α] {𝒦 : Ultrafilter ℕ}
  {P P' : Power K 𝒦} (F : Fibre P) {F' : Fibre P'} {Z : ℕ → K.Sub Unit} {s t : Problem (Form K)}

theorem exists_copy (g : Equiv.Perm Site) (a : Form K) : ∃ b : Form K, ∀ k z, evalAt k z b = g • evalAt k z a := by
  suffices h : ∀ k, holo K k ≤ (holo K k).comap ((MulSemiringAction.toRingHom _ (Bop K) g).compLeft Cl) from ⟨fun k => ⟨_, h k (a k).2⟩, fun _ _ => rfl⟩
  refine fun k => Subring.closure_le.2 ?_
  rintro _ (⟨c, l, rfl⟩ | ⟨α, _, R, m, s, rfl⟩)
  · exact const_mem_holo ((norm_perm g c).trans_le l)
  · have := s.mem_holo (K := K) (R.move g)
    simp only [← perm_ordOp] at this; exact this

theorem value_copy {g : Equiv.Perm Site} {a b : Form K} (h : ∀ k z, evalAt k z b = g • evalAt k z a) : F.value b = g • F.value a :=
  Bop.ext ((to_limOp _ _).unique ((to_limOp _ _).perm g) (.of_forall fun _ => congrArg val (h ..)))

namespace Problem.Follows

theorem mono (h : s.Follows ε Z) (l : ε ≤ δ) : s.Follows δ Z := ⟨h.pos.trans_le l, h.cond, h.read, h.bounds.imp fun _ h j =>
  ⟨(h j).1.mono fun k h ζ p => (h ζ p).imp (le_trans (by gcongr)) l.trans', fun F => ((h j).2 F).imp (le_trans' (by gcongr)) l.trans'⟩⟩

theorem dist_le (h : s.Follows ε Z) (k : t.Follows ε Z) : dist (s.value F.value) (t.value F.value) ≤ 48 * ε := by
  have e {L : Lin} [Ranked L] (X : Bool → L.Sub Unit) : rk (.pi X ⊓ Lin.Sub.map (.pull Prod.snd) ⊤) = rk (X true ⊓ X false) := by
    rw [inf_comm, ← map_inf_comap, rk_map_eq fun _ _ h => funext fun u => by simpa using congrFun h (true, u)]
    congr 1; ext; simp [and_comm]
  have this {s t : Problem (Form K)} (h : s.Follows ε Z) (k : t.Follows ε Z) :=
    eventually_rk F (s := (bif · then s else t)) (Z := fun _ => Z) (ε := ε) (δ := 3 * ε) (Bool.forall_bool.2 ⟨k, h⟩) (by simp; linarith [h.pos]) (.map (.pull Prod.snd) ⊤)
  obtain ⟨j, a, b, c⟩ := ((this h k).and ((this h h).and (this k k))).exists
  simp only [Hom.map_map, Lax.map_top, e, Bool.cond_true, Bool.cond_false, inf_idem, abs_le] at a b c
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]; linarith [a.1, b.2, c.2]

theorem copy (h : s.Follows ε Z) (g) : ∃ t : Problem (Form K), t.Follows ε (fun j => perm g (Z j)) ∧ t.value F.value = perm g (s.value F.value) := by
  choose f e using exists_copy (K := K) g
  let t : Problem _ := ⟨f ∘ s.cond, f ∘ s.read⟩
  have k {Ω : Lin} [Tensor Ω] [ValuedField Ω] {χ : Form K → Bop Ω} (h : ∀ a, χ (f a) = g • χ a) : t.count χ = s.count χ ∧ t.value χ = perm g (s.value χ) := by
    have : kernel (fun k => g • χ (s.cond k)) = perm g (kernel (χ <| s.cond ·)) := by simp [kernel]
    simp [count, value, t, h, this]
  have steady {a : Form K} (h : Steady fun k => (a k).1) : Steady fun k => (f a k).1 := fun ε p => (h ε p).mono fun _ h j k l ζ z r m =>
    let ⟨x, n⟩ := h j k l ζ z r m
    show Close _ _ (evalAt k z (f a)) (evalAt k ζ (f a)) from ⟨g • x, by rwa [e, e, ← smul_sub, ← smul_sub, norm_perm, norm_perm, rank_perm]⟩
  refine ⟨t, ⟨h.pos, (steady <| h.cond ·), (steady <| h.read ·), h.bounds.imp fun r h j => ⟨?_, fun {_ P} F => ?_⟩⟩, (k fun a => value_copy F (e a)).2⟩
  · exact (h j).1.mono fun i h ζ p => by simpa only [k (e · i ζ), Emb.excess_hom_eq] using h ζ p
  · simpa only [k (χ := F.value.comp (freeze j)) fun a => value_copy F fun _ _ => e a .., P.diag.map_perm, Emb.excess_hom_eq] using (h j).2 F

end Problem.Follows

def Realisable (Z : ℕ → K.Sub Unit) : Prop := ∀ ε > 0, ∃ s : Problem (Form K), s.Follows ε Z

def generic (Z : ℕ → K.Sub Unit) : P.V.K.Sub Unit := Classical.epsilon fun W => ∀ ε (s : Problem (Form K)), s.Follows ε Z → dist (s.value F.value) W ≤ 48 * ε

namespace Realisable
variable (h : Realisable Z)
include h

theorem dist_le (k : s.Follows ε Z) : dist (s.value F.value) (generic F Z) ≤ 48 * ε := by
  choose t f using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨W, lim, -⟩ := exists_tendsto_of_dist_le_add (X := fun n => (t n).value F.value) (mul_zero (48 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 48)
    fun m n => (((f m).mono (le_add_of_nonneg_right (f n).pos.le)).dist_le F ((f n).mono (le_add_of_nonneg_left (f m).pos.le))).trans_eq (mul_add ..)
  exact Classical.epsilon_spec (p := fun W => ∀ ε (s : Problem (Form K)), s.Follows ε Z → dist (s.value F.value) W ≤ 48 * ε) ⟨W, fun ε s k =>
    le_of_tendsto (tendsto_const_nhds.dist lim) ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const k.pos).mono fun n l => k.dist_le F ((f n).mono l))⟩ ε s k

theorem exists_seq : ∃ s : ℕ → Problem (Form K), (∀ n : ℕ, (s n).Follows (1 / (n + 1)) Z) := by
  choose t f using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  exact ⟨t, f⟩

omit h in
theorem of_seq {s : ℕ → Problem (Form K)} (f : ∀ n : ℕ, (s n).Follows (1 / (n + 1)) Z) : Realisable Z :=
  fun _ p => (exists_nat_one_div_lt p).elim fun n l => ⟨_, (f n).mono l.le⟩

omit h in
theorem _root_.SteinbergForms.Sheets.Lines.tendsto_generic {s : ℕ → Problem (Form K)} (f : ∀ n : ℕ, (s n).Follows (1 / (n + 1)) Z) :
    Tendsto (fun n => (s n).value F.value) atTop (𝓝 (generic F Z)) := tendsto_iff_dist_tendsto_zero.2 <|
  squeeze_zero (fun _ => dist_nonneg) (fun n => (of_seq f).dist_le F (f n)) (mul_zero (48 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 48)

theorem copy (g) : Realisable (fun j => perm g (Z j)) ∧ generic F (fun j => perm g (Z j)) = perm g (generic F Z) := by
  obtain ⟨s, f⟩ := h.exists_seq
  choose t k e using fun n => (f n).copy F g
  exact ⟨of_seq k, tendsto_nhds_unique ((tendsto_generic F k).congr e) (((perm g).continuous.tendsto _).comp (tendsto_generic F f))⟩

variable {F} in
theorem transport {τ} (t : F.IsTransport F' τ) : F.field (generic F Z) ∧ τ (generic F Z) = generic F' Z := by
  have m (a) : F.field.HasMap (val (F.value a)) := SubField.sup_right (SubField.mem_iSup a (SubField.single_self _))
  have e (a) : τ.onMap (val (F.value a)) = val (F'.value a) := Lin.Map.graph_injective ((τ.graph_onMap (m a)).trans (t.value a))
  have this (s : Problem (Form K)) : F.field (s.value F.value) ∧ τ (s.value F.value) = s.value F'.value := by
    have a (k) := (m (s.cond k)).preimage F.field.bot
    have b := Class.HasMap.cotuple fun k => m (s.read k)
    refine ⟨b.image (F.field.right (F.field.inter a)), ?_⟩
    rw [Problem.value, kernel, τ.map_image b (F.field.right (F.field.inter a)), τ.map_right (F.field.inter a), τ.map_inter a, τ.onMap_cotuple fun _ => m _]
    simp only [τ.map_preimage (m _) F.field.bot, e, τ.map_bot]; rfl
  obtain ⟨s, f⟩ := h.exists_seq
  have mem := (F.field.closed _).mem_of_tendsto (tendsto_generic F f) (.of_forall fun _ => (this _).1)
  refine ⟨mem, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (tendsto_generic F' f)⟩
  simpa only [← (this _).2, τ.dist_eq (this _).1 mem] using tendsto_iff_dist_tendsto_zero.1 (tendsto_generic F f)

end Realisable

theorem tendsto_rk_generic {Z : α → ℕ → K.Sub Unit} (h : ∀ a, Realisable (Z a)) (g : α → Equiv.Perm Site) (Y : K.Sub (α × Unit)) :
    Tendsto (fun j => rk (.pi (fun a => perm (g a) (Z a j)) ⊓ Y)) atTop (𝓝 (rk (.pi (fun a => perm (g a) (generic F (Z a))) ⊓ P.diag Y))) := by
  choose h' e using fun a => (h a).copy F (g a)
  choose s f using fun a => (h' a).exists_seq
  have t := (continuous_rk.tendsto _).comp ((tendsto_piSub fun a => e a ▸ tendsto_generic F (f a)).inf_nhds (tendsto_const_nhds (x := P.diag Y)))
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨n, a, b⟩ := ((Metric.tendsto_nhds.1 t _ (half_pos p)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Fintype.card α : ℝ)).eventually_lt_const (u := ε / 8) (by simpa))).exists
  filter_upwards [Problem.eventually_rk F (f · n) b Y] with j l
  exact (dist_triangle_left ..).trans_lt ((add_lt_add_of_le_of_lt l a).trans_le (by linarith))

end SteinbergForms.Sheets.Lines
