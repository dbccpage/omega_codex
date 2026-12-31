import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A : Pt → F.Sub ι} {ε η : ℝ} {v : ℕ} {S : Set Site}
  {q : Pt → Prop}

theorem excess_inf_pow_sup_pow {X Y : F.Sub ι} {Q R} (x : On S X) (y : On S Y) (q : On Sᶜ Q) (r : On Sᶜ R) :
    exc (X ⊓ Lin.Sub.pow ι Q) (Y ⊔ Lin.Sub.pow ι R) = exc X Y * exc Q R := by
  have e (Q : F.Sub Unit) : Q.right ι = (Q.pow ι).left Unit := by ext; simp [Unique.forall_iff]
  have := excess_tensor₂ x y q r
  rw [Lin.Sub.tens, e, e, ← left_inf, ← left_sup, excess_left₂] at this
  simpa

theorem tendsto_div_nat {c : ℝ} (p : 0 < c) : Tendsto (fun k : ℕ => c / k) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat c, (eventually_gt_atTop 0).mono fun k h => show 0 < c / k by positivity⟩

theorem Line.excess_finsetInf_zeros_eq (𝒜 : Line τ F) {α : ℕ → Qbar} (i : α.Injective) {s : Finset ℕ} {j} (n : j ∉ s) (p : 0 ≤ ε) (l : (#s + 1 : ℕ) * ε ≤ v) :
    exc (s.inf fun j => 𝒜.zeros v (α j) ε) (𝒜.zeros v (α j) ε) = ε := by
  have h := 𝒜.corank_inf_zeros (v := v) p ((cons j s n).map ⟨α, i⟩) (by rwa [card_map, card_cons])
  have k := 𝒜.corank_inf_zeros (v := v) p (s.map ⟨α, i⟩) (le_trans (by gcongr; simp) l)
  simp only [inf_map, card_map, card_cons, inf_cons, excess_eq_rank_sub_rank_inf₂, top_inf_eq, Function.comp_def, Function.Embedding.coeFn_mk, Nat.cast_succ] at h k
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith

namespace Functions.Fn

theorem compare {A : Pt → F.Sub Unit} (a : 𝓕.Fn A) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (p : 0 < η) : ∃ (k d : ℕ) (Z : Finset Qbar),
    ∀ (α : ℕ → Qbar) C r r', α.Injective → (∀ j, α j ∉ Z) → On 𝒜.sitesᶜ C → (∀ j < k, ∀ i < d, r ≤ rk (C ⊓ A (Angle.spot d i, α j))) →
      (∀ j < k, ∀ i < d, rk (C ⊓ A (Angle.spot d i, α (k + j))) ≤ r') → r ≤ r' + 2 * η := by
  classical
  obtain ⟨Z', near⟩ := eventually_generic_iff.1 (a.near p)
  obtain ⟨b, a⟩ := a
  obtain ⟨v, pos, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop (b + 1))).exists
  replace pos : (0 : ℝ) < v := by simpa
  obtain ⟨d, dn, h⟩ := ((eventually_ne_atTop 0).and
    (𝓕.bounded a (𝓕.const ⊥) ⟨_, ∅, by simp, by simpa using disjoint_compl_right, o, by simp⟩ v (v + v) 1 one_pos)).exists
  obtain ⟨k, kn, Z, h⟩ := ((eventually_ne_atTop 0).and ((tendsto_div_nat pos).eventually h)).exists
  have e : k * (v / k : ℝ) = v := by field_simp
  have n : (0 : ℝ) ≤ v / k := by positivity
  generalize (v / k : ℝ) = ε at *
  refine ⟨k, d, Z ∪ Z', fun α C r r' inj out c lo hi => ?_⟩
  simp only [mem_union, not_or] at out
  let z j := 𝒜.zeros v (α j) ε
  have oz j : On 𝒜.sites (z j) := 𝒜.on_zeros ..
  specialize h (k + k) α (fun j => ((range (min j k)).inf z ⊔ C.pow _) ⊓ (Ico k j).inf z) (by push_cast; linarith) inj (fun j => (out j).1)
    fun i j l => inf_le_inf (sup_le_sup_right (inf_mono (by gcongr)) _) (inf_mono (by gcongr))
  have step {s j Q R} (m : j ∉ s) (l : #s < k) (q : On 𝒜.sitesᶜ Q) (r : On 𝒜.sitesᶜ R) : exc (s.inf z ⊓ .pow _ Q) (z j ⊔ .pow _ R) = ε * exc Q R := by
    rw [excess_inf_pow_sup_pow (Class.finsetInf _ fun j _ => oz j) (oz j) q r, 𝒜.excess_finsetInf_zeros_eq inj m n (e ▸ by gcongr; exact l)]
  rw [sum_range_add] at h
  replace h := le_trans (add_le_add (card_nsmul_le_sum _ _ (ε * (corank A - η - rk C + r)) fun j m => le_expect (by simpa) fun i m' => ?_)
    (card_nsmul_le_sum _ _ (ε * (rk C - r')) fun j m => le_expect (by simpa) fun i m' => ?_)) h
  · simp only [card_range, nsmul_eq_mul, ← mul_assoc, e, corank, rank_const, rk_bot] at h
    exact le_of_mul_le_mul_left (by linarith) pos
  all_goals rw [mem_range] at m m'; simp only [sup_bot_eq]
  · refine le_trans ?_ ((step (s := range j) (j := j) (by simp) (by simpa) (Class.top _) (Class.sup _ c (o (Angle.spot d i, α j)))).ge.trans (excess_mono₃ ?_ ?_))
    · gcongr; simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, corank, Nat.cast_one]
      linarith [lo j m i m', le_of_abs_le (near _ (out j).2 (Angle.spot d i)), rk_sup_add_inf C (A (Angle.spot d i, α j))]
    · simp [m.le]
    · rw [pow_sup, ← sup_assoc]
      exact sup_le_sup_right (sup_le (inf_le_left.trans (sup_le_sup_right (inf_le (by simpa)) _)) le_sup_left) _
  · refine le_trans ?_ ((step (s := Ico k (k + j)) (j := k + j) (by simp) (by simpa) c (o (Angle.spot d i, α (k + j)))).ge.trans (excess_mono₃ ?_ ?_))
    · rw [excess_eq_rank_sub_rank_inf₂]; gcongr; exact hi j m i m'
    · exact le_inf (inf_le_right.trans le_sup_right) inf_le_left
    · exact sup_le_sup_right (sup_le (inf_le_right.trans (inf_le (by simp))) le_rfl) _

theorem exists_sample_off {A : Pt → F.Sub Unit} (a : 𝓕.Fn A) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (p : 0 < η) (g : ∀ᶠ z in generic, q z) :
    ∃ s : Finset Pt, (∀ z ∈ s, q z) ∧ ∀ C, On 𝒜.sitesᶜ C →
      (∃ z ∈ s, rank (C ⊓ A ·) ≤ rk (C ⊓ A z) + η) ∧ ∃ z ∈ s, rk (C ⊓ A z) ≤ rank (C ⊓ A ·) + η := by
  classical
  have p' : 0 < η / 4 := by positivity
  obtain ⟨k, d, Z, h⟩ := a.compare o p'
  have t : Tendsto (Nat.cast : ℕ → Qbar) atTop cofinite := Nat.cofinite_eq_atTop ▸ Nat.cast_injective.tendsto_cofinite
  obtain ⟨n, g⟩ := eventually_atTop.1 (t.eventually ((eventually_generic.1 g).and Z.eventually_cofinite_notMem))
  refine ⟨image₂ (fun i j : ℕ => (Angle.spot d i, ((n + j : ℕ) : Qbar))) (range d) (range (k + k)),
    forall_mem_image₂.2 fun _ _ _ _ => (g _ (by simp)).1 _, fun C c => ?_⟩
  obtain ⟨m, near⟩ := eventually_atTop.1 (t.eventually (eventually_generic.1 (((const C).inf a).near p')))
  replace h (P : ℕ → Prop) (l : ∀ j, P j → j < k + k) r r' := h (fun j => (n + if P j then j else m + k + k + j : ℕ)) C r r'
    (fun i j e => by have := Nat.cast_injective e; grind) (fun _ => (g _ (by simp)).2) c
  constructor <;> by_contra! f <;> simp only [forall_mem_image₂, mem_range] at f
  · have := h (fun j => k ≤ j ∧ j < k + k) (by simp) (rank (C ⊓ A ·) - η / 4) (rank (C ⊓ A ·) - η)
      (fun j l i _ => by rw [ite_eq_right (by omega)]; linarith [neg_le_of_abs_le (near (n + (m + k + k + j)) (by omega) (Angle.spot d i))])
      fun j l i u => by rw [ite_eq_left (by omega)]; linarith [f i u (k + j) (by omega)]
    linarith
  · have := h (· < k) (by omega) (rank (C ⊓ A ·) + η) (rank (C ⊓ A ·) + η / 4) (fun j l i u => by rw [ite_eq_left l]; exact (f i u j (by omega)).le)
      fun j l i _ => by rw [ite_eq_right (by omega)]; linarith [le_of_abs_le (near (n + (m + k + k + (k + j))) (by omega) (Angle.spot d i))]
    linarith

variable [IsRich F] (a : 𝓕.Fn A)
include a

theorem exists_sample (p : 0 < η) (g : ∀ᶠ z in generic, q z) : ∃ s : Finset Pt, (∀ z ∈ s, q z) ∧
    ∀ C, (∃ z ∈ s, rank (C ⊓ A ·) ≤ rk (C ⊓ A z) + η) ∧ ∃ z ∈ s, rk (C ⊓ A z) ≤ rank (C ⊓ A ·) + η := by
  cases isEmpty_or_nonempty ι
  · have e (X : F.Sub ι) : X = ⊥ := rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card X) (by simp))
    exact ⟨{g.exists.choose}, by simpa using g.exists.choose_spec, fun C => by simp [e C, p.le]⟩
  obtain ⟨Φ, φ, -, o⟩ := (rich_top (Ω := F)).ample.exists_packing ι 𝒜.countable
  obtain ⟨R, r, oR⟩ := GaussianFoundations.exists_on Φ
  obtain ⟨S, c, oS⟩ := a.exists_on
  obtain ⟨π, dis⟩ := Site.exists_disjoint c (𝒜.countable.union r)
  have oA z := On.image (oS z) π
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨s, g, h⟩ := ((const Φ).pack (a.perm π)).exists_sample_off (fun z => Class.pack _ o (On.compl (oA z) (by sites))) (div_pos p n) g
  refine ⟨s, g, fun C => ?_⟩
  obtain ⟨σ, T, f, -, -, dT, oC⟩ := exists_perm_fresh (c.image π) (𝒜.countable.union r) (GaussianFoundations.perm π C)
  have e z : rk (GaussianFoundations.pack Φ (GaussianFoundations.perm σ (GaussianFoundations.perm π C)) ⊓ GaussianFoundations.pack Φ (GaussianFoundations.perm π (A z))) = rk (C ⊓ A z) / Nat.card ι := by
    rw [← φ.packs.pack_inf, φ.rk_pack (On.indep (Class.inf _ oC (On.inl (oA z))) oR (by sites)), ← On.fixed (oA z) f]
    simp only [← Hom.map_inf, Emb.rk_eq]
  specialize h _ (Class.pack _ o (On.compl oC (by sites)))
  rw [rank] at h
  simpa only [e, (((const C).inf a).tendsto.div_const _).limUnder_eq, ← add_div, div_le_div_iff_of_pos_right n] using h

theorem exists_swap (g) (p : 0 < η) : ∃ Θ, IsPacking Θ ∧ ∀ᶠ z in generic, dist (turn Θ (A z)) (GaussianFoundations.perm g (A z)) ≤ η := by
  have p' : 0 < η / 10 := by positivity
  have b := (a.left (κ := Unit)).prod (a.perm g)
  obtain ⟨s, near, h⟩ := b.exists_sample p' (a.near p')
  obtain ⟨Θ, -, -, θ, l⟩ := rich_top.exists_swap_family (X := fun z : s => A z) (fun _ => auxiliaryOperator_top) g Set.countable_empty (by simp) p'
  have e z : dist (turn Θ (A z)) (GaussianFoundations.perm g (A z)) = 2 * (rk (A z) - rk (packAlong ι Θ ⊓ ((A z).left Unit).prod (GaussianFoundations.perm g (A z)))) := by
    have r : rk (turn Θ (A z)) = rk (A z) := by rw [← turnEmb_apply θ, Emb.rk_eq]
    rw [← rk_map_eq (X := _ ⊓ _) (f := .snd), Lin.Sub.prod, ← inf_assoc, map_inf_comap, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, r, Emb.rk_eq, add_sub_cancel_right]; · rfl
    intro x m n
    rw [← Sum.elim_comp_inl_inr x] at m ⊢
    replace n : x ∘ Sum.inr = 0 := by rwa [Mat.pull_app] at n
    rw [((θ.along ι).zero_iff m.1).2 n, n]; simp
  obtain ⟨w, m, h⟩ := (h (packAlong ι Θ)).2
  refine ⟨Θ, θ, ?_⟩
  filter_upwards [a.near p', ((const (packAlong ι Θ)).inf b).near p'] with z x y
  linarith [e z, e w, l ⟨w, m⟩, le_of_abs_le x, neg_le_of_abs_le y, neg_le_of_abs_le (near w m)]

theorem exists_general [Complete F] {N} (p : 0 < η) (c : S.Countable) (o : ∀ z, On Sᶜ (A z)) (n : On Sᶜ N) :
    ∃ C ≤ N, On Sᶜ C ∧ rk C = rank (N ⊔ A ·) - rank A ∧ ∀ᶠ z in generic, rk (C ⊓ A z) ≤ η := by
  have p' : 0 < η / 3 := by positivity
  have t := (const N).tendsto_excess₂ a
  obtain ⟨s, near, h⟩ := a.exists_sample p' (t.eventually (eventually_abs_sub_lt _ p'))
  obtain ⟨C, -, l, r, e⟩ := rich_top.exists_general (Y := fun z : s => A z) (N := N) (fun _ => auxiliaryOperator_top) trivial (ge_of_tendsto' t (by simp))
    (le_of_tendsto' t fun _ => excess_le_rk₂ ..)
  obtain ⟨w, m, h⟩ := (h C).1
  obtain ⟨R, cR, oR⟩ := a.exists_on
  obtain ⟨R', cR', oN⟩ := GaussianFoundations.exists_on N
  obtain ⟨g, T, f, -, -, d, oC⟩ := exists_perm_fresh ((cR.union cR').mono (Set.inter_subset_left (t := Sᶜ))) c C
  refine ⟨_, On.fixed (On.inter (On.inr oN) n) f ▸ (Emb.le_iff _).2 l, On.mono oC (Set.union_subset Set.inter_subset_right d.subset_compl_left), by simpa,
    (((const C).inf a).near p').mono fun z x => ?_⟩
  rw [← On.fixed (On.inter (On.inl (oR z)) (o z)) f, ← Hom.map_inf, Emb.rk_eq]
  have := (e ⟨w, m⟩).ge
  rw [excess_eq_rank_sub_rank_inf₂ C, min_le_iff] at this
  cases this <;> linarith [le_of_abs_le x, neg_lt_of_abs_lt (near w m)]

theorem exists_compl [Complete F] (p : 0 < η) : ∃ C, rk C = Nat.card ι - rank A ∧ ∀ᶠ z in generic, rk (C ⊓ A z) ≤ η := by
  simpa using a.exists_general (N := ⊤) p Set.countable_empty

end Functions.Fn
end RankTwoForms.Leaf
