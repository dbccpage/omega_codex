import Gln.GaussianModel.MaassForms.Variety.Divisor.Petridis
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.OperatorHulls
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois Maass
open Maass.Fractions hiding tail

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {ε : ℝ}

section
open Lin.Sub Set Hulls

theorem exists_general {N A} (h : k.Rich) (sw : k.Swaps ⊤) (n : (sys N A).Over k ⊤) (e : 0 < ε) : ∃ (G : _) (U : Set Site), U.Countable ∧ k G ∧ rk G = exc N A ∧ exc G A = exc N A ∧
    ∀ P Q B V, V.Countable → Disjoint U V → On V P → On V Q → On V B → Generates k P Q B → IsNext k ε (sys N A) (sys P B) (sys Q B) (sys (Q ⊓ G ⊔ P ⊓ N) (B ⊔ A)) ∧
      ∀ M Λ, M.Over k ⊤ → 0 ≤ Λ → (sys (P ⊓ G) (B ⊔ A) * M).hull k Λ = (sys P B * M).hull k Λ := by
  obtain ⟨S, s, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨n, a, r⟩ := Sys.over_sys.1 n
  obtain ⟨G, U, u, sub, oG, kG, le, rG, gen, hall⟩ := exists_section h s n oN (le_baseConstants_of_swaps sw a) oA (mul_pos e r)
  refine ⟨G, U, u, kG, rG, gen, fun P Q B V v d oP oQ oB g => ?_⟩
  have eG {Y B : Ω.Sub Unit} (y : On Uᶜ Y) (b : On Uᶜ B) : exc (Y ⊓ G) (B ⊔ A) = exc Y B * exc N A :=
    gen ▸ excess_inf_sup_of_on_compl₂ y b (by sites) (by sites)
  have eN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : exc (Y ⊓ N) (B ⊔ A) = exc Y B * exc N A := excess_inf_sup_of_on_compl₂ y b (by sites) (by sites)
  have sN {Y B : Ω.Sub Unit} (y : On Sᶜ Y) (b : On Sᶜ B) : sys Y B * sys N A = sys (Y ⊓ N) (B ⊔ A) := sys_mul y b (by sites) (by sites)
  have hG {Y B Λ} (m : k Y) (l : 0 ≤ Λ) (y : On Uᶜ Y) (b : On Uᶜ B) : rawHull k Λ (Y ⊓ G) (B ⊔ A) = rawHull k Λ Y B * exc N A :=
    le_antisymm ((unnormalisedHull_mono l le_rfl le_rfl le_sup_left).trans (rG ▸ unnormalisedHull_inf_const h l m kG y b (by sites)).le)
      (gen ▸ le_unnormalisedHull_inf_sup h l m kG y b (by sites) (by sites))
  have off {Y : Ω.Sub Unit} (y : On Uᶜ Y) : On Sᶜ Y := On.mono y (compl_subset_compl.2 sub)
  have all {P Q B} (g : Generates k P Q B) (p : On Uᶜ P) (q : On Uᶜ Q) (b : On Uᶜ B) :
      Generates k (P ⊓ G) (Q ⊓ N) (B ⊔ A) ∧ Between k (P ⊓ G) (Q ⊓ G ⊔ P ⊓ N) (Q ⊓ N) :=
    ⟨⟨k.inf g.lo kG, k.inf g.hi n, inf_le_inf g.le le, by rw [eG p b, eN (off q) (off b), g.eq], eN (off q) (off b) ▸ mul_pos g.pos r⟩,
      Class.sup _ (k.inf g.hi kG) (k.inf g.lo n), le_sup_of_le_left (inf_le_inf_right _ g.le), sup_le (inf_le_inf_left _ le) (inf_le_inf_right _ g.le)⟩
  have mul {M : Sys Ω} (m : M.Over k ⊤) : ∃ P' Q' B', On Uᶜ P' ∧ On Uᶜ Q' ∧ On Uᶜ B' ∧ Generates k P' Q' B' ∧ sys P B * M = sys P' B' ∧
      sys Q B * M = sys Q' B' ∧ sys (P ⊓ G) (B ⊔ A) * M = sys (P' ⊓ G) (B' ⊔ A) ∧ sys (Q ⊓ G ⊔ P ⊓ N) (B ⊔ A) * M = sys (Q' ⊓ G ⊔ P' ⊓ N) (B' ⊔ A) := by
    clear hall eG eN sN hG off all
    obtain ⟨M, C, W, -, d', oM, oC, rfl⟩ := M.exists_off (u.union v)
    replace oM := On.compl oM d'; replace oC := On.compl oC d'
    refine ⟨P ⊓ M, Q ⊓ M, B ⊔ C, by sites, by sites, by sites, g.mul m oP oQ oB (by sites) (by sites), ?_, ?_, ?_, ?_⟩ <;>
      rw [sys_mul (by sites) (by sites) oM oC]
    · rw [inf_right_comm, sup_right_comm]
    · rw [Indep.sup_inf (by sites) (by sites), inf_right_comm, inf_right_comm P, sup_right_comm]
  have ⟨g', b'⟩ := all g (On.compl oP d) (On.compl oQ d) (On.compl oB d)
  refine ⟨⟨sN (off (On.compl oQ d)) (off (On.compl oB d)) ▸ (g'.upper b').gen, fun {M Λ} m l => ?_, fun {M Λ} m l => ?_⟩,
    fun M Λ m l => ?_⟩ <;> obtain ⟨P, Q, B, p, q, b, g, eP, eQ, eP', eR⟩ := mul m <;> have ⟨g', b'⟩ := all g p q b
  · have sub := (add_le_add le_rfl (unnormalisedHull_mono (k := k) l le_rfl (le_inf (inf_le_inf_right G g.le) (inf_le_inf_left P le)) le_rfl)).trans
      (unnormalisedHull_submodular l (Q ⊓ G) (B ⊔ A) (P ⊓ N) (B ⊔ A))
    rw [sup_idem, inf_idem, hG g.lo l p b, hG g.hi l q b] at sub
    simp only [eP, eQ, eR, sN (off p) (off b), Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN (off p) (off b), g.eq]
    have := g.pos
    field_simp; linarith
  · obtain ⟨Y, y, oY, lo, hi, i⟩ := hall P Q B Λ p q b g.lo g.hi g.le l
    refine ⟨P, Y, Q, B, g, ⟨y, lo, hi⟩, eP.symm, eQ.symm, ?_⟩
    simp only [eQ, eR, sN (off q) (off b), sN oY (off b), tail_sys, Sys.hull_sys, (g'.upper b').eq, eN (off q) (off b), eN oY (off b),
      (g.upper ⟨y, lo, hi⟩).eq]
    have := g.pos
    field_simp; linarith
  · simp only [eP, eP', Sys.hull_sys, hG g.lo l p b, eG p b, mul_div_mul_right _ _ r.ne']

end

open GaussianFoundations.Laurent Grand.Variety Grand.Volume QuaternionForms
open Submodule (subset_span)
open scoped Pointwise

variable [Products Ω] [Exact k] {S T : Finset (Op Ω)} {x y z : Op Ω} {c q p c' q' p' : Op k.lin}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

omit [Products Ω] in
variable (k) in
theorem swaps_top : k.Swaps ⊤ := fun g R c f _ _ X _ _ p =>
  let ⟨_, m, u, l, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
  ⟨_, m, Op.lies_iff.1 l, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩

theorem mul_const_mem (h : x ∈ sp K S) (c) : x * ι c ∈ sp K S := Submodule.smul_mem _ (MulOpposite.op c) h
theorem hull_singleton_le_iff {Y} : sp K {x} ≤ Y ↔ x ∈ Y := by simp [finsetSpan_le]
theorem range_le_of_dvd : q ∣ c → (ι c).range ≤ (ι q).range := by rintro ⟨_, rfl⟩; rw [map_mul]; exact Op.range_mul_le

structure Flag (z : Op Ω) (c q p : K) (S : Finset (Op Ω)) : Prop where
  ne : p ≠ 0
  one : 1 ∈ S
  dvd : q ∣ c
  apart : Sep S {ι p}
  lo : sp K {z * ι c} = sp K (1 * {ι p})
  hi : sp K {z * ι q} = sp K (S * {ι p})

namespace Flag
variable (f : Flag z c q p S)
include f

theorem rep : Rep k (sys (ι q).range z.ker) S := ⟨_, p, f.ne, ⟨z, q, rfl, rfl⟩, f.apart, f.hi⟩

theorem generates : Generates k (ι c).range (ι q).range z.ker := by
  have rank {x S} (e : sp K {x} = sp K (S * {ι p})) (o : 1 ∈ S) (a : Sep S {ι p}) : ‖x‖ = ‖p‖ := by
    rw [← tail_one_eq (k := k) (S := {x}) (z := x) (subset_span (by simp)) (by simp), (tail_mono e.le).antisymm (tail_mono e.ge), tail_mul_const one_pos a, tail_one o, mul_one]
  refine ⟨const_range k c, const_range k q, range_le_of_dvd f.dvd, ?_, ?_⟩ <;> simp only [exc_range_ker_eq_norm_mul, rank f.hi f.one f.apart]
  exacts [rank f.lo (by simp) (by simp [Grand.Volume.Sep]), norm_pos_iff.2 f.ne]

theorem copy (g : 𝔖) : Flag (g • z) (g • c) (g • q) (g • p) (g • S) :=
  ⟨(smul_ne_zero_iff_ne g).2 f.ne, Finset.mem_smul_finset.2 ⟨1, f.one, smul_one g⟩, map_dvd (MulSemiringAction.toRingHom 𝔖 K g) f.dvd, by simpa using f.apart.copy g,
    by simpa only [one_mul, Finset.smul_finset_singleton, map_smul, smul_mul'] using hull_smul_congr f.lo g,
    by simpa only [copy_mul, Finset.smul_finset_singleton, map_smul, smul_mul'] using hull_smul_congr f.hi g⟩

theorem union (f' : Flag y c' q' p' T) (a : Sep ({z, ι c, ι q, ι p} ∪ S) ({y, ι c', ι q', ι p'} ∪ T)) : ∃ r, Flag (z * y) (c * c') r (p * p') (S ∪ T) ∧
    (z * y).ker = z.ker ⊔ y.ker ∧ (ι (c * c')).range = (ι c).range ⊓ (ι c').range ∧ (ι r).range = (ι q).range ⊓ (ι c').range ⊔ (ι c).range ⊓ (ι q').range := by
  have mul {c c' A B} (e : sp K {z * ι c} = sp K (A * {ι p})) (e' : sp K {y * ι c'} = sp K (B * {ι p'})) (a : Sep ({z} ∪ {ι c} ∪ {ι p} ∪ A) ({y} ∪ {ι c'} ∪ {ι p'} ∪ B)) :
      sp K {z * y * ι (c * c')} = sp K (A * B * {ι (p * p')}) := by
    simp only [sep_union] at a
    have u := (a.1.1.1.mul a.1.1.2).symm
    have v := (a.2.mul a.1.2).symm
    have w := a.1.2.symm
    simp only [sep_union] at u v w
    rw [map_mul, (a.1.1.2 (ι c) (by simp) y (by simp)).symm.commute.mul_mul_mul_comm, map_mul]
    simp only [← Finset.singleton_mul_singleton] at e e' ⊢
    rw [hull_mul_congr_of_sep e (u.1.1.1.mul u.1.1.2).symm (v.1.1.1.mul v.1.1.2).symm, ← (v.1.1.1.mul v.1.1.2).commute, hull_mul_congr_of_sep e' (v.1.1.1.mul v.1.1.2) (v.2.mul v.1.2), (v.2.mul v.1.2).commute,
      w.2.commute.mul_mul_mul_comm]
  have sub {z c q p x : Op Ω} {A S : Finset (Op Ω)} (h : x = c ∨ x = q) (l : A ⊆ S) : {z} ∪ {x} ∪ {p} ∪ A ⊆ {z, c, q, p} ∪ S :=
    Finset.union_subset_union (by rcases h with rfl | rfl <;> simp [Finset.insert_subset_iff]) l
  obtain ⟨r, i⟩ := exists_eq_img (Submodule.fg_span (R := (K)ᵐᵒᵖ) (Set.toFinite {q * c', c * q'}))
  have d₁ : r ∣ q * c' := mem_img.1 (i ▸ subset_span (by simp))
  have d₂ : r ∣ c * q' := mem_img.1 (i ▸ subset_span (by simp))
  obtain ⟨s, t, e⟩ := Submodule.mem_span_pair.1 (i.ge (self_mem_img r))
  replace e : ι r = ι (q * c') * ι s.unop + ι (c * q') * ι t.unop := by rw [← map_mul, ← map_mul, ← map_add, ← e]; rfl
  have l {c} (h : r ∣ c) : sp K {z * y * ι c} ≤ sp K {z * y * ι r} := hull_singleton_le_iff.2 ((mem_finsetSpan_singleton k).2 (h.imp fun _ e => by rw [e, map_mul, mul_assoc]))
  refine ⟨r, ⟨fun e => by simpa [← map_mul, e, f.ne, f'.ne] using (a (ι p) (by simp) (ι p') (by simp)).rank_mul, by simp [f.one], d₂.trans (mul_dvd_mul_left c f'.dvd), ?_,
    by simpa only [one_mul] using mul f.lo f'.lo fun _ m _ n => a _ (sub (by simp) (by simp [f.one]) m) _ (sub (by simp) (by simp [f'.one]) n), ?_⟩, ker_mul (a _ (by simp) _ (by simp)),
    by rw [map_mul]; exact range_mul (a _ (by simp) _ (by simp)), ?_⟩
  · simp only [Grand.Volume.Sep, Finset.mem_singleton, forall_eq, map_mul, Finset.mem_union]
    rintro s (m | m)
    exacts [((f.apart s m _ (by simp)).symm.mul (a s (by simp [m]) _ (by simp)).symm).symm, ((a _ (by simp) s (by simp [m])).mul (f'.apart s m _ (by simp)).symm).symm]
  · have u := mul f.hi f'.lo fun _ m _ n => a _ (sub (by simp) le_rfl m) _ (sub (by simp) (by simp [f'.one]) n)
    have v := mul f.lo f'.hi fun _ m _ n => a _ (sub (by simp) (by simp [f.one]) m) _ (sub (by simp) le_rfl n)
    simp only [mul_one, one_mul] at u v
    rw [Finset.union_mul, finsetSpan_union, ← u, ← v]
    refine (sup_le (l d₁) (l d₂)).antisymm' (hull_singleton_le_iff.2 ?_)
    rw [e, mul_add]; exact Submodule.add_mem_sup ((mem_finsetSpan_singleton k).2 ⟨_, mul_assoc ..⟩) ((mem_finsetSpan_singleton k).2 ⟨_, mul_assoc ..⟩)
  rw [← range_mul (a (ι q) (by simp) (ι c') (by simp)), ← range_mul (a (ι c) (by simp) (ι q') (by simp)), ← map_mul, ← map_mul]
  exact (sup_le (range_le_of_dvd d₁) (range_le_of_dvd d₂)).antisymm' (e ▸ Op.range_add_le.trans (sup_le_sup Op.range_mul_le Op.range_mul_le))

end Flag

end FormsAsCovers.Blur.Long
